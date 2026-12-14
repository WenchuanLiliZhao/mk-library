#!/usr/bin/env bash
# Trusted-base audit (.agents/rules/lean-trusted-base.md). Read-only: never edits sources.
#
#   bash .agents/skills/trust-audit/scripts/trust-audit.sh [--draft] [--allow-guard-diff] [--skip-build]
#
# Exit 0: no violation. Exit 1: at least one violation. Exit 2: usage or setup error.
set -uo pipefail

MODE=final
ALLOW_GUARD=0
SKIP_BUILD=0
for arg in "$@"; do
  case "$arg" in
    --draft) MODE=draft ;;
    --allow-guard-diff) ALLOW_GUARD=1 ;;
    --skip-build) SKIP_BUILD=1 ;;
    -h|--help) sed -n 2,6p "$0"; exit 0 ;;
    *) echo "unknown argument: $arg" >&2; exit 2 ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
LEAN_DIR="$ROOT/lean"
WHITELIST="$LEAN_DIR/trusted-axioms.txt"
[ -f "$LEAN_DIR/lakefile.lean" ] || { echo "not an mk-obsidian vault: $ROOT" >&2; exit 2; }
[ -f "$WHITELIST" ] || { echo "missing whitelist: $WHITELIST" >&2; exit 2; }

FAIL=0
fail() { echo "  FAIL $*"; FAIL=1; }
warn() { echo "  WARN $*"; }
section() { echo; echo "== $*"; }

# Lean sources of the library, excluding build output.
SOURCES=()
while IFS= read -r f; do SOURCES+=("$f"); done < <(cd "$LEAN_DIR" && find MkLib MkLib.lean -name '*.lean' -not -path '*/.lake/*' | sort)
[ ${#SOURCES[@]} -gt 0 ] || { echo "no Lean sources under $LEAN_DIR/MkLib" >&2; exit 2; }

echo "trust-audit: mode=$MODE root=$ROOT files=${#SOURCES[@]}"

# ---------------------------------------------------------------------------
section "1. Closed dependencies (.agents/rules/lean-trusted-base.md § Closed dependencies)"
if grep -q '"packages": \[\]' "$LEAN_DIR/lake-manifest.json"; then echo "  ok   lake-manifest has no packages"
else fail "lake-manifest.json lists external packages"; fi
if grep -nE '^\s*require\b' "$LEAN_DIR/lakefile.lean"; then fail "lakefile.lean has a require"
else echo "  ok   lakefile has no require"; fi
BAD_IMPORTS=$(cd "$LEAN_DIR" && grep -nE '^\s*import\s' "${SOURCES[@]}" | grep -vE ':\s*import\s+MkLib(\.|$|\s)' || true)
if [ -n "$BAD_IMPORTS" ]; then fail "non-MkLib imports:"; echo "$BAD_IMPORTS" | sed 's/^/         /'
else echo "  ok   every import is MkLib.*"; fi

# ---------------------------------------------------------------------------
section "2. Banned constructs (.agents/rules/lean-trusted-base.md § 2)"
BANNED='native_decide|ofReduceBool|trustCompiler|implemented_by|@\[extern|\bunsafe\b|partial def|skipKernelTC|set_option\s+debug\.|#eval\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|^\s*elab\b|\belab_rules\b|^\s*(local |scoped )?macro\b|\bmacro_rules\b|^\s*(local |scoped )?syntax\b|addDecl|Lean\.Elab|Lean\.Meta'
HITS=$(cd "$LEAN_DIR" && grep -nE "$BANNED" "${SOURCES[@]}" || true)
if [ -n "$HITS" ]; then fail "banned constructs:"; echo "$HITS" | sed 's/^/         /'
else echo "  ok   none found"; fi

# ---------------------------------------------------------------------------
section "3. Placeholder text (.agents/rules/lean-trusted-base.md)"
SORRY_HITS=$(cd "$LEAN_DIR" && grep -niE '\bsorry\b|\badmit\b|TODO\(review\)' "${SOURCES[@]}" || true)
if [ -z "$SORRY_HITS" ]; then echo "  ok   no sorry / admit / TODO(review) text"
elif [ "$MODE" = draft ]; then
  echo "  info $(echo "$SORRY_HITS" | wc -l | tr -d ' ') placeholder line(s), allowed in draft mode:"
  echo "$SORRY_HITS" | sed 's/^/         /'
else fail "placeholder text remains:"; echo "$SORRY_HITS" | sed 's/^/         /'; fi

# ---------------------------------------------------------------------------
section "4. Build"
if [ "$SKIP_BUILD" = 1 ]; then warn "build skipped (--skip-build); results below use existing .olean files"
else
  # Draft mode builds only the library: the lakefile's checkNoSorry target fails by design while sorry remains.
  TARGET=""; [ "$MODE" = draft ] && TARGET="MkLib"
  BUILD_LOG=$(mktemp "${TMPDIR:-/tmp}/trust-audit-build.XXXXXX")
  if (cd "$LEAN_DIR" && lake build $TARGET > "$BUILD_LOG" 2>&1); then echo "  ok   lake build ${TARGET:-<default targets>}"; rm -f "$BUILD_LOG"
  else fail "lake build ${TARGET:-<default targets>} failed (log: $BUILD_LOG)"; tail -n 30 "$BUILD_LOG" | sed 's/^/         /'; fi
fi

# ---------------------------------------------------------------------------
section "5. Axiom whitelist, sorry placement, kernel replay (.agents/rules/lean-trusted-base.md §§ 1, 3)"
MODULES=()
for f in "${SOURCES[@]}"; do m="${f%.lean}"; MODULES+=("${m//\//.}"); done
# A Lean panic (e.g. inside the kernel replay) must abort the run, not be printed and skipped.
if (cd "$LEAN_DIR" && LEAN_ABORT_ON_PANIC=1 lake env lean --run "$SCRIPT_DIR/TrustAudit.lean" "$MODE" "$WHITELIST" "${MODULES[@]}"); then :
else rc=$?; [ $rc -eq 2 ] && { echo "  setup error in TrustAudit.lean" >&2; exit 2; }; FAIL=1; fi

# ---------------------------------------------------------------------------
section "6. Review-required changes since HEAD (.agents/rules/lean-trusted-base.md § 4; listed, not judged)"
REVIEW_RE='^\+\s*(@\[[^]]*\]\s*)?((local|scoped|noncomputable|private|protected)\s+)*(notation|infix|infixl|infixr|prefix|postfix|instance|attribute|set_option|open\s.*\sin\b)'
REVIEW=$(cd "$ROOT" && git diff HEAD -U0 -- lean/MkLib lean/MkLib.lean 2>/dev/null | grep -E '^\+\+\+ |'"$REVIEW_RE" | grep -B1 -E "$REVIEW_RE" | grep -vE '^--$' || true)
UNTRACKED=$(cd "$ROOT" && git ls-files --others --exclude-standard -- lean/MkLib 2>/dev/null || true)
UNTRACKED_REVIEW=""
if [ -n "$UNTRACKED" ]; then
  UNTRACKED_REVIEW=$(cd "$ROOT" && echo "$UNTRACKED" | xargs grep -nE "$(echo "$REVIEW_RE" | sed 's/^\^\\+/^/')" 2>/dev/null || true)
fi
CORE_TOUCHED=$(cd "$ROOT" && git status --porcelain -- lean/MkLib/Primitives.lean lean/MkLib/IsElement.lean lean/MkLib/SetTheory/Axioms 2>/dev/null || true)
if [ -z "$REVIEW$UNTRACKED_REVIEW$CORE_TOUCHED" ]; then echo "  ok   nothing to review"
else
  [ -n "$CORE_TOUCHED" ] && { warn "primitives or axiom files differ from HEAD:"; echo "$CORE_TOUCHED" | sed 's/^/         /'; }
  [ -n "$REVIEW" ] && { warn "notation / instance / attribute / option lines added in tracked files:"; echo "$REVIEW" | sed 's/^/         /'; }
  [ -n "$UNTRACKED_REVIEW" ] && { warn "notation / instance / attribute / option lines in untracked files:"; echo "$UNTRACKED_REVIEW" | sed 's/^/         /'; }
fi

# ---------------------------------------------------------------------------
section "7. Guarded checking infrastructure (.agents/rules/lean-trusted-base.md § 5)"
GUARDED=(lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json lean/trusted-axioms.txt
         .agents/skills/trust-audit .agents/rules/lean-trusted-base.md)
GUARD_DIFF=$(cd "$ROOT" && git status --porcelain -- "${GUARDED[@]}" 2>/dev/null || true)
if [ -z "$GUARD_DIFF" ]; then echo "  ok   guarded paths match HEAD"
elif [ "$MODE" = draft ] || [ "$ALLOW_GUARD" = 1 ]; then warn "guarded paths differ from HEAD (human review required):"; echo "$GUARD_DIFF" | sed 's/^/         /'
else fail "guarded paths differ from HEAD; a human must review them and rerun with --allow-guard-diff:"; echo "$GUARD_DIFF" | sed 's/^/         /'; fi

# ---------------------------------------------------------------------------
section "8. Self-test of the logic check (.agents/rules/lean-trusted-base.md § The logic only)"
# The test module is compiled outside the library as the module AuditSelfTest, which the build
# and sections 1-3 never see; TrustAudit.lean scans it because it is named on the command line.
FIXTURE="$SCRIPT_DIR/../tests/LogicOnlySelfTest.lean"
SELF_DIR=$(mktemp -d "${TMPDIR:-/tmp}/trust-audit-selftest.XXXXXX")
mkdir -p "$SELF_DIR/src" "$SELF_DIR/olean"
cp "$FIXTURE" "$SELF_DIR/src/AuditSelfTest.lean"
EXPECT=$(awk '/^-- (reject|accept)$/ { v = $2; getline; if (match($0, /(theorem|def) [^ ]+/)) { split(substr($0, RSTART, RLENGTH), a, " "); print v, a[2] } }' "$FIXTURE")
if [ -z "$EXPECT" ]; then fail "no verdicts found in $FIXTURE"
elif ! (cd "$LEAN_DIR" && lake env lean --root="$SELF_DIR/src" -o "$SELF_DIR/olean/AuditSelfTest.olean" \
          "$SELF_DIR/src/AuditSelfTest.lean" > "$SELF_DIR/compile.log" 2>&1); then
  fail "the self-test module does not compile:"; tail -n 20 "$SELF_DIR/compile.log" | sed 's/^/         /'
else
  SELF_OUT=$(cd "$LEAN_DIR" && lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --run "$2" final "$3" AuditSelfTest' \
               sh "$SELF_DIR/olean" "$SCRIPT_DIR/TrustAudit.lean" "$WHITELIST" 2>&1)
  WRONG=""; REJECTED=0; ACCEPTED=0
  while read -r verdict name; do
    pattern="\[logic\] MkLib\.$(echo "$name" | sed 's/\./\\./g')[:.]"
    if echo "$SELF_OUT" | grep -qE "$pattern"; then got=reject; else got=accept; fi
    if [ "$got" = "$verdict" ]; then
      [ "$verdict" = reject ] && REJECTED=$((REJECTED + 1)) || ACCEPTED=$((ACCEPTED + 1))
    else WRONG="$WRONG
MkLib.$name: expected $verdict, got $got"; fi
  done <<EOF
$EXPECT
EOF
  if [ -z "$WRONG" ]; then echo "  ok   $REJECTED declarations rejected and $ACCEPTED accepted, as the test module states"
  else fail "the logic check disagrees with the test module:"; echo "$WRONG" | sed '/^$/d; s/^/         /'; fi
fi
rm -rf "$SELF_DIR"

# ---------------------------------------------------------------------------
echo
if [ "$FAIL" = 0 ]; then echo "trust-audit: PASS ($MODE)"; exit 0
else echo "trust-audit: FAIL ($MODE)"; exit 1; fi
