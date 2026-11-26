#!/usr/bin/env bash
# Trusted-base audit (.agents/rules/user/lean-trusted-base.md). Read-only: never edits sources.
#
#   bash .agents/skills/user/trust-audit/scripts/trust-audit.sh [--draft] [--allow-guard-diff] [--skip-build]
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
ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"
LEAN_DIR="$ROOT/assets/lean"
WHITELIST="$LEAN_DIR/trusted-axioms.txt"
[ -f "$LEAN_DIR/lakefile.lean" ] || { echo "not an mk-library workspace: $ROOT" >&2; exit 2; }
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
section "1. Closed dependencies (.agents/rules/user/lean-trusted-base.md § Closed dependencies)"
if grep -q '"packages": \[\]' "$LEAN_DIR/lake-manifest.json"; then echo "  ok   lake-manifest has no packages"
else fail "lake-manifest.json lists external packages"; fi
if grep -nE '^\s*require\b' "$LEAN_DIR/lakefile.lean"; then fail "lakefile.lean has a require"
else echo "  ok   lakefile has no require"; fi
BAD_IMPORTS=$(cd "$LEAN_DIR" && grep -nE '^\s*import\s' "${SOURCES[@]}" | grep -vE ':\s*import\s+MkLib(\.|$|\s)' || true)
if [ -n "$BAD_IMPORTS" ]; then fail "non-MkLib imports:"; echo "$BAD_IMPORTS" | sed 's/^/         /'
else echo "  ok   every import is MkLib.*"; fi

# ---------------------------------------------------------------------------
section "2. Banned constructs (.agents/rules/user/lean-trusted-base.md § 2)"
BANNED='native_decide|ofReduceBool|trustCompiler|implemented_by|@\[extern|\bunsafe\b|partial def|skipKernelTC|set_option\s+debug\.|#eval\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|^\s*elab\b|\belab_rules\b|^\s*(local |scoped )?macro\b|\bmacro_rules\b|^\s*(local |scoped )?syntax\b|addDecl|Lean\.Elab|Lean\.Meta'
HITS=$(cd "$LEAN_DIR" && grep -nE "$BANNED" "${SOURCES[@]}" || true)
if [ -n "$HITS" ]; then fail "banned constructs:"; echo "$HITS" | sed 's/^/         /'
else echo "  ok   none found"; fi

# ---------------------------------------------------------------------------
section "3. Placeholder text (.agents/rules/user/lean-trusted-base.md)"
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
  if (cd "$LEAN_DIR" && lake build $TARGET > /tmp/trust-audit-build.log 2>&1); then echo "  ok   lake build ${TARGET:-<default targets>}"
  else fail "lake build ${TARGET:-<default targets>} failed (log: /tmp/trust-audit-build.log)"; tail -n 30 /tmp/trust-audit-build.log | sed 's/^/         /'; fi
fi

# ---------------------------------------------------------------------------
section "5. Axiom whitelist, sorry placement, kernel replay (.agents/rules/user/lean-trusted-base.md §§ 1, 3)"
MODULES=()
for f in "${SOURCES[@]}"; do m="${f%.lean}"; MODULES+=("${m//\//.}"); done
# A Lean panic (e.g. inside the kernel replay) must abort the run, not be printed and skipped.
if (cd "$LEAN_DIR" && LEAN_ABORT_ON_PANIC=1 lake env lean --run "$SCRIPT_DIR/TrustAudit.lean" "$MODE" "$WHITELIST" "${MODULES[@]}"); then :
else rc=$?; [ $rc -eq 2 ] && { echo "  setup error in TrustAudit.lean" >&2; exit 2; }; FAIL=1; fi

# ---------------------------------------------------------------------------
section "6. Review-required changes since HEAD (.agents/rules/user/lean-trusted-base.md § 4; listed, not judged)"
REVIEW_RE='^\+\s*(@\[[^]]*\]\s*)?((local|scoped|noncomputable|private|protected)\s+)*(notation|infix|infixl|infixr|prefix|postfix|instance|attribute|set_option|open\s.*\sin\b)'
REVIEW=$(cd "$ROOT" && git diff HEAD -U0 -- assets/lean/MkLib assets/lean/MkLib.lean 2>/dev/null | grep -E '^\+\+\+ |'"$REVIEW_RE" | grep -B1 -E "$REVIEW_RE" | grep -vE '^--$' || true)
UNTRACKED=$(cd "$ROOT" && git ls-files --others --exclude-standard -- assets/lean/MkLib 2>/dev/null || true)
UNTRACKED_REVIEW=""
if [ -n "$UNTRACKED" ]; then
  UNTRACKED_REVIEW=$(cd "$ROOT" && echo "$UNTRACKED" | xargs grep -nE "$(echo "$REVIEW_RE" | sed 's/^\^\\+/^/')" 2>/dev/null || true)
fi
CORE_TOUCHED=$(cd "$ROOT" && git status --porcelain -- assets/lean/MkLib/Primitives.lean assets/lean/MkLib/IsElement.lean assets/lean/MkLib/SetTheory/Axioms 2>/dev/null || true)
if [ -z "$REVIEW$UNTRACKED_REVIEW$CORE_TOUCHED" ]; then echo "  ok   nothing to review"
else
  [ -n "$CORE_TOUCHED" ] && { warn "primitives or axiom files differ from HEAD:"; echo "$CORE_TOUCHED" | sed 's/^/         /'; }
  [ -n "$REVIEW" ] && { warn "notation / instance / attribute / option lines added in tracked files:"; echo "$REVIEW" | sed 's/^/         /'; }
  [ -n "$UNTRACKED_REVIEW" ] && { warn "notation / instance / attribute / option lines in untracked files:"; echo "$UNTRACKED_REVIEW" | sed 's/^/         /'; }
fi

# ---------------------------------------------------------------------------
section "7. Guarded checking infrastructure (.agents/rules/user/lean-trusted-base.md § 5)"
GUARDED=(assets/lean/lakefile.lean assets/lean/lean-toolchain assets/lean/lake-manifest.json assets/lean/trusted-axioms.txt
         .agents/skills/user/trust-audit .agents/rules/user/lean-trusted-base.md)
GUARD_DIFF=$(cd "$ROOT" && git status --porcelain -- "${GUARDED[@]}" 2>/dev/null || true)
if [ -z "$GUARD_DIFF" ]; then echo "  ok   guarded paths match HEAD"
elif [ "$MODE" = draft ] || [ "$ALLOW_GUARD" = 1 ]; then warn "guarded paths differ from HEAD (human review required):"; echo "$GUARD_DIFF" | sed 's/^/         /'
else fail "guarded paths differ from HEAD; a human must review them and rerun with --allow-guard-diff:"; echo "$GUARD_DIFF" | sed 's/^/         /'; fi

# ---------------------------------------------------------------------------
echo
if [ "$FAIL" = 0 ]; then echo "trust-audit: PASS ($MODE)"; exit 0
else echo "trust-audit: FAIL ($MODE)"; exit 1; fi
