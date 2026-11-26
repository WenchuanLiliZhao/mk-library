#!/usr/bin/env bash
# Lean style audit for the MkLib library. Run from the workspace root:
#   bash .agents/skills/user/lean-audit/scripts/audit.sh
# Read-only: prints a report, changes nothing.

set -u
cd "$(dirname "$0")/../../../../.." || exit 1
LEAN_DIR="assets/lean/MkLib"

section() { printf '\n=== %s ===\n' "$1"; }

section "1. sorry / TODO(review) residue"
grep -rn --include="*.lean" -e "sorry" -e "TODO(review)" assets/lean | grep -v "assets/lean/lakefile.lean" || echo "OK: none"

section "2. let-bindings inside definitions/statements"
# Flags every 'let' in .lean sources; the agent filters out proof-body (post ':=  by') uses.
grep -rn --include="*.lean" -E "^\s*let\s|\(\s*let\s" "$LEAN_DIR" || echo "OK: none"

section "3. comprehension definitions missing a mem_..._iff'"
for f in $(grep -rl --include="*.lean" "schemaOfClassComprehension" "$LEAN_DIR"); do
  if ! grep -qE "theorem mem_[A-Za-z0-9_]+_iff'" "$f"; then
    echo "MISSING iff': $f"
  fi
done
echo "(files not listed above are OK)"

section "4. statements longer than 15 lines"
# Measures signature length: from a theorem/lemma/def header to the first ':=' line.
awk '
  /^(private )?(theorem|lemma|def|noncomputable def) / { start=FNR; name=$0; count=0; open=1 }
  open { count++
    if (/:=/) {
      if (count > 15) printf "%s:%d: %d-line statement: %s\n", FILENAME, start, count, substr(name,1,80)
      open=0
    }
  }
' $(rg -l . "$LEAN_DIR" -g "*.lean") || true
echo "(nothing above means OK)"

section "5. private declarations (candidates for companion API files)"
grep -rn --include="*.lean" -E "^private (theorem|def|noncomputable def)" "$LEAN_DIR" | sed 's/ :=.*//' || echo "OK: none"

# The source script's section 6 inventoried `mk-tex:link` markers against TeX files.
# Link agreement is checked by a separate checker and is not part of this audit.

printf '\nDone. Classify findings per SKILL.md (new-file violation / legacy-recorded / companion-API candidate).\n'
