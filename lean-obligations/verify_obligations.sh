#!/usr/bin/env bash
# Verify the Lean 4 project of the obligations of original Q (version 5.2.5), without Mathlib:
# QObligations/Statements.lean, the obligations as named statements (definitions only), and
# QObligations/Results.lean, the results proved about them with their premises.
# For each file: no forbidden construct (sorry, admit, native_decide, axiom or opaque
# declarations, unsafe code, implemented_by/extern, debug options such as skipKernelTC);
# Statements.lean declares no theorem, lemma, example or instance; `lake build` exits with 0;
# and the output of `lake env lean` on the file equals expected/salida_<file>.txt.
# Compiler outputs are written to a temporary directory, not to the archive.
# Exit code: 0 if every check passed; 1 if one failed; 2 if lake is missing or if the files
# compiled but no expected output has been recorded yet.
# Usage: bash verify_obligations.sh   (needs `lake`, installed with elan; lean-toolchain selects
#                                       Lean 4.24.0)
set -u
cd "$(dirname "$0")"
command -v lake > /dev/null 2>&1 || { echo "lake not found. Install elan (https://github.com/leanprover/elan)." >&2; exit 2; }
OUT=$(mktemp -d "${TMPDIR:-/tmp}/verify_obligations.XXXXXX")
status=0
for f in Statements Results; do
  if grep -nE '\bsorry\b|\badmit\b|native_decide|^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*(axiom|opaque)[[:space:]]|skipKernelTC|debug\.|\bunsafe\b|implemented_by|@\[extern' "QObligations/$f.lean"; then
    echo "FAIL  $f.lean: forbidden construct"; status=1
  fi
done
if grep -nE '^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*(theorem|lemma|example|instance)[[:space:]]' QObligations/Statements.lean; then
  echo "FAIL  Statements.lean: it must contain definitions only"; status=1
fi
[ "$status" -eq 0 ] || { echo "SOME OBLIGATIONS CHECKS FAILED"; exit 1; }
lake build > "$OUT/build.txt" 2>&1 || { echo "FAIL  lake build (see $OUT/build.txt)"; cat "$OUT/build.txt"; exit 1; }
missing=0
for f in Statements Results; do
  out=$(lake env lean "QObligations/$f.lean" 2>&1); rc=$?
  printf '%s\nexit %s\n' "$out" "$rc" > "$OUT/out_$f.txt"
  if [ "$rc" -ne 0 ]; then
    echo "FAIL  $f.lean: exit code $rc (see $OUT/out_$f.txt)"; status=1; continue
  fi
  if [ ! -f "expected/salida_$f.txt" ]; then
    echo "NEW   $f.lean: exit 0; no expected output recorded yet (see $OUT/out_$f.txt)"; missing=1; continue
  fi
  if diff -q "$OUT/out_$f.txt" "expected/salida_$f.txt" > /dev/null; then
    echo "OK    $f.lean: exit 0, output as expected"
  else
    echo "DIFF  $f.lean: output differs from expected/salida_$f.txt"; diff "$OUT/out_$f.txt" "expected/salida_$f.txt"; status=1
  fi
done
echo "compiler outputs: $OUT"
if [ "$status" -ne 0 ]; then echo "SOME OBLIGATIONS CHECKS FAILED"; exit 1; fi
if [ "$missing" -ne 0 ]; then echo "COMPILED, BUT NO EXPECTED OUTPUT IS RECORDED YET"; exit 2; fi
echo "ALL OBLIGATIONS CHECKS PASSED"
exit 0
