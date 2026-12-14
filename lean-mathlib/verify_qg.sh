#!/usr/bin/env bash
# Verify the Q_G fragment (QGPerm, QGAdmissible, QGWitness, QGWitnessJ, QGFrontier, QGDeff, QGTensor, QGStable, QGLyapunov, QGLyapunov2, QGLyapunov3, QGLyapunov4, QGLyapunov5, QGLyapunov6, QGSu, QGUnity, QGCoexp, QGGraded, QGKappa, QGRecode, QGRecode2, QGRecode3, QGRecode4, QGRecode5, QGRecode6, QGRecode7, QGRecode8, QGPredict, QGStation, QGKmin, QGBlock, QGStatBlock, QGObs, QGSpec, QGMain, QGOrig), which depends on Core, LemmaJ and Mathlib.
# Per file: no forbidden construct, compilation with exit code 0, and the printed axioms equal to expected/salida_<file>.txt.
# Usage: bash verify_qg.sh   (needs `lake`, installed with elan)
set -u
cd "$(dirname "$0")"
command -v lake > /dev/null 2>&1 || { echo "lake not found. Install elan (https://github.com/leanprover/elan)." >&2; exit 2; }
MODS="QGPerm QGAdmissible QGWitness QGWitnessJ QGFrontier QGDeff QGTensor QGStable QGLyapunov QGLyapunov2 QGLyapunov3 QGLyapunov4 QGLyapunov5 QGLyapunov6 QGSu QGUnity QGCoexp QGGraded QGKappa QGRecode QGRecode2 QGRecode3 QGRecode4 QGRecode5 QGRecode6 QGRecode7 QGRecode8 QGPredict QGStation QGKmin QGBlock QGStatBlock QGObs QGSpec QGMain QGOrig"
OUT=$(mktemp -d "${TMPDIR:-/tmp}/verify_qg.XXXXXX")
status=0
for f in $MODS; do
  if grep -nE '\bsorry\b|\badmit\b|native_decide|^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*(axiom|opaque)[[:space:]]|skipKernelTC|debug\.|\bunsafe\b|implemented_by|@\[extern' "QAuditAnalytic/$f.lean"; then
    echo "FAIL  $f.lean: forbidden construct"; status=1
  fi
  grep -q '#print axioms' "QAuditAnalytic/$f.lean" || { echo "FAIL  $f.lean: no #print axioms"; status=1; }
done
[ "$status" -eq 0 ] || { echo "SOME Q_G CHECKS FAILED"; exit 1; }
lake exe cache get > "$OUT/cache.txt" 2>&1 || { echo "FAIL  lake exe cache get (see $OUT/cache.txt)"; exit 1; }
lake build QAuditAnalytic.QGPerm QAuditAnalytic.QGAdmissible QAuditAnalytic.QGWitness QAuditAnalytic.QGWitnessJ QAuditAnalytic.QGFrontier QAuditAnalytic.QGDeff QAuditAnalytic.QGTensor QAuditAnalytic.QGStable QAuditAnalytic.QGLyapunov QAuditAnalytic.QGLyapunov2 QAuditAnalytic.QGLyapunov3 QAuditAnalytic.QGLyapunov4 QAuditAnalytic.QGLyapunov5 QAuditAnalytic.QGLyapunov6 QAuditAnalytic.QGSu QAuditAnalytic.QGUnity QAuditAnalytic.QGCoexp QAuditAnalytic.QGGraded QAuditAnalytic.QGKappa QAuditAnalytic.QGRecode QAuditAnalytic.QGRecode2 QAuditAnalytic.QGRecode3 QAuditAnalytic.QGRecode4 QAuditAnalytic.QGRecode5 QAuditAnalytic.QGRecode6 QAuditAnalytic.QGRecode7 QAuditAnalytic.QGRecode8 QAuditAnalytic.QGPredict QAuditAnalytic.QGStation QAuditAnalytic.QGKmin QAuditAnalytic.QGBlock QAuditAnalytic.QGStatBlock QAuditAnalytic.QGObs QAuditAnalytic.QGSpec QAuditAnalytic.QGMain QAuditAnalytic.QGOrig > "$OUT/build.txt" 2>&1 || { echo "FAIL  lake build (see $OUT/build.txt)"; exit 1; }
for f in $MODS; do
  out=$(lake env lean "QAuditAnalytic/$f.lean" 2>&1); rc=$?
  printf '%s\nexit %s\n' "$out" "$rc" > "$OUT/out_$f.txt"
  if [ "$rc" -ne 0 ]; then echo "FAIL  $f.lean: exit code $rc (see $OUT/out_$f.txt)"; status=1; continue; fi
  if diff -q "$OUT/out_$f.txt" "expected/salida_$f.txt" > /dev/null; then
    echo "OK    $f.lean: exit 0, axioms as expected"
  else
    echo "DIFF  $f.lean: output differs from expected/salida_$f.txt"; diff "$OUT/out_$f.txt" "expected/salida_$f.txt"; status=1
  fi
done
if [ "$status" -eq 0 ]; then echo "ALL Q_G CHECKS PASSED"; else echo "SOME Q_G CHECKS FAILED"; fi
exit $status
