#!/bin/bash
# Run the Lean workflow's checks, as the combined #255–#264 tree defines them,
# in a worktree.  Usage: ci_local2.sh DIR
# Logs go to DIR/../ci-<name>-<step>.log.
d=$1; tag=$(basename $d); L=$(dirname $d)
cd $d || exit 2
fail=0
step() {
  local name=$1; shift
  if "$@" > $L/ci-$tag-$name.log 2>&1; then echo "ok   $name"; else echo "FAIL $name ($L/ci-$tag-$name.log)"; fail=1; fi
}
ledger() {
  python3 .github/scripts/test_check_blueprint_ledger.py || return 1
  lake env lean --run .github/scripts/ListDeclarations.lean > $L/ci-$tag-declarations.tsv || return 1
  python3 .github/scripts/check_blueprint_ledger.py $L/ci-$tag-declarations.tsv
}
selftest() {
  trap 'rm -f TranscendentalSyntax/AxiomAuditProbe.lean Calibration/AxiomAuditProbe.lean Experiments/AxiomAuditProbe.lean' RETURN
  for lib in TranscendentalSyntax Calibration Experiments; do
    printf 'theorem %s.axiomAuditProbe : False := sorry\n' "$lib" > "$lib/AxiomAuditProbe.lean"
  done
  cat >> TranscendentalSyntax/AxiomAuditProbe.lean <<'PROBE'
theorem TranscendentalSyntax.axiomAuditNativeProbe : 2 + 2 = 4 := by native_decide
axiom TranscendentalSyntax.axiomAuditAxiomProbe : 1 = 2
theorem TranscendentalSyntax.axiomAuditUseProbe : 1 = 2 :=
  TranscendentalSyntax.axiomAuditAxiomProbe
theorem TranscendentalSyntax.axiomAuditTransitiveProbe : 2 = 1 :=
  TranscendentalSyntax.axiomAuditUseProbe.symm
PROBE
  for lib in TranscendentalSyntax Calibration Experiments; do
    lake build "$lib.AxiomAuditProbe" || return 1
  done
  if out=$(lake env lean --run .github/scripts/CheckAxioms.lean 2>&1); then
    echo "$out"; echo "audit did not fail on the planted declarations"; return 1
  fi
  echo "$out"
  while IFS= read -r line; do
    grep -qF "$line" <<< "$out" || { echo "not reported: $line"; return 1; }
  done <<'EXPECTED'
TranscendentalSyntax.axiomAuditProbe depends on [sorryAx]
Calibration.axiomAuditProbe depends on [sorryAx]
Experiments.axiomAuditProbe depends on [sorryAx]
TranscendentalSyntax.axiomAuditNativeProbe depends on [
TranscendentalSyntax.axiomAuditAxiomProbe depends on [TranscendentalSyntax.axiomAuditAxiomProbe]
TranscendentalSyntax.axiomAuditUseProbe depends on [TranscendentalSyntax.axiomAuditAxiomProbe]
TranscendentalSyntax.axiomAuditTransitiveProbe depends on [TranscendentalSyntax.axiomAuditAxiomProbe]
EXPECTED
}
step boundary bash -c 'python3 .github/scripts/test_check_import_boundary.py && python3 .github/scripts/check_import_boundary.py'
step build lake build --wfail
step bridge lake build --wfail TranscendentalSyntax.BinaryUnifierCorrespondence
step imports lake env lean --run .github/scripts/CheckImports.lean
step ledger ledger
step axioms lake env lean --run .github/scripts/CheckAxioms.lean
step selftest selftest
[ -z "$(git status --porcelain -- TranscendentalSyntax/AxiomAuditProbe.lean Calibration/AxiomAuditProbe.lean Experiments/AxiomAuditProbe.lean)" ] || echo "probe left behind"
exit $fail
