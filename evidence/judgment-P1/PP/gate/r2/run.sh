#!/bin/bash
# The R2 regression (the review of #467). GateR2.Research's seven rows are compared with
# GateR2.Ported, the control, which must give OK 7, and with GateR2.Planted, which changes one
# retained argument per row and must fail on all seven.
#
# Usage: run.sh RESEARCH_WT PORTED_WT WORK TOOL NAME
#   RESEARCH_WT  the research build that holds Probe.R00BridgeStatements (c3-r00-products)
#   PORTED_WT    a build that holds Experiments.LocalisedStellar.TermCategoryLists (E7 or later)
#   WORK         the prepared inputs (prepare.py's output, as gate/work)
#   TOOL         the folder holding the GateHashes.lean and run_side.sh to test (gate/ itself, or a copy
#                of another revision)
#   NAME         a label for the outputs (runs/NAME-*)
# It writes only inside this folder: work/, build/ and runs/. The builds are read through LEAN_PATH;
# no lake, no build in a worktree.
set -u
here=$(cd "$(dirname "$0")" && pwd)
rwt=$1; pwt=$2; work=$3; tool=$(cd "$4" && pwd); name=$5
cd "$here" || exit 2
mkdir -p work build/GateR2 runs
cat "$work/renames.tsv" renames-extra.tsv > work/renames.tsv
cat "$work/inlined.txt" inlined-extra.txt > work/inlined.txt
cp "$work/hyps.txt" "$work/fallbacks.tsv" work/
cp rows.tsv discharged.tsv work/
tc=$(sed 's#/#--#; s#:#---#' "$rwt/lean-toolchain")
lean=$HOME/.elan/toolchains/$tc/bin/lean
LEAN_PATH=$rwt/.lake/build/lib/lean "$lean" -R . -o build/GateR2/Research.olean GateR2/Research.lean || exit 1
for m in Ported Planted; do
  LEAN_PATH=$pwt/.lake/build/lib/lean "$lean" -R . -o build/GateR2/$m.olean GateR2/$m.lean > /dev/null || exit 1
done
rows=$(cut -f4 rows.tsv | paste -sd,)
GATE_EXTRA_PATH=$here/build bash "$tool/run_side.sh" "$rwt" --side research --work "$here/work" \
  --tree products --import GateR2.Research --show "$rows" \
  --out "$here/runs/$name-research.tsv" --report "$here/runs/$name-research-report.tsv"
for m in Ported Planted; do
  GATE_EXTRA_PATH=$here/build bash "$tool/run_side.sh" "$pwt" --side ported --work "$here/work" \
    --import GateR2.$m --out "$here/runs/$name-$m.tsv" --report "$here/runs/$name-$m-report.tsv"
  python3 -I "$here/../gate_compare.py" "runs/$name-research.tsv" "runs/$name-research-report.tsv" \
    "runs/$name-$m.tsv" "runs/$name-$m-report.tsv" declared-none.tsv > "runs/$name-compare-$m.txt"
  echo "$name against GateR2.$m: exit $?, $(tail -1 "runs/$name-compare-$m.txt")"
done
