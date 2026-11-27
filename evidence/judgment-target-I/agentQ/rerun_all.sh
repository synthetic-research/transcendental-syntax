#!/bin/sh
# Agent Q: rerun the quick computations with saved outputs (all from this folder, python3 -I).
cd "$(dirname "$0")" || exit 1
python3 -I checks_main.py > checks_main.out 2>&1
python3 -I testP2.py > testP2.out 2>&1
python3 -I checkR2.py > checkR2.out 2>&1
for a in X XtX XpX XlX XtXd; do python3 -I search2.py $a 9 0 > search2_${a}_9_0.out 2>&1; done
python3 -I search2.py X 7 01 > search2_X_7_01.out 2>&1
python3 -I search2.py XtY 7 01 > search2_XtY_7_01.out 2>&1
python3 -I rot3.py 9 0 > rot3_9.out 2>&1
python3 -I crosscheck.py 9 > crosscheck_9.out 2>&1
python3 -I exposure2.py 9 > exposure2_9.out 2>&1
python3 -I fibres.py 9 0 > fibres_9.out 2>&1
echo done > rerun_all.done
