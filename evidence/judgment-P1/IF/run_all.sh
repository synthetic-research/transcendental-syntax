#!/bin/sh
# IF: rerun every check. Usage: cd <this folder> || exit 1; sh run_all.sh
# About 3 minutes in all. Outputs go to out/.
python3 -I exec/sc_n_check.py > out/sc_n_check.rerun.out 2>&1
python3 -I c0_smoke.py > out/c0_smoke.out 2>&1
python3 -I c1_theorem1.py > out/c1_theorem1.out 2>&1
python3 -I c2_kleene.py > out/c2_kleene.out 2>&1
python3 -I c3_theorem2.py > out/c3_theorem2.out 2>&1
python3 -I c4_chatter.py > out/c4_chatter.out 2>&1
python3 -I c4b_far.py > out/c4b_far.out 2>&1
python3 -I c5_nxn.py > out/c5_nxn.out 2>&1
python3 -I c6_lists.py > out/c6_lists.out 2>&1
python3 -I c7_conserv.py > out/c7_conserv.out 2>&1
python3 -I c7b_disagree.py > out/c7b_disagree.out 2>&1
python3 -I c4c_decided.py > out/c4c_decided.out 2>&1
