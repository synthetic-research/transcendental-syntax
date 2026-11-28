#!/bin/sh
# VIK: rerun every check.  From this folder:  cd <this folder> || exit 1; sh run_all.sh
for s in v0_selftest v0b_splits v1_lemmaL v2_membership v3_separation v4_tfix v4b_notime v5_compose v6_k4k5 v7_misc; do
  python3 -I $s.py > $s.out 2>&1 || echo "FAILED: $s"
done
# IK's own test families on VIK's engine (adapter ikcopy/iklib_vik.py), and IK's unmodified scripts
cd ikcopy || exit 1
for s in k1_points a1_membership a2_classify a3_determinacy a4_compose k3_universal k4_pullbacks k5_recursion; do
  python3 -I ${s}_vik.py > ${s}_vik.out 2>&1 || echo "FAILED: ${s}_vik"
done
sh run_all.sh
