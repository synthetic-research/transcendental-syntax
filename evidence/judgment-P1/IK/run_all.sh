#!/bin/sh
# Reruns every IK script; each writes its .out next to it. Run from this folder:
#   cd <this folder> || exit 1; sh run_all.sh
for s in k0_smoke k1_points a1_membership a2_classify a3_determinacy a3b_table a4_compose k2_adequacy k3_universal k4_pullbacks k5_recursion k6_conserv; do
  python3 -I $s.py > $s.out 2>&1 || echo "FAILED: $s"
done
