#!/bin/sh
# RE: rerun every check from this folder (start with: cd <this folder> || exit 1)
for s in e1_shape e1_membership e1_shadows e1_acyclic e2_closed e3_compose e4_initial e5_conserv; do
  python3 -I $s.py > $s.out 2>&1
  echo "$s exit $?"
done
