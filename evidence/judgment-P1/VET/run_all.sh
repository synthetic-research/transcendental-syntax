#!/bin/sh
# VET: reruns every script in order from this folder; each output is overwritten.
set -e
for s in v0_smoke v1_crosscheck v2_obstruction v3_ex0 v4_e6e7 v5_e9 v6_e10 v7_conserv v8_etfamilies v9_op2 v10_misc v11_execcross v12_labelcross v13_partF_vta; do
  python3 -I $s.py > $s.out 2>&1
done
