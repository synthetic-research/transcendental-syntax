#!/bin/sh
# VR: rerun every check.  Usage: cd <this folder> || exit 1; sh run_all.sh
for s in vr_checks vr_checks2 vr_checks3 xre_checks; do
  timeout 900 python3 -I $s.py > $s.out 2>&1 || echo "$s failed"
done
