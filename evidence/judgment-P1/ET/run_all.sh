#!/bin/sh
# ET: reruns every script in order; each output file is overwritten.  Run from this folder.
set -e
for s in e0_smoke e1_ra e2_eq e3_exec e4_assoc e5_closure e6_family e8_members0 e9_incarnation; do
  python3 -I $s.py > $s.out 2>&1
done
echo '== (A) gcx0 patch on sorts without 0: digests of 3000 verdicts ==' > e7_conserv.out
ET_ENGINE=orig python3 -I e7_conserv.py >> e7_conserv.out 2>&1
ET_ENGINE=patched python3 -I e7_conserv.py >> e7_conserv.out 2>&1
python3 -I e7_conserv.py >> e7_conserv.out 2>&1
