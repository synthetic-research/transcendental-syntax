#!/bin/sh
# RJ: rerun every script from this folder (about 1 minute in all)
for s in j1_generic j2_iseven j2_diag j2a_inst j2b_extra; do python3 -I $s.py > $s.out; done
