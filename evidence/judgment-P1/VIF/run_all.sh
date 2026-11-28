# VIF: rerun my checks. Usage: cd <this folder> || exit 1; sh run_all.sh   (about 2 minutes)
for s in v0_smoke v1_theorem1 v2_kleene v3_nxn v4_chatter v5_exact_lists_sums v6_conserv_cmp; do
  python3 -I $s.py > $s.out 2>&1
  echo "$s exit $?"
done
