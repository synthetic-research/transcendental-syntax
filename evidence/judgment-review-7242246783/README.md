# Evidence for items (1)–(3) of review 7242246783 (#58)

Each folder holds an agent's scripts, their outputs, and its record, as returned before posting. The posted records on #58 are authoritative, and the later ones carry dated corrections in place.

| Folder | Item | Record on #58 | Rerun |
|---|---|---|---|
| DG | (3), the diagonal obstruction and the exponential classification | 7283809000 | `python3 -I check_orbits.py` |
| VDG | the verifier of DG | 7284614656 | `python3 -I vdg_checks.py` |
| CP | (2), an intrinsic criterion for closed points | 7286207574 | `python3 -I cp_finite.py`, `cp_nat.py`, `cp_theoremB.py`, `cp_bundles.py` |
| VCP | the verifier of CP | 7288406392 | `python3 -I vcp_<name>.py` (sanity, A_finite, B_nat, D_theoremB, D_counts, E_bundles, F_sketch) |
| NF | (1), extensional observation by execution, P_ext | 7286622182 | `python3 -I nf_checks.py 8`, then `nf_checks2.py`, `nf_checks3.py`, `nf_pairs.py`, `nf_vr.py`, `nf_untyped.py`, `nf_lolli.py`, `nf_lolli3.py` |
| VNF | the verifier of NF | 7288430457 | `python3 -I vnf_<name>.py [args]`, with the arguments listed in its record |

Each script was rerun by the coordinator, with outputs identical apart from timing lines. The exceptions are NF's two lollipop scripts and `vnf_c3.py 8 60`, which were not rerun. CP's folder holds unchanged copies of `vh.py` and `tfsorts.py` from `../judgment-TF/TFa/`. All scripts use the standard library only.
