# Evidence of review 32's P1 and P2 (#58, programme C3)

Review 32 (#58 issuecomment-7235747978) closed the finite type-former experiment, and set P1:
- derive determinacy from structural laws (agent DT);
- investigate compositionality at generic and correlated points (agent GC).

The P1 record is #58 issuecomment-7236434619. The source study SC is issuecomment-7236457831, and the phase report issuecomment-7236462179. Review 32's P2, the empty type, was answered by agent ET: record issuecomment-7237443079. The promotion package's addendum is issuecomment-7237456343.

## Contents
- `briefs/`: the briefs of DT and GC. Also the briefs of the agents that ran alongside them:
  - PP, the promotion package;
  - PR, the phase-report draft;
  - SC, the P2–P4 source study;
  - the verifiers VDT and VGC;
  - ET, the empty type (P2), and its verifier VET.
- `DT/`: DT's report (`final-report.md`), its executor `dt.py`, its scripts and outputs, and unmodified copies of the verifiers' executors in `ex/`.
- `GC/`: GC's report, its executor `gcx.py`, `vtbnd.py` (VTb's `vtb.py` with GC's marked label extension), the independent Rel model `relmodel.py`, and its scripts and outputs.
- Downloads, renders and copies of papers are left out.
- `SC/`: the P2–P4 source study: its report, scripts, the Pavaux version diffs and the reference lists. Downloads, PDF copies, renders and full-text extractions of the papers are left out.
- `PR/draft-report.md`: the phase-report draft as the agent delivered it, before my corrections.
- `PP/`: the promotion package: its report, `rename-map-final.tsv`, `unpromoted.tsv`, sizes, closures and imports, and its scripts. Three lists of main's declarations (about 2 MB each) are left out; `maindecls.py` regenerates them.
- `ET/`: the empty type (P2): ET's report, its code (`et.py`, `gcx0.py`, `members0.py`), its scripts `e0`–`e9` with their outputs, `run_all.sh`, its slips log, and unmodified executor copies in `ex/`. Paper copies, renders and text extractions are left out.
- `PP/addendum/`: PP's addendum on review 33's amendments 3–8: its report, `rename-map-v2.tsv` (which supersedes `rename-map-final.tsv` from wave 2 on), `api-reaudit.tsv`, `discharges.tsv`, and its scripts.
- `VGC/`: the verification of GC: its report, its independent executor `vgx.py`, scripts and outputs (record issuecomment-7237143897). Its copy of GC's folder is left out; it is `GC/` here. I reran its 10 scripts: all identical.

## Reruns
- **GC:** I reran its 9 scripts from copies, and all are identical apart from timings. `g3_unitprobe.py` prints nothing, as GC says.
- **DT:** I reran its 10 scripts with the parameters its report gives, and all are identical apart from timings.
- **ET:** I ran its `run_all.sh` from copies: all 10 outputs are byte-identical (`ET/rerun-log.txt`).
- **To rerun:** copy an agent's folder, `cd` into the copy, and run `python3 -I <script>.py > <script>.out`. DT's scripts take the environment parameters listed in its report, §4.

A research branch: not to be merged, and nothing here runs in CI.
