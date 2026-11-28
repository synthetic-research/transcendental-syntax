# Evidence of review 32's P1 (#58, programme C3)

Review 32 (#58 issuecomment-7235747978) closed the finite type-former experiment, and set P1:
- derive determinacy from structural laws (agent DT);
- investigate compositionality at generic and correlated points (agent GC).

The P1 record is #58 issuecomment-7236434619. The source study SC is issuecomment-7236457831, and the phase report issuecomment-7236462179.

## Contents
- `briefs/`: the briefs of DT and GC. Also the briefs of the agents that ran alongside them:
  - PP, the promotion package;
  - PR, the phase-report draft;
  - SC, the P2–P4 source study;
  - the verifiers VDT and VGC;
  - ET, the empty type (P2).
- `DT/`: DT's report (`final-report.md`), its executor `dt.py`, its scripts and outputs, and unmodified copies of the verifiers' executors in `ex/`.
- `GC/`: GC's report, its executor `gcx.py`, `vtbnd.py` (VTb's `vtb.py` with GC's marked label extension), the independent Rel model `relmodel.py`, and its scripts and outputs.
- Downloads, renders and copies of papers are left out.
- `SC/`: the P2–P4 source study: its report, scripts, the Pavaux version diffs and the reference lists. Downloads, PDF copies, renders and full-text extractions of the papers are left out.
- `PR/draft-report.md`: the phase-report draft as the agent delivered it, before my corrections.
- `PP/`: the promotion package: its report, `rename-map-final.tsv`, `unpromoted.tsv`, sizes, closures and imports, and its scripts. Three lists of main's declarations (about 2 MB each) are left out; `maindecls.py` regenerates them.
- `VGC/`: the verification of GC: its report, its independent executor `vgx.py`, scripts and outputs (record issuecomment-7237143897). Its copy of GC's folder is left out; it is `GC/` here. I reran its 10 scripts: all identical.

## Reruns
- **GC:** I reran its 9 scripts from copies, and all are identical apart from timings. `g3_unitprobe.py` prints nothing, as GC says.
- **DT:** I reran its 10 scripts with the parameters its report gives, and all are identical apart from timings.
- **To rerun:** copy an agent's folder, `cd` into the copy, and run `python3 -I <script>.py > <script>.out`. DT's scripts take the environment parameters listed in its report, §4.

A research branch: not to be merged, and nothing here runs in CI.
