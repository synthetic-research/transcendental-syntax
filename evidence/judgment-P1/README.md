# Evidence of review 32's P1, P2, P3 and P4 (#58, programme C3)

Review 32 (#58 issuecomment-7235747978) closed the finite type-former experiment, and set P1:
- derive determinacy from structural laws (agent DT);
- investigate compositionality at generic and correlated points (agent GC).

The P1 record is #58 issuecomment-7236434619. The source study SC is issuecomment-7236457831, and the phase report issuecomment-7236462179. Review 32's P2, the empty type, was answered by agent ET: record issuecomment-7237443079. The promotion package's addendum is issuecomment-7237456343. The verifications are VGC (issuecomment-7237143897), VDT (issuecomment-7238091634) and VET (issuecomment-7238094827). For P3, agent IF's record is issuecomment-7238256438 and agent IK's issuecomment-7238107856; their verifiers posted VIF (issuecomment-7238905935) and VIK (issuecomment-7238822093). For P4, agent RJ's record is issuecomment-7239353499 and agent RE's issuecomment-7239589034; their verifier VR posted issuecomment-7240128805.

## Contents
- `briefs/`: the briefs of DT and GC. Also the briefs of the agents that ran alongside them:
  - PP, the promotion package;
  - PR, the phase-report draft;
  - SC, the P2–P4 source study;
  - the verifiers VDT and VGC;
  - ET, the empty type (P2), and its verifier VET;
  - IF and IK, P3's two agents, and their verifiers VIF and VIK;
  - RJ and RE, P4's two agents on recursion (plan: the P3 synthesis, issuecomment-7238924693), and their verifier VR.
- `DT/`: DT's report (`final-report.md`), its executor `dt.py`, its scripts and outputs, and unmodified copies of the verifiers' executors in `ex/`.
- `GC/`: GC's report, its executor `gcx.py`, `vtbnd.py` (VTb's `vtb.py` with GC's marked label extension), the independent Rel model `relmodel.py`, and its scripts and outputs.
- Downloads, renders and copies of papers are left out.
- `SC/`: the P2–P4 source study: its report, scripts, the Pavaux version diffs and the reference lists. Downloads, PDF copies, renders and full-text extractions of the papers are left out.
- `PR/draft-report.md`: the phase-report draft as the agent delivered it, before my corrections.
- `PP/`: the promotion package: its report, `rename-map-final.tsv`, `unpromoted.tsv`, sizes, closures and imports, and its scripts. Three lists of main's declarations (about 2 MB each) are left out; `maindecls.py` regenerates them.
- `ET/`: the empty type (P2): ET's report, its code (`et.py`, `gcx0.py`, `members0.py`), its scripts `e0`–`e9` with their outputs, `run_all.sh`, its slips log, and unmodified executor copies in `ex/`. Paper copies, renders and text extractions are left out.
- `IF/`: P3's infinite formation and internal completeness: IF's report, its modules `nx.py` and `ifsem.py` and its executor copies in `exec/`, its scripts, and its outputs in `out/`. Paper copies, renders and text extractions are left out.
- `RJ/`: P4's judgment of recursive arrows: RJ's report, `rjlib.py` (with IK's `iklib.py`), its scripts and outputs (record issuecomment-7239353499). Its executor copies are VH's, TFa's and VTb's, as in `IK/ex/`.
- `RE/`: P4's execution and composition of recursive arrows: RE's report, its engine (`rec_engine.py`, `rec_pole.py`, `zoo.py`), its scripts and outputs (record issuecomment-7239589034). Its executor copies (VIK's and VH's) are in `VIK/` and `judgment-TF/`.
- `VR/`: the verification of RJ and RE: its report, its independent executor `vr_exec.py`, its checks (`vr_checks.py`, `vr_checks2.py`, `vr_checks3.py`, and `xre_checks.py`, which runs its examples on RE's engine), their outputs, `run_all.sh`, unmodified copies of RE's code in `exRE/`, and my rerun log (record issuecomment-7240128805). Its copies of the records and sources, its text extractions and its renders are left out.
- `VIF/`: the verification of IF: its report, its executor `vif.py`, its scripts and outputs (with two earlier runs it kept), and my rerun log. Its copy of IF's folder, the sources and the renders are left out.
- `VIK/`: the verification of IK: its report, its engine (`vikx.py`, `vikgen.py`, `vikorac.py`), its scripts and outputs, its rerun log, and in `ikadapter/` the adapter that runs IK's test families on its engine (`iklib_vik.py`, the `*_vik.py` scripts and outputs). Its copy of IK's folder, the download and the renders are left out.
- `IK/`: P3's arrows with N and infinite categorical structure: IK's report, `iklib.py`, its scripts and outputs, my rerun outputs in `IK/rerun/`, and unmodified executor copies in `ex/`. Paper copies, renders and text extractions are left out.
- `PP/addendum/`: PP's addendum on review 33's amendments 3–8: its report, `rename-map-v2.tsv` (which supersedes `rename-map-final.tsv` from wave 2 on), `api-reaudit.tsv`, `discharges.tsv`, and its scripts. `discharges.tsv` now has 70 rows, and `rename-map-v2.tsv` adds `CategoryData.categoryLaws` and, since wave 2, marks `ProbeR00.holdsSite_isSome` as replaced by `LocalisedStellar.holds_isSome`.
- `PP/gate/` and `PP/e15/`: PP's comparison tools for the cumulative gate (steps 5–7), with their test runs and the planted-mismatch scratch module, and its Lean probe of `FamHom` as an abbreviation of `TermCategory.Hom`.
- `VDT/`: the verification of DT: its report, its independent executor `vx.py` with `nf.py` and `terms.py`, its scripts and outputs, and my reruns in `VDT/rerun/` (record issuecomment-7238091634). Its copies of DT's folder and of the executors are left out; they are `DT/` here and in `judgment-TF/`.
- `VET/`: the verification of ET: its report, its independent executor `vx.py` with `vxlib.py` and `vxbridge.py`, its scripts and outputs, and my rerun log (record issuecomment-7238094827). Its copy of ET's folder is left out; it is `ET/` here.
- `VGC/`: the verification of GC: its report, its independent executor `vgx.py`, scripts and outputs (record issuecomment-7237143897). Its copy of GC's folder is left out; it is `GC/` here. I reran its 10 scripts: all identical.

## Reruns
- **GC:** I reran its 9 scripts from copies, and all are identical apart from timings. `g3_unitprobe.py` prints nothing, as GC says.
- **DT:** I reran its 10 scripts with the parameters its report gives, and all are identical apart from timings.
- **ET:** I ran its `run_all.sh` from copies: all 10 outputs are byte-identical (`ET/rerun-log.txt`).
- **VDT:** I reran its 20 scripts from copies, with its parameters. 18 are identical apart from timings, and `s1_terms` is identical up to the printing order of Python sets, which is hash-seeded. `d1b_cyclic`, which VDT stopped after two of its seven pairs, reproduces on those two pairs.
- **VET:** I ran its `run_all.sh` from copies: all 14 outputs are byte-identical (`VET/rerun-log.txt`).
- **IK:** I ran its `run_all.sh` from copies: all 12 outputs are identical apart from timing lines (`IK/rerun/`).
- **IF:** I ran its `run_all.sh` from copies: all 12 outputs are identical apart from timing and exit lines (`IF/rerun-log.txt`).
- **VIK:** I ran its `run_all.sh` from copies: all 30 outputs are identical apart from timing lines (`VIK/rerun-log.txt`).
- **VIF:** I ran its `run_all.sh` from copies: all 7 outputs are identical apart from timing lines (`VIF/rerun-log.txt`).
- **RJ:** I ran its `run_all.sh` from copies: all 5 outputs are identical apart from timing lines.
- **RE:** I ran its `run_all.sh` from copies: all 8 outputs are identical apart from timing lines.
- **VR:** I ran its `run_all.sh` from copies: all 4 outputs are byte-identical (`VR/rerun-log.txt`).
- **To rerun:** copy an agent's folder, `cd` into the copy, and run `python3 -I <script>.py > <script>.out`. DT's scripts take the environment parameters listed in its report, §4.

A research branch: not to be merged, and nothing here runs in CI.
