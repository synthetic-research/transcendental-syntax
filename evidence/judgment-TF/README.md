# Evidence of the type-former experiment (#58, programme C3)

**Closed by review 32 (#58 issuecomment-7235747978)** as a positive result relative to the supplied interaction regime: finite, set-level dependent mathematics, M_c^gen ≃ FinSet_{≠∅}. The synthesis is #58 issuecomment-7231008759, and the verifications are issuecomment-7230621504 (VTa, VTs) and issuecomment-7230968090 (VTb).

After reviews 30 and 31, and once VH, VJ, SA and SB had reported (#58 issuecomment-7228757402, §4), three agents ran:
- TFa: formation and internal completeness, for points and for tests;
- TFb: arrows, equations, the closure principle and reuse;
- TS: generated total spaces and dependency.

Their #58 records:
- TS: issuecomment-7229504670;
- TFa: issuecomment-7230024791;
- TFb: issuecomment-7230026267. It includes my counterexample to TFb's pairing theorem as stated. My one-hypothesis repair there was itself refuted by VTb, and the record is corrected in place.

## Contents
- `briefs/`: the three agents' briefs, and the briefs of the verifiers VTa, VTb and VTs.
- `TS/`, `TFa/`, `TFb/`: each agent's final report (`final-report.md`), scripts and outputs. Copies of the papers and page renders are left out.
- `verifyTa/`, `verifyTb/` and `verifyTs/`: the verifiers' reports (`final-report.md`), their own executors (`vta.py`, `vtb.py`, `vts.py`), scripts and outputs, with copies of the agents' code they ran (`xrun/`, `agentcopies/`, `tfa_copy/`, `ts_copy/`). Their #58 records: VTa and VTs issuecomment-7230621504; VTb issuecomment-7230968090.
- `coordinator/`: my checks.
  - `r8_counterexample.py` runs a constellation that refutes TFb's R8 (behavioural form, as stated) on TFb's executor `gvh.py`.
  - `r8_counterexample_tfa.py` runs the same constellation on TFa's `tfsorts.py`.
  - `pu_check.py` builds VTb's P_u from VTb's description, on `gvh.py`. P_u refutes my repair: it passes every ε-test, and passes the pairing probes exactly at d = pair(s, t).
  - Each `.out` beside its script is that script's output.

## Reruns
- I reran every agent script from copies: TS 8 of 8, TFa 11 of 11 and TFb 9 of 9. The outputs are identical apart from timing lines.
- TFb's outputs end with an extra `exit 0` line, which TFb appended itself.
- I reran VTa's 10 scripts and VTs's 9. All are identical apart from timings, except VTs's `v12_gates`. One of its random batteries is seeded with Python's per-run string hash (line 110), so its overflow count varies between runs (0 in VTs's run, 5 in mine). Its separation count is 0 in both.
- I reran VTb's 18 scripts: all identical apart from timings.
- **To rerun:** copy an agent's folder, `cd` into the copy, and run `python3 -I <script>.py > <script>.out`.
- **To rerun my checks:** keep `coordinator/` beside `TFa/` and `TFb/`.

A research branch: not to be merged, and nothing here runs in CI.
