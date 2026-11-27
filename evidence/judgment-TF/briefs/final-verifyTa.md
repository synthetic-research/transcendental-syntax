# Verifier VTa: agent TFa's formation and internal completeness

You are verifier VTa. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/verifyTa. Work at maximum care.

TFa's report is EVT/TFa/final-report.md, and the section numbers below are its own. Its results are decisive: B4's restricted positive result and TS's exit both rest on the test-side internal completeness it claims (§1.5).

## Claims to verify, in order of priority
1. **The co-points (G2′, §0 item 1, §1.5).**
   - At the type's own site, in 𝒰_c with nested sorts, the co-points of a generated type are exactly:
     - ∅;
     - total single consumers;
     - exhaustive disjoint typed splits, non-linear guards included;
     - all up to pads and renaming.
   - Up to ≃_c, only ∅ and ε remain.
   - Re-derive Lemma B, including its first bullet (a − ray in the test), and the count formula. Hunt for co-points outside the list among:
     - pads inside consumer or blank stars;
     - several consumers with unifiable guards;
     - stars with several rays at the site;
     - − rays;
     - splits whose alternatives carry pads;
     - non-linear guards that overlap only on some closed values.
   - Check the step from "every point passes" to "every closed point passes".
2. **Membership is S^⊥ (§0 item 3, §1.5).**
   - Read R00's `tests`, `placedTests`, `placed` and `sequent` yourself.
   - Decide whether applying that convention to case-typed sequents gives exactly {[−i(a)] ⊎ C : a a point of A, C a co-point of B} as the tests of ⊢ A^⊥, B, at the root placement.
   - Say what is supplied in that step. For example: the convention is R00's, applied to a regime that R00 does not contain.
3. **(TS-H4) = (J-H6) (§1.5).** An R_c-admissible arrow is a member iff it is exhaustive. Re-derive both directions for every co-point, including non-closed points of A. Also check:
   - the ⅋-stage extension (§0 item 5): domains as typed ⅋-points, and codomains with the "decorated" variants;
   - the claim that the decorations change no verdict because of R00's `rightSigns`;
   - the non-determinate members (§0 item 6): that they are members, and that graph probes separate them from every admissible arrow.
4. **Lemma A, Lemma C (root forcing), Theorem 2, IC3 and IC5 (§§1.1, 1.3).** Check:
   - that every member of every X^⊥⊥ is a single-star point, literally;
   - Theorem 2's formula for X^⊥⊥, with its two inclusions;
   - equality of points as equality of instance sets, and the value-side expansion sketch;
   - the correlated points and their separating tests.
5. **The ludics routes (§1.4).**
   - Locus Solum's superposition lemma and its shape condition.
   - Basaldella–Faggian's (⋆), "for every test, at any location".
   - The rectangle condition for correlated pairs, and the general formulas for (inl G ∪ inr H)^⊥⊥ and pair(G, H)^⊥⊥.
   - Check each [source: …] citation on your own renders: LS Thm 11 (p. 40), Def 29 and Prop 8 (p. 38); BF Prop 5.1 (p. 25), (⋆) and Remark 5.2 (p. 26); Terui p. 42; Pavaux p. 5. Say whether each analogy is stated with the right hypotheses.
6. **Location (§1.2).**
   - Theorem 1 (instance-set semantics) and the calibration table.
   - The new cyclic test with case-typed extra sites, which rejects the generic point.
   - The sketch that forest skeletons with typed extra sites reject no typed point: complete it or refute it.
7. **The empty type (§1.6):** ∅^⊥⊥ = ∅, the Z1 failures, A + 0 ≅ A under Z2, and the claim that 0 is not an object of M_c^gen (leaf coverage, and composition with the empty constellation).
8. **Conservativity (§1.7):** the R00 fragment; B, E and N; the translation φ; and D2 on the common fragment. Check also that ≃_c is strictly coarser than ~E off it.

## Also check the definitions
- Is P_sh's verdict well defined on the tests TFa uses? Consider shadows, pads inside alternatives and blank stars.
- TFa patched VH's `skel`, which crashed on a pad inside a split alternative. Is the patch a crash fix only, or does it change verdicts?

## Your role
You are an **independent adversarial verifier**. Your job is to find errors: false statements, gaps in proofs, hidden hypotheses, wrong counts, and definitions that do not do what is claimed. Confirming a claim is worth less than refuting one, so look hardest where a claim is decisive and least checked.
- **Re-derive every hand argument yourself**, step by step. Do not accept a step because the agent says so.
- **Do not trust the agents' scripts.** Write your own small executor or model from the definitions: the regime as the briefs and H's report define it, with VH's repairs. Cross-check the computed claims with it, and state your bounds. Two of the agents extended VH's executor independently: TFa's `tfsorts.py` and TFb's `gvh.py`. You may also run one agent's test families through the other agent's executor, from copies in your folder; say which you did.
- **For each claim, give a verdict:**
  - **confirmed**, re-derived by you;
  - **refuted**, with an explicit counterexample, checked by you;
  - **gap**, the precise missing step or hypothesis, with your best corrected statement;
  - **not checked**, with the reason.
- If a claim is false as stated but true with a repair, give the repaired statement and say whether the results that depend on it survive.
- Every verdict names its hypotheses, its location and its equality (~ps, ~E, ≃_c).

## Background
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- The type-former experiment asks two things. Can *types themselves* (constructors, equations, universal properties) be generated by interaction from a small basis, rather than supplied? And can a genuinely varying dependent family then have *generated* total spaces?
- Three agents have reported: TFa (formation and internal completeness), TFb (arrows, equations, the closure principle, reuse) and TS (generated total spaces and dependency). You are one of three verifiers, VTa, VTb and VTs, one per report. The others check the other two reports in parallel.

**The #58 records.** Read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7227703178: review 30, the decision. Its §2 explains why one-leaf types carry their structure in payloads, while the cut acts on sites.
- 7227813329: review 31, primary sources and internal completeness. Read it with its in-place corrections.
- 7227551312: the B4 synthesis, corrected in place.
- 7228702956: verifier VH on agent H. It repairs η-ref and names the open condition: test-side internal completeness.
- 7228202609: verifier VJ on agent J. It contains the attachment artefact.
- 7228541421 and 7228757402: the source studies SA and SB. SB's §4 is this experiment's plan.
- 7229504670: TS's record, checked by the coordinator.
- 7230024791: TFa's record, checked by the coordinator.
- 7230026267: TFb's record. It includes the coordinator's counterexample to TFb's pairing theorem as stated.

**The evidence.** EVT = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-TF.
- EVT/briefs/final-TFa.md, final-TFb.md and final-TS.md: the agents' briefs. Their shared part fixes the baseline regime R_c⁺: typed duality, the typed universe with nested sorts, H3_c, the pole P_sh, VH's repairs, the interface convention for tests, and the categories M_c^gen and C_c.
- EVT/TFa, EVT/TFb and EVT/TS: each agent's final-report.md, scripts and outputs.
- EVT/coordinator: the coordinator's check scripts and outputs.
- The B4 evidence is in the sibling folder judgment-B4. It has H's definitions (agentH/final-report.md §1.2) and VH's executor and repairs (verifyH/vh.py, vharrows.py and final-report.md §2).

**R00** is the localised stellar model in `Experiments/LocalisedStellar`. A reading copy of main at c00059e is /root/research-worktrees/transcendental-syntax/d2-reading. The sequent convention is in `Experiments/LocalisedStellar/Interpretation.lean` (`tests`, `placedTests`, `placed` and `sequent`) and in `TranscendentalSyntax/BehaviourConnectives.lean` (`pretensor`).

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Pavaux: S/src31/dl-pavaux/pavaux.pdf.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. Its text is not extractable, so read it on renders.
- Basaldella–Faggian: S/src31/dl-bf/bf.pdf.
- Locus Solum: S/target-B4/sourceSB/dl-locus/0.pdf.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt. §§49.16–49.42 cover diagrams, saturation, correctness and execution.
- Copy a PDF into your folder before use, and render the pages whose statements you check.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read, but never edit or run anything in:
   - the evidence worktree;
   - d2-reading;
   - the source files;
   - other agents' folders.

   To run an agent's script, copy it into your folder first.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **Python** uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>`.
   - Never use `python3 -`, `-c` or `-m`, in any form. This includes a no-op such as `python3 -I -c 'pass'`.
   - If a command needs no Python, it must not mention Python.
5. **Downloads** go into a new, empty subfolder. Never execute anything from them.
6. **Do not contact** other agents, and launch no agents of your own.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Labels
- [verified: you]: a claim you re-derived.
- [refuted: you]: a claim you refuted, with the counterexample.
- [gap: you]: a missing step or hypothesis.
- [computed: script]: your check, with its bounds and its overflow count.
- [source: …]: a statement read on a rendered page, with page and version.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections, in order:
0. **Verdicts in brief:** a table with one line per claim, giving the verdict and a one-line reason.
1. **Details,** claim by claim.
2. **Repairs:** the repaired statements, and what survives.
3. **Your independent code,** and how it differs from the agents'.
4. **Files, and how to rerun them.**
5. **Slips.**

