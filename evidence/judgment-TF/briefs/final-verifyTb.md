# Verifier VTb: agent TFb's arrows, equations, closure principle and reuse

You are verifier VTb. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/verifyTb. Work at maximum care.

TFb's report is EVT/TFb/final-report.md, and the R-numbers below are its own. TFb assumed TFa's results as hypotheses (TFb-H1) and (TFb-H2). TFa has since reported them; its record is listed below.

## Claims to verify, in order of priority
1. **The pairing obstruction (R8), and the coordinator's correction.**
   - **TFb's behavioural form.** For any typed constellation P, internal sites allowed: if P passes [−p0(s), −p1(t)] ⊎ [+o(d)] exactly when d = c(s, t), then c depends on one argument.
   - **The coordinator's claim: this is false as stated.** The counterexample is in EVT/coordinator/r8_counterexample.py.
     - The ⅋-point and a star Y form a double link.
     - Y relays (s, d₁, t, d₂) to an internal case-typed site k, where a partial split accepts exactly the tuples with d ≠ pair(s, t).
     - A blank star supplies the one class when the cycle is unsolvable.
     - So P passes exactly at d = pair(s, t), and it fails ε and ∅.
     - Verify or refute this, by hand and with your own code. Check that P lies in the universe TFb's statement quantifies over: the typing, H3_c, the split's shape, and the blank star.
   - **The coordinator's corrected form.** Add the hypothesis that P passes [−p0(s), −p1(t)] ⊎ ε for all closed s and t. Every member of ⊢ (A⅋B)^⊥, A×B satisfies it. The coordinator's argument for the cyclic case runs as follows:
     - a correct diagram with consumer [+o(d)] becomes one with ε, so a cyclic component that is unsolvable against ε is unsolvable against every d;
     - then every d passes, or none does.
     - Check this argument, and TFb's other cases: the consumer outside the ⅋-point's component, and the tree case, including the variant in which another component supplies the class.
   - **Within R00's located universe.** Does the behavioural form hold without the ε hypothesis there, with no internal sites? Decide it for pairing at 2 × 2, and in general if you can.
   - **The execution form.** Check "it follows for P without internal links, via G4 (R10)". Check also the claim that pack is not a member.
2. **The closure principle (G4).**
   - R9 (Theorem G4.1): re-derive steps 1–6, the hypotheses (exhaustive, f determinate) and the two computed disagreement families.
   - R10: absolute points satisfy it iff the payload unifies with exactly one guard.
   - R11: the corollary. Its hypotheses are now TFa's G1/IC5 and G2′. Check also its refutation at the generic point.
   - R13: the SB2 calibration.
3. **Normal form and separation (R1, R2).**
   - η-ref's extra facts (i)–(iv), and the necessity of (i) and (iv).
   - The T₁ form with its three probe shapes, and the partial and empty arrows.
   - ≃_c as a congruence for composition.
4. **Elimination and the universal properties (R3–R7).**
   - Copairing, and arrows out of products.
   - XOR and |M_c^gen(2×2, 2)| = 16.
   - The ⅋ contrast: 8 arrows and 6 functions, pairwise separated. Check the MALL argument, and the claim that admitting ⊢ 2^⊥, as R_c's ε does, is like MIX0.
   - Product, coproduct and terminal object, with existence by membership and uniqueness by separation.
5. **β, η and necessity (R14–R16).** Recheck each separating test in R16.
6. **Reuse (R17–R20).**
   - δ_τ and the copiers, and the comonoid laws on the nose.
   - Naturality: on the nose for δ and the diagonal, up to ≃_c for ε. Check also that fresh outputs are not δ-natural.
   - R19 (absolute points up to ≃_c are their instance sets), and that absolute points do not form a product.
   - R20, the replication boundary.
7. **TFb's precisions on TS's Lemmas A–D (§1.10).** Check them against TS's report (EVT/TS/final-report.md): disjointness, determinacy and naturality.
8. **Conservativity (§1.8).**

## Also check the definitions
- TFb's `gvh.py` changed VH's sort check to look at every variable occurrence. Is that the regime's intended rule, and does it change any earlier verdict?
- TFb's arrows are determinate by definition. TFa reports members of ⊢ A^⊥, B that are not determinate. Which of TFb's results quantify over members, and which over admissible arrows? Is each one stated over the right class?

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

