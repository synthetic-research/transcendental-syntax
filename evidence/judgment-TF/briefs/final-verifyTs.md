# Verifier VTs: agent TS's generated total spaces and dependency

You are verifier VTs. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/verifyTs. Work at maximum care.

TS's report is EVT/TS/final-report.md, and the section numbers below are its own. TS reached review 30's exit conditionally on (TS-H4): an admissible single-leaf arrow is a member iff it is exhaustive. TFa has since claimed (TS-H4) as a theorem. TFb has checked TS's Lemmas A–D independently, with precisions. Their records are listed below. Nobody has yet checked Theorems 3 and 4.

## Claims to verify, in order of priority
1. **Theorem 3, generated pullbacks uniformly in σ (§1.3).**
   - **The construction.** The pieces are the guards of the executed cut D∘(σ×q), where:
     - D = [pair(z, z) ↦ ⋆] recognises the diagonal by variable sharing;
     - σ×q is the joint split.
   - P is the sum, over the pieces, of the products of each piece's variable sorts. The legs are read off the pieces.
   - Check:
     - that P is a generated type for every exhaustive σ, and that the legs are R_c-admissible: typed, determinate and disjoint;
     - that the square commutes on the nose;
     - that the mediator r°∘⟨τ, u⟩ is total exactly on cones;
     - that uniqueness holds.
   - **The key lemma.** For closed d and x: σ̄(d) = q̄(x) iff pair(d, x) is an instance of a piece, and then of exactly one piece, with a unique instance. Re-derive it for non-linear guards and nested sorts.
   - **"Uniformly in σ".** Is the construction one rule, applied by execution? Or does it use a choice made per σ, such as the canonical ordering?
   - **The instances:** full splits, id_B, the kernel pair of p, the 16 σ out of 2×2, and the non-linear EQ.
2. **Theorem 4, stable comprehension (§1.4).**
   - A natural model on M_c^gen with 1 terminal.
   - Representability C(Δ, Γ.A) ≅ Σ_{f ∈ C(Δ,Γ)} Tm_Δ(A[f]), natural in Δ.
   - Stability by pasting.
   - Reindexing that is strict on ≃_c-classes, and on the nose on canonical presentations.
   - Check every naturality square that the proof needs.
3. **The family and the dependency gate (§§1.1, 1.2).**
   - p's membership and its comonoid-morphism properties.
   - The section counts 2^{#σ̄⁻¹(a)} at the stages 1, B and E, computed through executed cuts.
   - The claim that VJ's attachment artefact cannot arise at single-leaf stages.
4. **Lemmas A–D (§1.0), against TFb's precisions.**
   - Disjointness needs a determinate first factor.
   - Lemma C holds only for determinate arrows.
   - "δ-natural on the nose" does not follow from Lemma D.
   - TFa reports non-determinate members of ⊢ A^⊥, B. Check that every universal property TS proves quantifies over admissible, determinate arrows, and that nothing silently uses "member" in place of "arrow".
5. **Adequacy (§1.5).** M_c^gen ≃ FinSet_{≠∅}, with each P_σ sent to FinSet's pullback, and the list of differences from FinSet. Check that FinSet is used only as an oracle in the proofs of Theorems 3 and 4.
6. **The "mystery of incarnation".** Tm_{Δ₁+Δ₂}(σ) ≅ Tm_{Δ₁}(σ∘ι₁) × Tm_{Δ₂}(σ∘ι₂), with η in incarnation's role. Check TS's reading of Terui's preprint, pp. 40–41, on your own renders.
7. **Lemma U (§1.6).**
   - (U4) fails: p has no one-rule presentation.
   - Every single-rule display map X → B is a proposition times a constant.
8. **The generated-or-supplied table (§2).** Is anything listed as generated actually supplied? Consider:
   - the pairing as a joint refinement;
   - the canonical ordering;
   - the choice of D;
   - the quantification over stages;
   - determinacy.
9. **The dependence on (TS-H4).** Using TFa's report, decide whether (TS-H4) now holds in the generality TS uses. That includes non-closed points of the domain, and the stages E and 2×2. Say whether any of TS's results are still conditional.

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

