# Verifier VH: agent H's semantics of designated case analysis (B4)

You are verifier VH. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/verifyH. Work at maximum care. Verifier VJ checks agent J's results in parallel; you check H's.

## Claims to verify, in order of priority
H's report is EV/agentH/final-report.md, and the section numbers below are its own.
1. **Theorem η-ref** (§1.8): refining a star at a case-typed guard, by an exhaustive disjoint family, preserves ≃_c under P_sh. Check proof steps 1–6. Hunt for counterexamples among:
   - tests that carry splits themselves;
   - unions whose skeleton is cyclic;
   - mixed placements, with R00 literals beside case-typed leaves;
   - deep refinements on N;
   - refinements of a star that faces several consumers;
   - edge cases of H3_c;
   - stars with several case-typed rays.
2. **T3, the execution gate** (§1.5), which is the same as J's J1.1:
   - composition is branchwise substitution;
   - disjointness is preserved when the first arrow is determinate;
   - exhaustiveness;
   - associativity up to ~ps.
   Check also that nothing is frozen, and the count of saturated diagrams.
3. **The D2 analogue and congruence** (§1.10, §1.8):
   - ≃_c = ~Eη = same attachment and same ground functions, in T₁ form, for determinate arrows between ⅋-products of case types;
   - the probe and hub tests;
   - congruence for ∘ and ⅋.
4. **J's requirements and hypotheses** (§1.13): (P1)–(P4), (J-H3c) with the counterexample id_U ≃_c const û, and the sketches for (J-H5) and (J-H6). Complete each sketch or refute it.
5. **T1, T2 and the finiteness gate** (§§1.3, 1.6). Also the types as biorthogonals of their bases (§1.7), including the claim that N is exact over all depths.
6. **The necessity claims** (§1.8): dropping any one of the typed universe, the sorted variables, H3_c, the typed duality or the counting up to alternatives gives a separating test. Recheck each separating test.
7. **The common fragment** (§1.11): off case-typed sites P_sh is R00's pole, and no test with alternatives separates ~E-equivalent constellations.
8. **H's corrections to J** (§1.13): J1.5's junk clause, and the failure of J's illustrative pole on H's indirect test.

## Also check the definitions
- Are R_c's definitions consistent, and is P_sh's verdict well defined? Look at the identification of diagrams by shadows, at finiteness, and at what "one class" means when classes are identified.
- Are H's executor's choices faithful to the sources (thesis §§49.16–49.42; ES2022 Defs 2.11–2.27), apart from the declared changes (C1)–(C4)?

## Your role
You are an **independent adversarial verifier**. Your job is to find errors: false statements, gaps in proofs, hidden hypotheses, wrong counts, and definitions that do not do what is claimed. Confirming a claim is worth less than refuting one, so look hardest where a claim is decisive and least checked.
- **Re-derive every hand argument yourself**, step by step. Do not accept a step because the agent says so.
- **Do not trust the agents' scripts.** Write your own small executor or model from the definitions (the sources, and the regime as H's report defines it). Cross-check the computed claims with it, and state your bounds.
- **For each claim, give a verdict:**
  - **confirmed**, re-derived by you;
  - **refuted**, with an explicit counterexample, checked by you;
  - **gap**, the precise missing step or hypothesis, with your best corrected statement;
  - **not checked**, with the reason.
- If a claim is false as stated but true with a repair, give the repaired statement and say whether the results that depend on it survive.

## Background
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- B4 tests whether designated case analysis in a stellar regime gives a genuinely varying proof-relevant dependent family, with interaction-defined terms, coherent substitution and representable comprehension.

**The records on #58** (read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`):
- 7226312781: review 29, the decisions;
- 7227402696: agent J, checked by the coordinator;
- 7227551312: agent H, and the synthesis.

**R00** is the localised stellar model in `Experiments/LocalisedStellar`. A main reading copy at c00059e is /root/research-worktrees/transcendental-syntax/d2-reading.

**The evidence.** Paths are relative to EV = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-B4.
- EV/agentH/final-report.md: H's revised report. It defines the regime R_c: typed duality, the typed universe with sorted variables, H3_c, and the pole P_sh. Its §1.13 answers J's hypotheses.
- EV/agentJ/final-report.md: J's report, written in the coordinator's baseline R_c⁰.
- The agents' scripts and outputs are beside the reports. The B3 and earlier evidence is in the sibling folders judgment-Ib and judgment-I.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt. §§49.16–49.42 cover diagrams, saturation, correctness and execution, and §§62.9–62.13 cover several partners.
- ES2022 can be downloaded from https://arxiv.org/pdf/2207.08465v1 into a new subfolder of your folder.
- Seiller, *Interaction graphs: additives*: S/rd2-ig-add/p.txt.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read, but never edit or run anything in:
   - the evidence worktree;
   - d2-reading;
   - the source files;
   - the other agents' folders.
3. **No GitHub writes.** Read-only `gh api` calls that read #58 comments are allowed.
4. **Python** uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>` from your folder. Never use `python3 -` with a heredoc, and never use `-c`.
5. **Downloads** go into a new, empty subfolder. Read them with tools; never execute anything from them.
6. **Do not contact** other agents.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Labels
- [verified: you] for a claim you re-derived.
- [refuted: you] for a claim you refuted, with the counterexample.
- [gap: you] for a missing step or hypothesis.
- [computed: script] for your script, with its bounds.
- [source: …] for a statement read in a source, with section and page.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections:
0. **Verdicts in brief:** a table with one line per claim, giving the verdict and a one-line reason.
1. **Details,** claim by claim.
2. **Repairs:** the repaired statements, and what survives.
3. **Your independent code,** and how it differs from the agents'.
4. **Files and how to rerun them.**
5. **Slips.**

