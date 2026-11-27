# Verifier VJ: agent J's dependency, comprehension and adequacy results (B4)

You are verifier VJ. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/verifyJ. Work at maximum care. Verifier VH checks agent H's semantics in parallel; you check J's results.

J worked in the coordinator's baseline R_c⁰, under hypotheses (J-H1)–(J-H6) and the supply (J-S∞). H's regime R_c is described in EV/agentH/final-report.md, whose §1.13 answers each hypothesis. Check J's results **as consequences of H's answers**, and say where an answer is too weak for the result that uses it. Two cases need care:
- (J-H3c) holds only up to η at case-typed placements;
- (J-H5) and (J-H6) are only sketched.

## Claims to verify, in order of priority
J's report is EV/agentJ/final-report.md, and the section numbers below are its own.
1. **J3, comprehension for p:**
   - J3.1: a representing object is a single leaf;
   - J3.2: the criterion at finite stages, with total spaces of size Σ_d |p̄⁻¹(σ̄(d))|;
   - J3.3: stages N, where a pullback exists iff σ̄ is eventually b, with total space N;
   - J3.4: stability on C_c^fin and on the finite-to-one subcategory 𝒞_fto, with the pullback squares and mediators inside 𝒞_fto. Check also that 𝒞_fto is closed under composition and contains what J says.
2. **J1.5–J1.8, the classification:**
   - the arrows out of a finite type are the functions on its constants;
   - the arrows out of N are the finitely patterned maps;
   - C_c ≃ Fam_×(M_c);
   - products, no terminal object, slices;
   - sums: F ⊔ N ≅ N, and that N ⊔ N does not exist;
   - the pullback criterion in C_c^fin.
3. **J2, the fibres of p and the dependency gate:**
   - at stage B, 4, 2, 2 and 1 sections;
   - the fibre presheaves F_{const a} and F_{const b} are inequivalent on C_c/B.
4. **J4, pred:** its fibres, including two sections over id_N; the pullbacks along σ: N → N, which exist iff σ has finitely many zeros.
5. **J5, adequacy:** the comparison functor to FinSet. Check:
   - full and faithful on single-leaf domains;
   - M_c^fin ≃ FinSet_{≠∅} under (J-S∞);
   - neither full nor faithful from ⅋-domains;
   - pullbacks preserved.
6. **J6.1, the invariant:** a unary case-defined family between finite types is a proposition times a constant iff all its nonempty fibres have the same size.
7. **J7.1, the natural model:** strict reindexing on ≃_c-classes, strict on the nose with η-normal forms, and naturality of the comprehension bijection.
8. **The coordinator's reading** (record 7227551312, §2, "the cleanest form"):
   - in the single-leaf category M_c^fin, with every finite size supplied, U is terminal, one-leaf product types are products, and every nonempty pullback exists;
   - so p has stable comprehension there, with an absolute terminal context.

   Confirm this or refute it. Check in particular that the pullbacks and products of M_c^fin are also pullbacks and products in the relevant category, and that the sections of p are the same there.

## Independent model
Build your own model of the relevant categories from the definitions; do not reuse J's msem.py, rclib.py or rcexec.py. Cross-check J's counts with it, and state your bounds.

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

