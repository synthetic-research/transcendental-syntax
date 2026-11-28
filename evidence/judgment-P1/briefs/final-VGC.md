# Verifier VGC: agent GC's compositional semantics of members

You are verifier VGC. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VGC. Work at maximum care.

GC's report is EVP/GC/final-report.md, and the R-numbers below are its own. GC claims that, under a shadow-keeping execution, members compose into the category of total relations, whose comonoid morphisms are M_c^gen. It also claims that inside R_c⁺'s universe this is impossible.

## Claims to verify, in order of priority
1. **R12, the obstruction inside 𝒰_c.** Re-derive it:
   - the closure principle forces R_{g∘f} = R_g∘R_f;
   - the composite fibre {ab, ba} is not an instance set of 2×2;
   - an R_c⁺ member 1 → 2×2 is one star.

   Then decide whether some other execution could still satisfy the principle inside 𝒰_c.
2. **The construction (R6): Ex_sl and 𝒰_c^nd.** Check:
   - that it is well defined: labels are shadow classes, and labelled bundles are uniform multisets of (site, sign), with H3_c on labelled and inferred bundles;
   - that P_sh is unchanged;
   - that "the angelic reading is forced": re-derive the η₂ example against [−p(v)] ⊎ [+q(a)].
   - What exactly is supplied?
3. **R7, Theorem A, composition.**
   - The relation of g∘f is R_g∘R_f.
   - Composition is associative and unital up to ~ps.
   - ≃ is a congruence.
   - Members compose to members.
4. **R8, Theorem B, the closure principle.**
   - (B1): it holds at points that meet at least one guard, and fails exactly at points that meet none.
   - (B2): it holds for all members against all tests, cyclic ones included.
   - (B*): the general form.
5. **R9 and R11, Theorems C and E.** Check:
   - points up to ≃ are the nonempty unions of instance sets;
   - the co-points of 𝒰_c^nd, and the biorthogonal formula;
   - M^sl ≃ Rel_tot^{fin,≠∅}: faithful, full, functorial and essentially surjective;
   - that + is a coproduct and 1 is terminal;
   - that × is not a product, including the count |Hom(1, 2×2)| = 15;
   - that the Diag-, δ- and !-natural maps are exactly the functions.
6. **R10, conservativity.**
   - Unlabelled verdicts are unchanged.
   - Ex_sl = Ex on determinate arrows.
   - ≃ restricted to R_c-shaped arrows is ≃_c.
   - M_c^gen ≃ FinSet_{≠∅} is unchanged.
7. **R2–R5 and R13.**
   - The covering lemma, Lemma I (invariance) and R4's classification.
   - The criterion for one phenomenon (R5).
   - The dead constellation (R13): is it typed, is it in 𝒰_c^nd, and what does its non-located form cost?
8. **GC's sources.** Check each [published: …] citation on your own renders:
   - Seiller: Defs 16–18, 21–23 and 26; Thm 24; Cor 25; Def 66; §5.2;
   - Locus Solum: Def 12, Thms 1, 4, 5, 10 and 11, Cor 1.2, Exercise 2;
   - Basaldella–Faggian: §6.4, Defs 7.5, 8.9 and 9.1, Remark 7.3, Lemmas 9.2 and 9.4;
   - Eng's thesis: §§49.45–49.49.

   Say whether each analogy is stated with the right hypotheses.

## Also check
- That GC's two executors (gcx.py and vtbnd.py) agree with an independent implementation of Ex_sl, which you write from GC's definitions.
- Whether GC's R14 cross-check with DT agrees with DT's report (EVP/DT/final-report.md, D2–D4).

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
- **The closed experiment.** The finite type-former experiment is closed (review 32). In the regime R_c⁺, generated one-leaf types have internal completeness, products, coproducts, β and η, and stable comprehension. Its determinate category is M_c^gen ≃ FinSet_{≠∅}.
- **Review 32's P1** asks two questions. Can determinacy be derived from structural laws, copy and discard preservation, rather than supplied? And do the generic, partial and correlated members support a compositional semantics?
- **Two agents answered:**
  - DT, on determinacy;
  - GC, on compositionality at generic points.

  You are one of two verifiers: VDT checks DT, and VGC checks GC, in parallel.

**The #58 records.** Read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7236434619: the P1 record, DT's and GC's results checked by the coordinator;
- 7235747978: review 32's decisions and the coordinator's assessment;
- 7231008759: the closed type-former synthesis;
- 7230621504 and 7230968090: the type-former verifications VTa/VTs and VTb;
- 7230024791, 7230026267, 7229504670: TFa, TFb and TS, corrected in place.

**The evidence.** EVP = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1.
- EVP/briefs/: DT's and GC's briefs. Their shared part fixes the regime and the method.
- EVP/DT and EVP/GC: each agent's final-report.md, scripts and outputs.
- The type-former evidence, the baseline regime (briefs/final-TFa.md) and the verifiers' executors are in the sibling judgment-TF:
  - vta.py applies (P1) directly;
  - vtb.py has an exact cover counter;
  - vts.py.

**R00 in Lean** (read-only):
- the comonoid results: /root/research-worktrees/transcendental-syntax/c3-r00-products, under `Probe/`;
- main's reading copy: /root/research-worktrees/transcendental-syntax/d2-reading.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Seiller, *Interaction graphs: additives*: text at S/rd2-ig-add/p.txt. GC cites arXiv:1205.6557v5, which you may download.
- Locus Solum: S/target-B4/sourceSB/dl-locus/0.pdf.
- Basaldella–Faggian: S/src31/dl-bf/bf.pdf.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt.
- The pasted Foundational Studies 1–12: S/studies/foundational-studies-1-12.txt.
- Fritz: arXiv:1908.07021, which you may download.
- Copy a PDF into your folder before use, and render the pages you check.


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

