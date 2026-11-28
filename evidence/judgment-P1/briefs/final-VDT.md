# Verifier VDT: agent DT's derivation of determinacy

You are verifier VDT. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VDT. Work at maximum care.

DT's report is EVP/DT/final-report.md, and the section labels below are its own. Its results decide whether determinacy is derived or supplied.

## Claims to verify, in order of priority
1. **D1-e: determinacy is not an orthogonality condition.** Adm(A, B)^⊥⊥ = ⊢ A^⊥, B at {i, o}.
   - Re-derive all three cases: cyclic, tree with k = 0, and tree with k = 1.
   - Find what the proof needs: the interface convention, the test class, the normal form of D1-b.
   - Say whether it survives with tests that have internal typed sites. Try TFa's replicating cyclic tests.
2. **D1-a: the members.** A typed constellation located at {i, o} is a member iff, up to pads, it is an exhaustive R_c-shaped split.
   - Re-derive the steps against [−i(c)] ⊎ ∅ and [−i(c)] ⊎ ε.
   - Hunt for members of other shapes:
     - pads inside stars;
     - stars with several rays at one site;
     - bystander stars;
     - splits whose alternatives carry extra rays;
     - overlapping guards;
     - ⅋-codomains.
3. **D1-b and D1-c: ≃_c is equality of R_f** on non-empty R_c-shaped candidates.
   - Check the verdict normal form, including the cyclic case with closed walks.
   - Check that Real⁺(B) can be smaller than all nonempty subsets.
   - At the ⅋-codomain, check D1-d's joint relations.
4. **D2–D4: the copy and discard laws and the theorem.**
   - The executed composites: that they stay in 𝒰_c with nothing frozen, and that the mixed alternatives are unsolvable.
   - The copy law holds iff every fibre has at most one element, iff every fresh variable has a one-value sort.
   - The on-the-nose form, and the counting formula |⟦t⟧| = ∏_v |V_{s(v)}|.
   - The discard law holds iff f is exhaustive.
   - The four-way equivalence, and the K3 analogue M_c^gen(A, B) = {members satisfying copy}/≃_c.
   - Beyond R_c shape, the minimal counterexample P = [+i(x), −o(⋆), −o(⋆)] at 1 → 1. Check that it satisfies both laws, and that it fails membership.
5. **D5 and D6.**
   - The exhaustive table (653 candidates over six type pairs), with your own enumeration.
   - The untyped universe, ⅋-domains, pack, and the one-value precision.
6. **DT's reading of K3 in Lean.** Check it against the source: Lemma S gives one star; (M2) gives two rays and a variable input; (M1) gives a unary term. Say which steps carry over to case-typed sites.
7. **DT's literature.** Check Fritz, arXiv:1908.07021v8, Def 2.1, Ex 2.6, Ex 8.1, Def 10.1 and Ex 10.8, on your own renders. Check also the attribution to Carboni–Walters's Lemma 2.5 as Fritz states it.

## Also check
- Whether DT's execution and composites agree with an independent implementation: yours, or VTb's from a copy.
- Whether "up to ≃_c" or "on the nose" is the right reading for the K3 analogue. Is the choice supplied, as DT says?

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

