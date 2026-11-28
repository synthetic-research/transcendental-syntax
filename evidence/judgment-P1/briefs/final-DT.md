# Agent DT: determinacy from structural laws (review 32, P1a)

You are agent DT. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/DT. Work at maximum care, and do the critical checking yourself. Agent GC works in parallel on compositionality at generic points. I relay your member classification to GC.

## The question
Can functionality be characterised intrinsically through interaction, without excluding generic and correlated points from the behaviours? Concretely: is "f is ≃_c to an admissible (determinate, exhaustive) arrow" equivalent to preserving copying and discarding up to ≃_c, among arbitrary candidates?

**The fragment, fixed for your exit:**
- R_c⁺ as the briefs fix it;
- single-leaf generated types A and B, and their ⅋-stages in C_c;
- the candidates are the R_c-shaped constellations at {i: A, o: B}, whether members or not: typed stars [+i(π_k), −o(t_k)] with pairwise non-unifiable guards, where outputs may contain fresh variables and coverage may be partial.

Say also what happens beyond R_c-shape, if anything is decidable there.

**The exit:** the theorem in this fragment, or a minimal counterexample showing why it fails.

## Your gates, in order
**D0, the sources.**
- **The relational calibration** (review 32). A relation R ⊆ X×Y satisfies:
  - δ_Y∘R = (R×R)∘δ_X iff every fibre R(x) has at most one element;
  - ε_Y∘R = ε_X iff every fibre is nonempty.

  Re-prove both, and compare with Study 8's copying counterexample.
- **The literature on deterministic and total morphisms.** Read at least Fritz, "A synthetic approach to Markov kernels, conditional independence and theorems on sufficient statistics" (arXiv:1908.07021): deterministic morphisms in Markov and copy-discard categories, and the example of Rel.
  - If you can obtain it, also read Carboni–Walters, "Cartesian bicategories I" (1987), on maps as comonoid homomorphisms.
  - Cite only what you read. Label everything else [not read].
- **R00's K3 fullness in Lean.** Read `eq_typedClass_of_isCMor` and its steps. Say exactly how (M2) forces one star and (M1) forces a unary term, and which parts carry over to case-typed sites.

**D1, members up to ≃_c** (TFa's open problem 3).
- Classify the members of ⊢ A^⊥, B at {i, o}.
  - Are they all R_c-shaped? Settle whether multi-star members exist.
  - TFa's hypothesis: the members are the exhaustive "relational" splits, and their ≃_c-classes are the total maps from V_A to the nonempty realisable subsets of V_B, that is, instance sets.
- **The relational reading.** For a candidate f and a closed c, let R_f(c) = {d : f passes [−i(c)] ⊎ [+o(d)]}. VTa showed R_f(c) = ⟦t_kρ⟧ for the unique alternative k with c = π_kρ.
  - Decide whether ≃_c on members is exactly equality of R_f.
  - If ≃_c sees more, give the precise extra information, for example correlations between outputs.
- Do the same at the ⅋-codomain B⅋B and at the one-leaf product B×B. The copy law compares constellations there.

**D2, the copy law.** Compute by execution (the wired cut), for arbitrary candidates f:
- δ_B∘f and (f⅋f)∘δ_A, at {i, o₀, o₁};
- Diag_B∘f and (f×f)∘Diag_A, at {i, o}, where f×f is the joint refinement of f∘π₁ and f∘π₂.

Check that each composite stays in 𝒰_c. Then prove or refute: each pair is ≃_c iff every fibre R_f(c) is a singleton, which holds iff every fresh output variable has a one-value sort. Hypotheses, location and equality for each.

**D3, the discard law.** Prove or refute: ε_B∘f ≃_c ε_A iff f is exhaustive, for candidates that are not members. Say whether it is automatic among members.

**D4, the theorem.**
- Conclude, or give the minimal counterexample: f satisfies the copy and discard laws iff f is ≃_c to an admissible arrow.
- Then say whether M_c^gen's arrows are exactly the comonoid morphisms among members, up to ≃_c, as K3 says for R00. If so, determinacy is derived and no longer supplied.
- Say what remains supplied: δ, ε, Diag, the ⅋ and × constructions, and the typed universe.

**D5, calibration.** Compute R_f and the relational equations for small types and many candidates, in Rel as an independent model. Compare with the stellar ≃_c verdicts, case by case.

**D6, boundaries.** Cover:
- the one-leaf against the ⅋ form;
- ⅋-stage domains;
- what changes in the untyped universe, where VH's junk co-points force determinacy at the cost of the generic points;
- the one-value precision of VTa and VTb, and whether it is the only exception.

## Background (shared by DT and GC)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- **The finite type-former experiment is closed** (review 32). In the regime R_c⁺, generated one-leaf types have internal completeness, products, coproducts, β and η, and a genuinely varying dependent family with generated pullbacks and stable comprehension.
- **Its ceiling:** M_c^gen ≃ FinSet_{≠∅}.
- **Two things are supplied, not generated:**
  - **Determinacy.** M_c^gen's arrows are determinate by definition, and some members of ⊢ A^⊥, B are not.
  - **The behaviour of generic, partial and correlated members.** These carry observable structure that the determinate category does not see, such as pair(v, v) ≄_c pair(v, w).
- **Review 32's question:** can the conditions that make these structures mathematically legitimate, such as being a function, be explained through interaction?

**Read these #58 records first.** Use `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.
- 7235747978: review 32's decisions and my assessment. It includes my hypotheses for both of you.
- 7231008759: the type-former synthesis, now closed.
- 7230621504: verifiers VTa (on TFa) and VTs (on TS).
- 7230968090: verifier VTb (on TFb), including the settled pairing obstruction.
- 7230024791, 7230026267 and 7229504670: TFa, TFb and TS, corrected in place.
- 7228702956: VH's repairs of H's regime. These include η-ref and the bundle shadows.

**The evidence.** EVT = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-TF.
- EVT/briefs/final-TFa.md: its shared part fixes the baseline regime R_c⁺. That covers typed duality, the typed universe 𝒰_c with nested sorts, H3_c with bundles, the pole P_sh, VH's repairs, interface tests with blank stars, M_c^gen and C_c. **That regime is fixed for you.** Change it only where your gate requires, and state every change as supplied.
- EVT/TFa, EVT/TFb, EVT/TS: the agents' reports, executors and scripts. TFa's executor is `tfsorts.py` over `vh.py`; TFb's is `gvh.py`.
- EVT/verifyTa, verifyTb, verifyTs: the verifiers' reports and their independent executors, `vta.py`, `vtb.py` and `vts.py`.
  - vtb.py has an exact cover counter, and falls back to brute force for non-uniform bundles.
  - vta.py applies (P1) directly, and reports "inf".
- **Use any of these from copies in your folder**, and cross-check your decisive computations on a second executor. Say which you used.

**R00 in Lean** (read-only). A reading copy of main at c00059e is /root/research-worktrees/transcendental-syntax/d2-reading. The comonoid results are on /root/research-worktrees/transcendental-syntax/c3-r00-products (branch research/c3-r00-products), under `Probe/`:
- R00UnaryK3.lean and R00Composites.lean: K3 on literals, including the fullness `eq_typedClass_of_isCMor`. There (M2), ε-preservation, forces a one-star arrow, and (M1), δ-preservation, forces a unary term.
- R00GeneralK3.lean, R00ExplicitRep*.lean: K3 in general, and its explicit form.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Seiller, *Interaction graphs: additives*, as text: S/rd2-ig-add/p.txt.
- Pavaux: S/src31/dl-pavaux/pavaux.pdf.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. Read it on renders.
- Basaldella–Faggian: S/src31/dl-bf/bf.pdf.
- Locus Solum: S/target-B4/sourceSB/dl-locus/0.pdf.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt.
- The pasted "Foundational research" Studies 1–12, as text: S/studies/foundational-studies-1-12.txt.
  - Study 3 §7 is about forgetting correlations: the shared-versus-independent test, and full abstraction for relational existence tests.
  - Study 8 contains the relational copying counterexample, Δ∘r against (r×r)∘Δ.
- **Downloads.** You may download arXiv papers you need into a new, empty subfolder of your folder.
- **Reading.** Copy a PDF into your folder before use, and render the pages whose statements you cite.

## Method
- **Read the primary sources your gate rests on before proposing any construction** (review 31). Label each statement:
  - published, read on a page you cite;
  - verified, by you;
  - [hypothesis].
- **Every gate has a theorem-or-obstruction exit,** inside a stated fragment. A precise obstruction is a result.
- **Hand proofs come first.** Python checks are evidence only: state their bounds, and count overflow separately, never as a silent failure.
- **Every claim states** its hypotheses, its location and its equality (~ps, ~E, ≃_c).
- **Keep apart what interaction generates and what is supplied.**
- **The broader class.** Use execution defined independently of the category of determinate arrows, on the broader class of candidates. Do not presuppose the category whose construction you are trying to justify.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read, but never edit or run anything in:
   - the evidence worktree;
   - the research worktrees and d2-reading;
   - other agents' folders;
   - the source files.

   To run someone's script, copy it into your folder first.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **Python** uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>`.
   - Never use `python3 -`, `-c` or `-m`, in any form, not even a no-op.
   - If a command needs no Python, it must not mention Python.
5. **Downloads** go into a new, empty subfolder. Never execute anything from them.
6. **Do not contact** other agents, and launch no agents of your own.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Labels
- [hand: you]: your argument.
- [hand: X], [verified: X]: another agent's result, and whether you re-derived it.
- [computed: script]: your check, with its bounds and its overflow count.
- [published: …]: a statement read on a rendered page, with page and version.
- [hypothesis]: a conjecture.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections, in order:
0. **Answers in brief,** gate by gate: theorem, obstruction or open.
1. **Results,** each with its location and equality.
2. **What is generated and what is supplied.**
3. **Open problems.**
4. **Files, and how to rerun them.**
5. **Slips.**

