# Agent RJ: judging recursive arrows (review 32, P4)

You are agent RJ. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/RJ. Work at maximum care, and do the critical checking yourself.

## The question
P3 located recursion's gap. N is not an initial algebra in M_c^N, because the folds of finitely patterned algebras, parity first, are not arrows. A recursive constellation such as H's is-even is rejected, among other reasons because the generic point v of N is one of the sequent's tests (SC's R4).

**Your part: which tests should judge a recursive arrow, and what each choice costs.** The exit is a theorem or a precise obstruction for each convention, with the trade-off stated exactly. Nothing is adopted: the review decides.

## The gates
**J1, the obstruction under the interface convention** (theorem, or counterexample).
- **The setting:** P_sh, and R00's sequent convention. The sequent's tests are points of A ⊙ co-points of B, generic points included.
- **The claim:** no constellation of finite support located at {i : N, o : 2}, with or without internal sites, that computes parity on closed inputs, is a member of ⊢ N^⊥, 2.
- **More generally:** every member computes, on closed inputs, a function in PM.
- **Starting points:** SC's R4, IK's eventually-constant argument, and VIK's R1 sketch.
- Make "computes f on closed inputs" precise, for example through the closed-point graph probes, and say which shapes of constellation your proof covers.

**J2, the candidate conventions.** For each:
- give its exact definition, as a supplied item;
- say whether a constellation for parity is a member. Use H's is-even. If its shape needs a change to H3_c's even-split rule, take the change RE studies and say so;
- say which results survive:
  - P1–P3's internal completeness with the generic points (G1);
  - separation (Result S);
  - η-ref;
  - DT's copy-law theorem D4;
  - GC's composition, and ≃_c's congruence;
  - P2's initial object;
  - P3's PM structure on the non-recursive arrows.

The conventions:
- **(a) Per closed instance.** Count classes for each closed instance of the test's generic variables (H's `inst`). Check H's evidence for η-id, and settle SC's open problem 3 as far as you can: η-ref, the D2 analogue, (TS-H4), and internal completeness at the generic points.
- **(b) Closed tests only.** v stays a member of N, but is not a test of the sequent: for example, the sequent's tests are built from Bas_A instead of T_A. This is SC's R4(b) and open problem 4.
- **(c) Extra-site cyclic tests,** as at L′. Use VIF's findings: G1 fails at every sort with two closed values, v leaves every φ(X), and the co-points fall into infinitely many classes.
- **(d) The untyped universe.** VH found that there the types are the closed points only.

**J3, the trade-off.** Is there a theorem that generic points as tests and folds as members cannot coexist under a pole that requires finitely many classes? State it and prove it, or give its exact boundary.

**J4, judgment on closed inputs.** The thesis judges computation on closed inputs (§61.3). Compare that with (a) and (b).

**Conservativity, throughout.** For each convention, on the finite types and on the non-recursive arrows of M_c^N: are verdicts and ≃_c unchanged, or what changes?

**The relay.** Agent RE works in parallel on execution and composition, under convention (a). The coordinator relays between you.

## Background (shared by the P4 agents RJ and RE)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- **The finite type-former experiment is closed** (review 32). In the regime R_c⁺, generated one-leaf types have internal completeness, products, coproducts, β and η, and stable comprehension. Its determinate category is M_c^gen ≃ FinSet_{≠∅}.
- **P1, P2 and P3 are done and verified:**
  - **P1:** determinacy by the copy law, up to ≃_c. At the interface it is not an orthogonality condition.
  - **P1:** members compose into total relations under a shadow-keeping execution.
  - **P2:** the empty type, in a supplied extension.
  - **P3, for N = μX. 1 + X:**
    - formation by Kleene iteration, in closed form;
    - internal completeness, with the exactness theorem;
    - M_c^N ≅ PM, the maps given by finite pattern matching;
    - N is not an initial algebra, with parity as the witness;
    - the pole's verdicts are undecidable once a type has three N components (Theorem U).
- **Review 32's P4 is yours: recursion,** "establish the appropriate initial-algebra property and legitimate recursive execution". Two agents work on it in parallel:
  - RJ, on which tests judge a recursive arrow;
  - RE, on what recursive arrows are, how they execute and compose, and whether N becomes initial.

  The coordinator relays results between you. Do not contact each other.

**Read these #58 records first.** Use `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.
- **7238924693: the P3 synthesis.** It sets your plan. Read it first.
- 7238107856 (IK, corrected) and 7238822093 (VIK): arrows with N, M_c^N ≅ PM, why parity is missing, and Theorem U.
- 7238256438 (IF, corrected) and 7238905935 (VIF): formation, internal completeness, and the extra-site location L′.
- **7236457831: SC's source study.** Its conditions table, rows R1–R9 (recursion), is your design input. The full report is EVP/SC/final-report.md.
- 7235747978: review 32.
- 7236434619 (the P1 record, corrected), 7238091634 (VDT) and 7237143897 (VGC): determinacy, composition, and the interface convention.
- 7237443079 (P2) and 7238094827 (VET): the empty type.
- **7228702956: VH's repairs of H's regime,** including η-ref and the bundle shadows.
- **7227551312: the B4 synthesis.** It covers H's is-even and H's per-instance class count `inst`. 7228202609 is VJ.
- 7230024791 (TFa), 7230026267 (TFb) and 7229504670 (TS), corrected in place.

**The evidence.** The worktree root is /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence.
- **EVP = <root>/judgment-P1:**
  - IK and VIK. VIK's `vikx.py` has an exact closed-walk oracle; its Theorem U scripts are `v4_tfix` and `v4b_notime`;
  - IF and VIF. VIF's `v4_chatter` covers L′;
  - ET and VET; DT and VDT; GC and VGC;
  - SC, with `n_check.py`.
- **EVB = <root>/judgment-B4:** agentH, with H's regime, is-even, `inst` and `rc.py`; verifyH (VH); agentJ; verifyJ.
- **EVT = <root>/judgment-TF:** the baseline regime in briefs/final-TFa.md. **That regime is fixed for you.** Change it only where your gate requires, and state every change as supplied. The executors `vta.py` and `vtb.py` are in verifyTa and verifyTb.
- **Use executors from copies in your folder.** Cross-check decisive computations on a second executor, and say which you used.

**R00 in Lean** (read-only): main's reading copy, /root/research-worktrees/transcendental-syntax/d2-reading. Its finite support is `SupportBelow`, and its `Universe` is in Experiments/LocalisedStellar/Core.lean.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- **Baelde–Doumane–Saurin, CSL 2015:** S/target-P1/ET/src/bds-csl2015.pdf. It covers circular proofs, the validity condition (Def 39, Prop 49), productive equations (Def 24) and ν's soundness (Prop 28).
- **Terui's preprint:** S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. It covers:
  - finite generators;
  - Prop 2.19;
  - Remark 2.20 ("It is essential to use cuts …");
  - Thm 2.23 (DFAs);
  - Thm 3.3 (r.e.).
- **Eng's thesis v2:** S/target-P1/ET/src/eng-thesis-v2.pdf, with text at S/thesis-check/thesis.txt. It covers:
  - §48.14: countable families of stars;
  - §§61–62: automata and iteration, with §62.4 (unsaturated chains), §62.6 (size-decreasing cycles) and §62.8 ("only cycles make iteration/loops possible");
  - p. 383, the open problems.
- **Pavaux,** arXiv v1: S/src31/dl-pavaux/pavaux.pdf.
- **Locus Solum:** S/target-B4/sourceSB/dl-locus/0.pdf.
- **Downloads.** The works BDS cite on circular proofs and initial algebras (Santocanale; Fortier–Santocanale) have not been obtained. You may download arXiv papers into a new, empty subfolder.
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

