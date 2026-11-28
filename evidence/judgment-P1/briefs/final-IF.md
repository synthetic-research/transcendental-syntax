# Agent IF: infinite inductive behaviours, formation and internal completeness (review 32, P3)

You are agent IF. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/IF. Work at maximum care, and do the critical checking yourself.

## The question
Review 32 distinguishes four increasingly demanding results for the natural numbers, N = μX. 1 + X:

| Gate | Required mathematical result (review 32) |
|---|---|
| Infinite formation | Construct the natural-number behaviour from finite approximations |
| Internal completeness | Characterise all its members, including generic points |
| Infinite categorical structure | Establish sums, products and the relevant universal properties |
| Recursion | Establish the appropriate initial-algebra property and legitimate recursive execution |

**Yours are the first two.** Agent IK works on the third, in parallel. Recursion is P4, a separate gate: say what your results imply for it, but do not attempt it.

Review 32: "The first source-guided investigation should compare the conditions of Pavaux's Theorem 30 and Proposition 34 with the actual closure and observation properties of R_c⁺." It also says: "Having constructor-generated natural-number terms does not establish that N is an initial algebra."

**The exit:** for each gate, a theorem within a stated fragment, or a precise obstruction.

## The gates
**F, infinite formation.**
1. **The carrier.** Fix it exactly:
   - the sort N with constructors z and s;
   - Z2;
   - the operation φ(X) = 1 + X on R_c⁺ behaviours over N, built from TFa's generated sum.

   Say what is supplied: the sort and its constructors are, as the finite sorts were.
2. **Kleene, closed form** (SC's I2). Prove by hand that (⋃_n φⁿ(∅))^⊥⊥ = T_N = lfp φ.
3. **Pavaux's Theorem 30 and Proposition 34, the closure-free form** (SC's I3).
   - Map each hypothesis to its R_c⁺ analogue, and check each one: simple, regular, and |A_n| ⊆ |A_{n+1}|.
   - SC found that the conclusion fails from ∅, because the closure adds v and every sⁿ(v), and that it holds from {v}. Prove both, or refute them.
   - Read Pavaux's proof of Theorem 30 (arXiv pp. 39–41). Say which of its steps has an R_c⁺ counterpart, and where it breaks. Is the infinite-chattering counter-design matched by anything in R_c⁺?
   - SC proposed v "in ✠'s place" as the seed. SB found that the generic point is not a daimon. Reconcile the two: what exactly does v share with ✠, and what not?
4. **Fixed points and degenerate patterns** (SC's I1, I6, I7).
   - lfp = gfp at one leaf.
   - ν with finite terms.
   - Pavaux's Nat′ = μX.X is ✠. What is μX.X in R_c⁺? Compare with ET's empty type.
5. **Beyond N.** Lists over 2 (μX. 1 + 2 × X) and N + N, as far as a bounded effort allows.

**IC, internal completeness.**
1. **The members of T_N,** generic points included (C1).
2. **Its co-points** (C2).
3. **The exact biorthogonal of every set of N-points** (C3, TFa's Theorem 2 formula), infinite sets included.
4. **N × N.**
   - Prove SC's counterexample to Theorem 2's formula for N × N.
   - Give the exact biorthogonal for N × N if you can (SC's open problem 2).
   - Say whether internal completeness for the generated type N × N survives the failure of the formula.
5. **Terui's form** (I4): ClosedPts(X^⊥⊥) = X for every set X of numerals.
6. **Infinite sums** (I5): Locus Solum's Theorem 11 has no analogue over infinite index sets. Confirm, and say what that costs.

**Conservativity, throughout.**
- Verdicts and ≃_c on the finite types are unchanged.
- M_c^gen ≃ FinSet_{≠∅} is unchanged.
- State any change to the regime as supplied, with its reason.

## Background (shared by the P3 agents IF and IK)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- **The finite type-former experiment is closed** (review 32). In the regime R_c⁺, generated one-leaf types have internal completeness, products, coproducts, β and η, and a genuinely varying dependent family with generated pullbacks and stable comprehension. Its ceiling is M_c^gen ≃ FinSet_{≠∅}.
- **P1 is done and verified.**
  - Among members, the copy law selects the functions, up to ≃_c (agent DT; verifier VDT).
  - At the interface, determinacy is not an orthogonality condition.
  - Members compose into total relations under a shadow-keeping execution (agent GC; verifier VGC).
- **P2 is done, and its verification is running.** With supplied items (the sort 0 with Z2, relaxed admissibility, and concealing at cut sites), R_c⁺ gets a strict initial object, and M⁰ ≃ FinSet (agent ET).
- **Review 32's P3 is yours: infinite inductive behaviours.** Two agents work on it in parallel:
  - IF on formation and internal completeness;
  - IK on arrows and categorical structure.

  The coordinator relays results between you. Do not contact each other.

**Read these #58 records first.** Use `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.
- 7235747978: review 32's decisions and my assessment.
- 7236457831: SC's source study for P2–P4. Its full report is EVP/SC/final-report.md. **Its conditions table (rows I1–I7, C1–C4 and K1–K3) and its open problems 2, 5 and 8 are your design input.** Verify what a row rests on before you build on it.
- 7236434619: the P1 record, corrected in place after its verifiers.
- 7237443079: the P2 record (ET).
- 7231008759: the type-former synthesis, now closed.
- 7230621504: verifiers VTa (on TFa) and VTs (on TS).
- 7230968090: verifier VTb (on TFb).
- 7230024791, 7230026267 and 7229504670: TFa, TFb and TS, corrected in place.
- 7228702956: VH's repairs of H's regime, including η-ref and the bundle shadows.
- 7228541421 (SA) and 7228757402 (SB): the earlier source studies of Pavaux, Terui, Baelde–Doumane–Saurin, Locus Solum and Basaldella–Faggian. SB found that the generic point is not a daimon.
- 7227551312: the B4 synthesis. 7228202609: verifier VJ. These cover N in the regime R_c: the finitely patterned maps (J1.6), and pullbacks along σ : N → B.

**The evidence.** The worktree root is /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence.
- **EVT = <root>/judgment-TF.**
  - EVT/briefs/final-TFa.md: its shared part fixes the baseline regime R_c⁺. That covers typed duality, the typed universe 𝒰_c with nested sorts, H3_c with bundles, the pole P_sh, VH's repairs, interface tests with blank stars, M_c^gen and C_c. **That regime is fixed for you.** Change it only where your gate requires, and state every change as supplied.
  - EVT/TFa, EVT/TFb, EVT/TS: the agents' reports, executors and scripts. TFa's executor is `tfsorts.py` over `vh.py`; TFb's is `gvh.py`.
  - EVT/verifyTa, verifyTb, verifyTs: the verifiers' reports and their independent executors, `vta.py`, `vtb.py` and `vts.py`.
    - vtb.py has an exact cover counter, and falls back to brute force for non-uniform bundles.
    - vta.py applies (P1) directly, and reports "inf".
- **EVP = <root>/judgment-P1:** DT, GC, VGC, ET, SC, with their reports and code. EVP/SC/scripts/n_check.py is SC's computation for N, on VH's executor.
- **EVB = <root>/judgment-B4:** agentH, agentJ, verifyH, verifyJ, sourceSA and sourceSB.
- **Use any of these executors from copies in your folder.** Cross-check your decisive computations on a second executor, and say which you used.

**R00 in Lean** (read-only): main's reading copy at c00059e, /root/research-worktrees/transcendental-syntax/d2-reading.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Pavaux, *Inductive and Functional Types in Ludics*, arXiv:1707.08925v1: S/src31/dl-pavaux/pavaux.pdf. SC compared it with the CSL 2017 version: Theorem 30 and Propositions 33–34 are the same in both.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. Read it on renders.
- Baelde–Doumane–Saurin, CSL 2015: S/target-P1/ET/src/bds-csl2015.pdf.
- Locus Solum: S/target-B4/sourceSB/dl-locus/0.pdf.
- Basaldella–Faggian: S/src31/dl-bf/bf.pdf.
- Seiller, *Interaction graphs: additives*, as text: S/rd2-ig-add/p.txt.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt.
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

