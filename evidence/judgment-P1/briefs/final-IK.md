# Agent IK: infinite inductive behaviours, arrows and categorical structure (review 32, P3)

You are agent IK. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/IK. Work at maximum care, and do the critical checking yourself.

## The question
Review 32 distinguishes four increasingly demanding results for the natural numbers, N = μX. 1 + X:

| Gate | Required mathematical result (review 32) |
|---|---|
| Infinite formation | Construct the natural-number behaviour from finite approximations |
| Internal completeness | Characterise all its members, including generic points |
| Infinite categorical structure | Establish sums, products and the relevant universal properties |
| Recursion | Establish the appropriate initial-algebra property and legitimate recursive execution |

**Yours is the third, with the arrows it rests on.** Agent IF works on the first two, in parallel. Recursion is P4, a separate gate: say exactly what your results imply for it, but do not attempt it.

Review 32: "Having constructor-generated natural-number terms does not establish that N is an initial algebra. Likewise, recovering an infinite set with finitely patterned maps does not establish recursion."

**Use the point-level facts that are already established** (SC's C1–C3, from TFa's lemmas and VH): T_N is the closed numerals together with v and every sⁿ(v), and its co-points up to ≃_c are ∅ and ε. Say where you rely on them. IF is re-deriving them.

**The exit:** for each gate, a theorem within a stated fragment, or a precise obstruction.

## The gates
**A, arrows with N.**
1. **Membership** (C4). Prove that an admissible arrow out of or into N is a member iff it is exhaustive.
2. **J1.6.** Characterise the arrows N → B and N → N up to ≃_c: the finitely patterned maps, eventually constant or eventually a shift. Check B4's statement against the R_c⁺ regime, since it was made in R_c.
3. **Determinacy at N.** Do DT's copy-law theorem (D4) and its K3 analogue hold with N, up to ≃_c? DT's arguments used finite sorts. DT noted that they do not use finiteness essentially [hypothesis]. Check where finiteness enters, including the exhaustive table's role.
4. **Composition.** Are the finitely patterned maps closed under composition? Is ≃_c a congruence there?

**K, infinite categorical structure.**
1. **The category M_c^N.**
   - Its types are generated from 1 and N by + and ×.
   - Its arrows are the determinate admissible members, up to ≃_c.
2. **The adequacy target.** FinSet is no longer the oracle. Identify exactly which subcategory of Set M_c^N corresponds to, and prove the equivalence, or give the obstruction. One candidate is the maps definable by finite pattern matching with linear terms.
3. **Universal properties with N components.** Run TFb's G3 and G5 with N components:
   - Is N × N a product? Is N + N a coproduct? What about N × 2?
   - Is the structure map [z, s] : 1 + N → N an isomorphism in M_c^N, that is, does it have an inverse arrow?
   - Recall the closed experiment's pairing obstruction (VTb). Is it affected by N?
4. **Pullbacks and families over N** (SC's K2 and K3, and its open problems 5 and 8).
   - Run TS's Theorem 3 (pullbacks) with N components.
   - Pullbacks along σ : N → B: B4 found that they exist iff σ is eventually b. Check this, now that N × A is a type.
   - Which families over N have stable comprehension? Families whose fibre sizes are not eventually constant would need projections that are not finitely patterned. If so, that is P4's territory: say so precisely.
5. **Recursion's entry conditions.** SC's R8: the initial-algebra property fails among R_c⁺ arrows, because for the algebra (2, a, not) the mediating map would be parity. Prove or refute that. Say exactly which arrows recursion would need, and which rows R1–R7 of SC's table they touch.

**Conservativity, throughout.**
- Verdicts and ≃_c on the finite types are unchanged.
- M_c^gen ≃ FinSet_{≠∅} is unchanged, as a full subcategory of M_c^N.
- P1's and P2's results are unchanged on the finite types.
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

