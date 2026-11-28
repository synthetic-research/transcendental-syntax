# Verifier VIK: agent IK's arrows with N and infinite categorical structure (review 32, P3)

You are verifier VIK. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VIK. Work at maximum care.

IK's report is EVP/IK/final-report.md. The labels below (A1–A4, K1–K5, Lemmas A_N, N1, L, Result S, (S-N1), (S-N2)) are its own. Its results decide what R_c⁺ with N can do categorically, and where recursion has to begin.

## Claims to verify, in order of priority
1. **K2: M_c^N ≅ PM, and Lemma L.**
   - **Lemma L** says that in a finite exhaustive family of pairwise non-unifiable patterns, no pattern repeats a variable of infinite sort. Re-derive IK's five steps.
   - Hunt for a counterexample:
     - at N × N, N × (N × N), (N + N) × N, and N × 2 × N;
     - with nested constructors, and with mixed finite and infinite sorts.
   - Check both inclusions: the image lies in PM, and PM lies in the image.
   - Check PM's description on N^k → N: boxes, with constants or translations.
2. **Result S: ≃_c is equality of computed functions at N.** IK replaced TFb's ground normal form, which does not exist at N.
   - Re-derive (⇐): η-refinement to common guards, expansion of the non-N variables, and the term lemma.
   - Check that VH's η-ref applies at infinite sorts.
   - Bounded search is incomplete at N, so attack with hand arguments: can two arrows with the same function be separated by some interface test, cyclic ones included?
3. **A1 and A2.**
   - Membership ⟺ exhaustiveness, at every pair of types with N.
   - The shape of the arrows out of N (Lemma N1).
   - B4's J1.6, and the claim that (J-H1)–(J-H6) are now theorems of R_c⁺.
4. **A3, determinacy at N.**
   - DT's D4 and its K3 analogue.
   - The four places where finiteness entered DT's work, and D1-c's realisation clause with parity.
   - **T_fix** = [−i(x), +o(x)] ⊎ [] at {i : N, o : N}: it is passed exactly by the arrows with no periodic orbit. Re-derive this, and D1-b's cyclic clause at N.
5. **K3.**
   - Products, coproducts, the terminal object and distributivity.
   - [z, s] and its inverse u.
   - No initial object.
   - N + N ≇ N, N × N ≇ N, 1 + N ≅ N and N × 2 ≅ N + N.
   - VTb's pairing obstruction, unaffected at N.
6. **K4.**
   - TS's Theorem 3 with N components.
   - B4's "pullback along σ iff σ eventually b", superseded.
   - Comprehension for surjective display maps, and the supplied canonical form (S-N2).
   - Proposition K4.4: every display map into N has eventually constant fibres.
   - Fin(n + 1) and Fin(2ⁿ) have no display map.
7. **K5.**
   - SC's R8, by parity.
   - The claim that recursion needs exactly the folds.
   - The claims about rows R1–R7 of SC's table.
8. **Conservativity** on the finite types.
9. **IK's sources,** on your own renders:
   - Terui's preprint, pp. 14, 17–19 (Prop 2.19, Remark 2.20, Thm 2.23) and 40–41;
   - Seiller, *additives*, Props 85–86 and 93;
   - Pavaux, arXiv v1, p. 13;
   - Baelde–Doumane–Saurin, pp. 559 and 565;
   - Eng's thesis v2, §48.14 (p. 231), §§62.6–62.8, and p. 383.

## Also check
- IK's executions against an independent implementation of your own. IK used E1 (VH's vh.py with TFa's tfsorts.py) and E2 (VTb's vtb.py).
- Whether anything IK calls generated in fact depends on a supplied item it does not list.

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
- **The closed experiment.** In the regime R_c⁺, generated one-leaf types over finite sorts have internal completeness, products, coproducts, β and η, and stable comprehension. Its determinate category is M_c^gen ≃ FinSet_{≠∅}.
- **P1 and P2 are done and verified:**
  - determinacy by the copy law, up to ≃_c (DT, VDT);
  - composition of members into total relations (GC, VGC);
  - the empty type (ET, VET).
- **Review 32's P3** asks for infinite inductive behaviours, through four increasingly demanding results for N = μX. 1 + X: infinite formation, internal completeness, infinite categorical structure, and recursion (P4, separate).
  - Agent IF works on the first two, and is still running.
  - Agent IK answered the third, with the arrows it rests on. You verify IK.

**The #58 records.** Read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7238107856: IK's record, as the coordinator checked it;
- 7236457831: SC's source study for P2–P4. Its conditions table (rows I1–I7, C1–C4, K1–K3, R1–R9) was IK's design input;
- 7235747978: review 32's decisions;
- 7236434619: the P1 record, corrected after its verifiers (VDT 7238091634, VGC 7237143897);
- 7237443079: the P2 record, corrected after VET (7238094827);
- 7231008759: the closed type-former synthesis;
- 7230621504 and 7230968090: VTa/VTs and VTb. VTb settled the pairing obstruction;
- 7230024791, 7230026267 and 7229504670: TFa, TFb and TS;
- 7228702956: VH's repairs of H's regime, including η-ref;
- 7227551312 and 7228202609: the B4 synthesis and VJ, for N in the regime R_c (J1.6, and pullbacks along σ : N → B).

**The evidence.** The worktree root is /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence.
- **EVP = <root>/judgment-P1.**
  - EVP/IK: IK's final-report.md, `iklib.py`, its scripts and outputs, and unchanged executor copies in ex/.
  - EVP/briefs/final-IK.md: IK's brief. Its shared part fixes the regime and the method.
  - EVP/SC: SC's report and scripts, including n_check.py.
  - Also DT, GC, ET and the verifiers.
- **EVT = <root>/judgment-TF:**
  - the baseline regime, briefs/final-TFa.md;
  - TFa, TFb and TS;
  - the verifiers' executors: vta.py applies (P1) directly, and vtb.py has an exact cover counter.
- **EVB = <root>/judgment-B4:** agentH, agentJ, verifyH and verifyJ.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf.
- Pavaux, arXiv v1: S/src31/dl-pavaux/pavaux.pdf.
- Baelde–Doumane–Saurin: S/target-P1/ET/src/bds-csl2015.pdf.
- Seiller, *Interaction graphs: additives*, as text: S/rd2-ig-add/p.txt. You may download arXiv:1205.6557v5.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt. The PDF is S/target-P1/ET/src/eng-thesis-v2.pdf.
- Copy a PDF into your folder before use, and render the pages you check yourself.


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

