# Verifier VR: agents RJ and RE on recursion (review 32, P4)

You are verifier VR. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VR. Work at maximum care.

The reports are EVP/RJ/final-report.md (which tests judge a recursive arrow) and EVP/RE/final-report.md (what recursive arrows are, how they execute and compose, and whether N is initial). The labels below are theirs. You verify both, because usage is tight this week: **prefer hand re-derivation, and compute only where a claim is decisive and a small independent check settles it.**

## Claims to verify, in order of priority
1. **RJ's J1 and J3.**
   - Lemma G (generic domination), and Claim P (a total function whose graph is a finite union of instance sets is in PM).
   - J1: under the interface convention, every member computes only PM functions, whatever its shape.
   - J3's four conditions, and its boundary: dropping the generic test, or infinite support.
   - **Check J1's exact scope against RE's two readings of the shadows.** RE says J1 holds under the literal trace shadows (i) and fails under the interface shadows (ii), because (ii) admits infinitely many correct saturated diagrams in one shadow class. Is that right, and is it J3's condition on the number of diagrams?
2. **RE's Theorem C and the two readings.**
   - Under (ii), a deterministic SCT member has the shadows of its graph against every interface test.
   - Under (i), executing one acyclic internal link changes ≃_c (the pair Φ′ and Ψ). Re-derive it by hand.
   - Is (ii) well defined? Check the block structure it needs, and P1 for closed member segments.
3. **RE's E1 and E2.**
   - The class B_rec, and the three relaxations of H3_c.
   - SCT on this class: that it is decidable, and sound (lemmas L1–L4).
   - Exactly one correct saturated diagram per closed input.
   - The two kinds of infinite chain.
   - The folds, and the claim that the folds with finite carriers give exactly the eventually periodic maps.
4. **RJ's CIR, and ≃_in.**
   - The closed-input reduction, with its hypotheses (R0)–(R3).
   - RE: ≃_in is function equality on deterministic SCT members, and a congruence for cut-union, partial execution, copairing and folds.
   - RJ's separations: rec-const-a against const-a by the generic test and by point-free tests.
5. **RE's E3 and E4.**
   - Cut-union and partial execution stay in B_rec and preserve SCT.
   - Full execution gives infinite normal forms.
   - The closure principle in block form.
   - Initiality of (N, [z, s]) in M^rec: existence, uniqueness, Lambek.
6. **RJ's conventions table.**
   - (a) changes verdicts on finite types and on PM arrows: the T_fix example, and the collapse of Theorem U.
   - (b) changes no verdict and no ≃_c.
   - The costs listed for (c) and (d).
7. **RE's E5.**
   - Conservativity without internal sites.
   - N + N ≅ N ≅ N × N in M^rec.
   - The undecidability of ≃_in, via f_M.
8. **The sources,** on your own renders:
   - Eng's thesis v2: §§61.2–61.3, 62.2–62.13, p. 231 and p. 383;
   - Terui: pp. 14 and 17–19;
   - Baelde–Doumane–Saurin: pp. 555, 559, 562 and 564.

   Say which comparisons are only analogies.

## Also check
- **The decision the coordinator recommends:** convention (b) with ≃_in, against (ii) with ≃_c (RE's record, issuecomment-7239589034, §2). Is the comparison table there accurate? Give your own assessment, labelled as yours.
- Whether anything called generated depends on an unlisted supplied item.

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
- **P1–P3 are done and verified.** Their records are summarised in the P3 synthesis (issuecomment-7238924693).
- **For N, P3 established:**
  - M_c^N ≅ PM, the maps given by finite pattern matching;
  - N is not an initial algebra, with parity as the witness;
  - recursion needs the folds.
- **Review 32's P4,** recursion, was split between two agents:
  - RJ: which tests judge a recursive arrow;
  - RE: what recursive arrows are, how they execute and compose, and whether N becomes initial.

  You verify both.

**The #58 records.** Read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7239353499: RJ's record, as the coordinator checked it;
- 7239589034: RE's record, with the coordinator's analysis of the two readings and a recommendation;
- 7238924693: the P3 synthesis, which set P4's plan;
- 7238107856 (IK) and 7238822093 (VIK), including Theorem U;
- 7238256438 (IF) and 7238905935 (VIF);
- 7236457831: SC's source study, whose rows R1–R9 were P4's design input;
- 7237443079 (P2, ET) and 7238094827 (VET): ≃_in is ET's S5;
- 7235747978: review 32;
- 7228702956: VH's repairs (η-ref, the bundle shadows);
- 7227551312: the B4 synthesis (H's is-even and `inst`).

**The evidence.** The worktree root is /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence.
- **EVP = <root>/judgment-P1:**
  - RJ: its report, `rjlib.py`, its scripts and outputs;
  - RE: its report, `rec_engine.py`, `rec_pole.py`, `zoo.py`, its scripts and outputs;
  - IK and VIK: `vikx.py`, with its exact oracle;
  - the earlier agents.
- **EVB = <root>/judgment-B4:** agentH, with H's `rc.py`, is-even and `inst`; verifyH.
- **EVT = <root>/judgment-TF:** the baseline regime, in briefs/final-TFa.md; the executors `vta.py` and `vtb.py`.

**R00 in Lean** (read-only): /root/research-worktrees/transcendental-syntax/d2-reading. Its finite support is `SupportBelow`.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Eng's thesis v2: S/target-P1/ET/src/eng-thesis-v2.pdf, with text at S/thesis-check/thesis.txt.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf.
- Baelde–Doumane–Saurin, CSL 2015: S/target-P1/ET/src/bds-csl2015.pdf.
- Copy a PDF into your folder before use, and render the pages you check yourself.
- You may download arXiv papers into a new, empty subfolder, for example LJBA's size-change principle if you need it.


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

