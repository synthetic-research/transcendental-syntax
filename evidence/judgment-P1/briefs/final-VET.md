# Verifier VET: agent ET's empty type (review 32, P2)

You are verifier VET. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VET. Work at maximum care.

ET's report is EVP/ET/final-report.md, and the labels below (E6–E10, R1–R13, S1–S5) are its own. Its results decide whether R_c⁺ can have an initial object, and at what cost.

## Claims to verify, in order of priority
1. **The obstruction (R7).** Re-derive it.
   - The setting: P_sh unchanged on cut unions; f = ∅ : 0 → B with B inhabited; g = id_B; T = ∅. Check that K ⊎ id_B passes, and that (B2) together with id_B ∘ ∅ ≃_c ∅ is contradictory.
   - Check that each resolution realises exactly two of the three requirements, and say what each costs:
     - B: concealing in the pole on cut unions;
     - A: Ex_sl with freezing, pads exempt, and ≃_in;
     - C: GC's dead constellation.
   - Then attack ET's open problem 1: does the obstruction hold for every located, typed canonical arrow out of 0, not only ∅? Prove it, or give a counterexample, within a bounded effort.
2. **Ex⁰ (R6).**
   - The dangling-ray lemma: in a saturated diagram, a ray at a case-typed site is free iff the cut union has no ray of the opposite sign there. Check it against ES2022 Def 2.19 and VH's reading of saturation.
   - Ex⁰ = Ex on every composite of non-empty R_c-shaped constellations.
   - Absorption on the nose.
   - M⁰ is a category, and 0 is strict initial.
   - GC's associativity failure (Q) is repaired under Ex⁰_sl. Under freezing it fails exactly when an intermediate composite is empty.
3. **E6 and E7 (R1–R5).**
   - **RA and R00.** I found that R00's `AdmissibleAt` asks coverage of the constellation, not of each star: `HasSiteRay` (Experiments/LocalisedStellar/FrozenWires.lean l. 100 in d2-reading) is existential over the constellation's stars. So R00 excludes ∅, and RA is a relaxation, not R00's reading. Check this, and say whether anything in ET's report depends on the other reading.
   - Membership at uninhabited domains: the sequent has no test. "RA member ⟺ exhaustive" in all cases.
   - id_0 under Ex⁰ and under freezing, with either wiring.
   - ≃_in:
     - its agreement with ≃_c on candidates at inhabited domains;
     - its strictness off the candidates;
     - the congruence claims, and the failure under plain execution.
   - Incarnation, against Locus Solum's Theorem 8 and Definition 21: the material members, and "the RA members are exactly the material members that are determinate".
   - R4, Seiller's equivalence.
4. **E9 (R8),** strictness, under Z2 and under Z1.
5. **E10 (R9–R12).**
   - The nullary pullback.
   - TS's Theorems 3 and 4, extended.
   - The family with an empty fibre, and its section counts.
   - Φ : M⁰ → FinSet.
6. **Conservativity (R13).** That includes the changes ET claims for DT's D1-a and D2(f), and GC's (e) extended to Rel_tot^fin.
7. **ET's sources,** on your own renders:
   - Eng's thesis v2, §§49.43–49.44 (p. 244), §56.6 (p. 270) and §62.5 (p. 295);
   - Locus Solum, Def 3 (p. 8), and Thm 8 and Def 21 (p. 31);
   - Baelde–Doumane–Saurin, CSL 2015, Def 4 (p. 554) and Fig. 3 (p. 558);
   - Seiller, arXiv:1205.6557v5: Defs 16–17 (p. 13), Def 32 (p. 16), Def 66 (p. 26) and Prop 86 (p. 34);
   - Terui, Defs 3.4 and 4.7 (p. 34).

   Say which of ET's comparisons are only analogies.

## Also check
- ET's executions (et.py over vta.search, and gcx0.py over GC's gcx.py) against an independent implementation of your own.
- **Only after your verdicts, and only if time allows:** ET's open problem 2. Recompute TFa's and VTa's location calibrations (the cyclic tests and the tree lemma) under Resolution B.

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
- **Review 32's P1 is done and verified:**
  - DT derived determinacy from the copy and discard laws, up to ≃_c;
  - GC built a shadow-keeping execution under which members compose into total relations.
- **Review 32's P2** asks whether R_c⁺, minimally extended, can have an initial object 0, and whether dependent families with empty fibres then keep stable comprehension. Agent ET answered it.

**The #58 records.** Read them with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7237443079: the P2 record, ET's results as the coordinator checked them, with one correction (RA and R00);
- 7236434619: the P1 record, corrected in place after the verifiers;
- 7237143897: the verification VGC of GC;
- 7236457831: SC's source study for P2–P4. Its conditions table, rows E6–E10, was ET's gates;
- 7235747978: review 32's decisions;
- 7231008759: the closed type-former synthesis;
- 7230621504 and 7230968090: the type-former verifications VTa/VTs and VTb;
- 7230024791 and 7229504670: TFa and TS, corrected in place.

**The evidence.** EVP = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1.
- EVP/ET: ET's final-report.md, its code (et.py, gcx0.py, members0.py), its scripts e0–e9 with their outputs, run_all.sh, and unmodified executor copies in ex/.
- EVP/briefs/final-ET.md: ET's brief. Its shared part fixes the regime and the method.
- EVP/SC/final-report.md: SC's full report.
- EVP/DT, EVP/GC, EVP/VGC: the P1 agents and GC's verifier, with their executors.
- The type-former evidence is in the sibling judgment-TF:
  - the baseline regime, briefs/final-TFa.md;
  - TFa's §1.6 on the empty type, and VTa's §1.7 (verifyTa/final-report.md);
  - TS's pullbacks and comprehension;
  - the verifiers' executors: vta.py applies (P1) directly; vtb.py has an exact cover counter.

**R00 in Lean** (read-only): main's reading copy, /root/research-worktrees/transcendental-syntax/d2-reading.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Copies of ET's papers are in S/target-P1/ET/src/:
  - the Baelde–Doumane–Saurin PDF;
  - Eng's thesis v2;
  - Locus Solum;
  - Seiller's *Interaction graphs: additives*;
  - Terui.
- Eng's thesis v2 as text: S/thesis-check/thesis.txt.
- Copy a PDF into your folder before use, and render the pages you check yourself.
- You may download arXiv papers into a new, empty subfolder.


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

