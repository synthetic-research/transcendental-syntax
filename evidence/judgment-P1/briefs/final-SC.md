# Agent SC: source study for the empty type, inductive behaviours and recursion (P2–P4)

You are agent SC. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/SC. Work at maximum care, and do the critical checking yourself.

## Why
Review 32 (#58 issuecomment-7235747978) set the order:
- P2: the empty type;
- P3: infinite inductive behaviours;
- P4: recursion, as a separate gate.

These come after the current P1 work on determinacy. The user's checkpoint asks for systematic primary-literature study in parallel: "We should not extend the semantics without understanding the relevant existing mathematics."

**Your task is the source map for P2–P4, done before any construction:**
- what the sources prove;
- under which exact hypotheses;
- which of those hypotheses the current regime R_c⁺ meets or fails.

You propose no construction. You state the conditions any construction would have to meet.

**The gates review 32 named for infinite types:**
- **infinite formation:** the behaviour of N from finite approximations;
- **internal completeness:** all its members, including generic points;
- **infinite categorical structure:** sums, products and their universal properties;
- **recursion:** the initial-algebra property, and legitimate recursive execution.

Constructor-generated terms do not make N an initial algebra. Recovering an infinite set with finitely patterned maps is not recursion.

## Read first
These #58 records, with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
- 7235747978: review 32 and my assessment;
- 7231008759: the type-former synthesis, closed, with R_c⁺'s results and limits;
- 7230024791 and 7230621504: TFa and its verification. TFa's §1.6 covers the empty type: ∅^⊥⊥ = ∅, its Z1 and Z2 conventions, and why 0 is not an object (R00's leaf coverage).
- 7228541421 and 7228757402: the earlier source studies SA and SB. Do not redo them. Build on them, and check their claims where your gates depend on them.

The R_c⁺ evidence is under /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-TF. Its regime is in briefs/final-TFa.md.

## Sources
S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- **Pavaux, *Inductive and Functional Types in Ludics*.**
  - We have S/src31/dl-pavaux/pavaux.pdf, believed to be arXiv:1707.08925v1.
  - The CSL 2017 version is in LIPIcs (drops.dagstuhl.de). Download both, if you can, into a new empty subfolder.
  - Review 32 cites Theorem 30 and Proposition 34. Find them in each version and compare the numbering and the statements.
  - An earlier record says the CSL correction concerns Lemma 32 only. Check that.
- **Terui's preprint, *Computational Ludics*** (2008): S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. Its text is not extractable, so read it on renders. Cover data designs, Lemmas 4.17 and 4.18, the empty connective and its incarnation, and fixed points or recursion if present.
- **Girard, *Locus Solum*:** S/target-B4/sourceSB/dl-locus/0.pdf. Cover 0, ⊤ and the daimon, and infinite designs.
- **Baelde, Doumane and Saurin**, on infinitary proof theory and validity criteria for μMALL. SA used it; find our copy under S/target-B4/sourceSA/, or download it.
- **Eng's thesis v2,** as text: S/thesis-check/thesis.txt. Cover infinite constellations, unbounded execution, and whatever it says about recursion or fixed points.
- **Seiller's interaction graphs:** S/rd2-ig-add/p.txt for additives, and whatever you can download on exponentials or fixed points.
- **Downloads** go into a new, empty subfolder of your folder. Copy a PDF into your folder before use, and render the pages you cite.

## Questions
1. **The empty type.**
   - How do the sources treat 0? In ludics, 0 = {Dai}; Terui has an empty connective with an empty incarnation.
   - What makes 0 initial there, and what replaces R00's leaf coverage?
   - State exactly what R_c⁺ would need for an initial object, and what dependent families with empty fibres would need.
2. **Inductive behaviours.**
   - How do the sources build N, or general μ-types: least fixed points, unions, Kleene iteration?
   - What internal completeness holds for infinite unions, and under which hypotheses (Theorem 30 and Proposition 34, both versions)?
   - Map each hypothesis to R_c⁺: the typed universe, H3_c, P_sh, the interface convention, determinacy.
3. **Recursion.**
   - How do the sources justify recursive execution and the initial-algebra property: infinite designs, validity criteria for cyclic or infinitary proofs?
   - What must the pole allow? R_c⁺'s P_sh rejects solvable cycles, which give infinitely many classes (P1), and B4 found that maps out of N are finitely patterned.
4. **The conditions.** A table with one line per gate and per source result. Give:
   - the exact condition;
   - whether R_c⁺ meets it, with the record that shows it, or why it does not;
   - what a construction would have to supply.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** Read anything else by absolute path. Never write in the evidence worktree, the research worktrees, the source files or other agents' folders.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **Python**, if needed, uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>`. Never `python3 -`, `-c` or `-m`.
5. **Downloads** go into a new, empty subfolder. Never execute anything from them.
6. **Do not contact** other agents, and launch no agents of your own.
7. **Slips.** End with a "Slips" section. List anything that broke these rules, however small.

## Labels
- [published: …]: read on a rendered page, with page and version.
- [verified: you]: a claim you checked.
- [hypothesis].

## Your report
Your final message is your report, and I extract it verbatim. Use these sections:
0. **Answers in brief:** one per question.
1. **Source by source:** the statements, with pages and versions.
2. **The conditions table.**
3. **Corrections** to earlier records, if any.
4. **Open problems.**
5. **Files.**
6. **Slips.**
