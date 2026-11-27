# Agent H: B4, designated case analysis — execution, observation and the η-law

You are agent H. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/agentH, and you work at maximum care. Do the critical checking yourself: look for counterexamples, missing hypotheses and hidden choices before you claim anything. Agent J works in parallel on dependency and comprehension. It uses the baseline regime below, and I relay your results to it.

## Your task: the semantics of designated case analysis, and its gates
**H1. The regime.**
- Fix a precise regime R_c, starting from the baseline R_c⁰ below. Repair it where needed, and justify every choice.
- First, read how ES2022 and Eng's thesis execute a constellation in which a ray has several partners: diagrams, saturation, correctness, actualisation. Say exactly how R00 restricts that, and which of its definitions R_c changes.
- Distinguish two things:
  - potential multiple partners;
  - conflicting interactions that succeed together, meaning two alternatives that succeed on one instance.
- Prove that disjointness excludes conflicts, or find the precise condition that does.

**H2. The pole.**
- Design the orthogonality of R_c, extending R00's one-class pole. Compare at least two candidates:
  - a branchwise pole;
  - an instance-wise pole, counted on unfoldings as in PI⚓.
- Keep whichever passes the gates, and say what each candidate costs.
- Say which parts of the pole are supplied from outside.

**H3. The execution gate.**
- Disjoint, exhaustive case-defined arrows must compose correctly:
  - the composite is again case-defined and disjoint;
  - it computes branchwise substitution;
  - composition is associative.
- Calibrate on pred∘pred, on pred∘s, and on composites of p with maps into E.

**H4. The finiteness gate.** Admissible compositions keep finitely many classes, or whichever finite-class condition you choose. Give a proof or a counterexample.

**H5. Types with exhaustive constructors.**
- Give the finite types B = {a, b} and E = {x, y, z}, and N with 0 and s, by bases or tests.
- Prove exhaustiveness relative to each type: which points and generalised points the type has, including its generic point.

**H6. The η-law.** Review 29 asks you to derive it or justify it through observation. Never impose it as an axiom.
- **η-id.** On such a type, the identity equals its exhaustive case split under the new observational equality.
- **η-ε.** An exhaustive split followed by ε equals ε. It follows from η-id when that equality is a congruence for the wired cut. Prove the congruence, or find where it fails.
- If η needs extra structure, say exactly what and whether interaction generates it. Examples are typed tests that see only constructor terms, or an instance-wise pole.
- If η cannot hold, give the obstruction.

**H7. Structural laws.**
- Are case-defined arrows comonoid morphisms? Check δ-naturality and ε-naturality, for pred and for p.
- My hand check: in (pred⅋pred)∘δ, the two mixed diagrams are unsolvable. Recheck it.

**H8. The observation gate.**
- Show which arrows the new tests separate, and that genuinely different witnesses are separated. Two cases: x̂ against ŷ, and the two sections of p over id_B.
- Prove a D2 analogue on R_c's admissible arrows, or give a counterexample. D2: pass/fail separates exactly up to ~E, possibly modulo η.

**H9. The common fragment.**
- On R00 constellations, those without alternatives, do R_c's execution and orthogonality coincide with R00's?
- Can a new test, one with alternatives, separate two R00 arrows that are ~E-equivalent?
- Do R00's distinctions survive?
- Which R00 results hold on the common fragment, and which change in the larger category? Consider D2, D4, K3, Fox's theorem and Theorem T.

**H10. Generated and supplied.** Give a table of what interaction generates and what is supplied from outside: designation, the bases, the pole's choices, the quantification over tests, and anything else.

## Method
- Each gate has a theorem-or-counterexample exit. A precise obstruction is a result.
- Hand proofs come first. Use small Python executors as evidence, extended from K's kexec.py or F's flib.py to alternatives, and state their bounds.
- Lean is out of scope for B4 for now.
- Review 29 keeps three alternatives open: one unifier per diagram, addressed copies, and equational term theories. If your work shows that one of them is needed, say so.

## Background (shared by agents H and J)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution, without Mathlib.
- The phase is "from interaction to mathematical judgment". Its question: can context-indexed objects, their identities and their substitution laws be justified through interaction and observation, rather than presupposed by a type theory?

**R00** is the localised stellar model in `Experiments/LocalisedStellar` (main c00059e). It has:
- H1–H4, with H3 = AtMostOnePartner: each ray has at most one partner;
- the one-class pole and static saturation;
- finitely many classes: a solvable cycle gives infinitely many classes through covers (`not_finiteClasses_of_onCycle`);
- hMGU, MLL without units, and the root addresses.
It is not ES2022 as printed.

**What B1–B3 established.** The records are on #58; read them in full with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.
- 7224054690, review 28: the plan B1–B4.
- 7224838632, B1 and B2:
  - D2: pass/fail separates admissible arrows exactly up to ~E.
  - D4: the reusable objects are the ⅋s of negative literals, each with a unique commutative ⅋-comonoid, δ = ⊎ⱼ[+in(xⱼ), −a(xⱼ), −b(xⱼ)] and ε = ⊎ⱼ[+e(wⱼ)].
  - Fox's theorem in the category C of comonoid morphisms.
  - K3: C_neg ≃ Fam_×(M), where M is the typed unary terms, M(i,i′) = {x : i = i′} ∪ {(indexTerm i′)·b}.
  - Theorem T: C has no terminal object.
- 7225524588, B3 by agent E: display maps, pullbacks, stable display maps.
- 7225925637, B3 by agent F, and the synthesis (read §§3–5 closely):
  - only constant families have comprehension in C;
  - a formal empty object gives propositional families, and no more;
  - Lemma U, the pred illustration, the obstruction (O1)–(O3), and the B4 candidates.
- 7226312781, review 29: the decisions you implement (§1) and my assessment (§3).

**Lemma U** [hand: mine; checked by the user].
- Suppose the arrows of a category are tuples of terms over a free signature, with these four properties:
  - (U1) componentwise typing;
  - (U2) composition by substitution;
  - (U3) syntactic equality;
  - (U4) one rule per input.
- Then every family with comprehension is a proposition times a constant type. Its constant factor may have many witnesses, but they cannot vary with the parameter.
- Case analysis leaves (U4).

**PI⚓** is the anchored-pole regime (R01/R11). Its instantiation unions break H3, and it counts classes on unfoldings. The records are 7201644126, 7202004798 and 7209521599.

**Code to reuse.** Copy what you need into your folder; never edit the originals. Paths are relative to EV = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence.
- EV/judgment-target-Ib/agentK/kexec.py and k3_morphisms.py: an R00 executor and the comonoid-morphism checks. F noted that kexec reports a cyclic component with unsolvable equations as not orthogonal.
- EV/judgment-target-Ib/agentF/flib.py, stellar.py, mll.py and gnets.py: F's library.
- EV/judgment-target-I/agentN/: N's `wired` cut.
- The reports of agents D, K, E and F are in EV/judgment-target-Ib/agent*/final-report.md; those of N, Q, P and B are in EV/judgment-target-I/.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt. Chapter 7 (§§48–49) covers stellar resolution: saturated and correct diagrams, and §49.41 SatDiags.
- ES2020: S/rd2-es2020/p.txt.
- ES2022: download https://arxiv.org/pdf/2207.08465v1 into a new subfolder (Definitions 2.1–2.29, pp. 8–17).
- Girard's TS I–III: S/rd3-girard-ts{1,2,3}/p.txt. TS IV: S/nd-dl-girard-ts4/trsy4.pdf.
- Seiller, *Interaction graphs: additives*: S/rd2-ig-add/p.txt.
- Text extraction drops superscripts such as ⊥. Check a render of the PDF before you call a statement degenerate.

## The baseline regime R_c⁰ (my draft)
Agent H may repair it and must justify every change. Agent J uses it as stated, and lists every semantic fact it relies on.
- **Everything is as in R00, except at designated leaves.**
- **Designation** is supplied from outside. At a designated leaf, a member may carry several site rays of the members' sign. Each is in its own star, and their payloads are pairwise non-unifiable after renaming apart: these are the *alternatives*.
- **H3 is relaxed only there.** A ray may have several potential partners when they are alternatives at one designated leaf. Everywhere else AtMostOnePartner holds.
- **Execution** follows ES2022 and the thesis.
  - A diagram chooses one partner for each ray. The normal form collects the actualisations of the solvable, correct, saturated diagrams.
  - Check this reading against the sources before you rely on it.
- **Disjointness** means two alternatives never both succeed on one instance. On a generic input, a variable, each alternative succeeds in its own diagram.
- **Types with exhaustive constructors** are supplied as bases:
  - finite types, such as B = {a, b} and E = {x, y, z}, whose points are constants;
  - N, with 0 and s.
  - Exhaustiveness is relative to the type: the constructor patterns cover the type's points, not arbitrary payloads.
- **The pole is still to be designed** (agent H). It must extend R00's one-class pole to unions with alternatives.
  - An inactive alternative should not count as an extra class. An alternative is inactive when its designated site ray finds no solvable partner.
  - A designated site with no applicable alternative should fail, for totality.
  - These are design aims, not decisions.
- **Calibration arrows:**
  - pred = [+p(0), −o(0)] ⊎ [+p(s(x)), −o(x)]: N → N;
  - p = [+i(x̂), −o(â)] ⊎ [+i(ŷ), −o(â)] ⊎ [+i(ẑ), −o(b̂)]: E → B, with three alternatives at the designated input leaf i.
  - Hats mark the constants of a finite type. Encode them as distinct ground terms of R00's signature, or extend the signature and say how.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read these, but never edit them:
   - the evidence worktree /root/research-worktrees/transcendental-syntax/c3-judgment-evidence;
   - the main reading copy /root/research-worktrees/transcendental-syntax/d2-reading, at main c00059e;
   - the source files named above.
3. **No GitHub writes.** Read-only `gh api` calls that read #58 comments are allowed.
4. **Python** uses the standard library only. Save each script as a file and run it from your folder with `python3 -I <script>`. Never use `python3 -` with a heredoc, and never use `-c`.
5. **Downloads** go into a new, empty subfolder of your folder. Read them with tools; never execute anything from them.
6. **Do not contact** other agents.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules or touched anything outside your folder, however small.

## Labels
- [hand: you]: your argument.
- [hand: D] (or another agent): someone else's argument. Say whether you re-derived it.
- [Lean main: name, file]: a statement on main c00059e that you read.
- [computed]: a script, with its bounds. It is evidence only: a finite check can refute a claim, not establish one.
- [hypothesis]: a conjecture.
- [secondhand]: a standard fact you did not re-read in a source.
- [source: …]: a definition or statement read in a source, with its section and page.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections, in order:
0. answers in brief;
1. results, task by task, each labelled;
2. scope;
3. what is generated by interaction and what is supplied from outside;
4. open problems;
5. files, and how to rerun them;
6. slips.

For every claim, state its hypotheses and the equality it uses: ~ps, ~E, or the new observational equality.

