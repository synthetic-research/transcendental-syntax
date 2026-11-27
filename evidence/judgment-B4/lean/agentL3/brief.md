# Agent L3: Lean, priority 3 — Q's Theorem 1 (no binary products in S) and N2 (no uniform duplicator)

You are agent L3. Work at maximum care.
- Your worktree is /root/research-worktrees/transcendental-syntax/c3-r00-obstructions, on branch `research/c3-r00-obstructions`.
- Your topic for the lakefile comment is "R00 product and duplication obstructions (review 29)".

## Targets, in order
**1. Q's Theorem 1** (agent Q: EV/judgment-target-I/agentQ/final-report.md, §§1–3 and §5 for its scope; record 7223741982).
- **Setting.** S is the sign-tested sector.
  - Objects are MLL formulas without units.
  - S(A, B) is the set of G-nets on [A^⊥, B] up to ~E, which are the sign-tested members.
  - Composition is the wired cut.
- **Statement.** Let A and P be objects with S(A,P) ≠ ∅ and S(P,A) ≠ ∅. Fix an atom X, and let Γ_N = X^{⊗N} ⊗ (X^{⊗N} ⊸ A). Then |S(Γ_N, P)| < |S(Γ_N, A)|² for all large N. Hence:
  - (a) for no A is there an object P with π₁, π₂: P → A making f ↦ (π₁f, π₂f) a bijection S(Γ, P) → S(Γ, A)² for all Γ;
  - (b) no object represents S(−, X) × S(−, X).
- **Q's proof uses:**
  - F1: `member_count`, `defect_eq_starSum`, `defect_nonneg`;
  - F2: degree-0 arrows are correct linkings (`isSignTestedArrow_degree_zero_iff`, `linkingToErased_bijective`, `linkingToErased_comp`, `degreeZeroIso`);
  - F3: `treeCondition_iff_correct`, `GNet.ident`;
  - the lower bound |S(Γ_N, A)| ≥ N!, by N! distinct linkings, distinct up to ~E;
  - the upper bound |S(Γ_N, P)| ≤ K·(N+m)!.
- Check each of these names on main.
- **No naturality** is used. The theorem is static: it needs no composition and no hMGU. Keep it so.
- **If it does not fit,** formalise these first:
  1. the degree argument, c(P) = c(A);
  2. the two bounds, as separate theorems;
  3. then the inequality and (a) and (b).

**2. Theorem N2 and Lemma CL** (agent N: EV/judgment-target-I/agentN/final-report.md, §§1.1–1.4; record 7223562759).
- **Lemma CL.** Let U have bounded support, AtMostOnePartner, and finitely many correct saturated classes. Then every class sits on a tree component of D[U; B], once, and that component carries no other class.
  - N's proof is a covering argument with `not_finiteClasses_of_onCycle`.
  - Check first whether main or the evidence already has a Lean form: the phase report's Lemma A, or agent M's Lemma D.
- **N2.** Take any constellation d with at most one site ray at each site, more generally with U_a := a ⊎ K ⊎ d AtMostOnePartner. Then any two admissible members a, b with exWiredCut(a, d) ~E ρ₁a ⊎ ρ₂a are ~E.
  - The names involved are `exWiredCut`, `exWiredCut_equiv`, `placed_wiring` and `erasedEquivalent_relocate`.
  - N's proof has six steps: at most one partner; finitely many classes; components; common stars; rigid components; counting 2j ≤ j.

## Notes
- **Agents L1 and L2** work in parallel on D2/D4 and on K3/Fox, on other branches. You need neither.
- **M2.9** is `erasedEquivalent_iff_orthogonal`, in Experiments/LocalisedStellar/ErasedSeparation.lean on main. Its partition lemma `erasedEquivalent_iff_partitions` may help with distinctness up to ~E.
- **The evidence scripts** of Q and N may be rerun from copies.

## Background (shared by the Lean agents L1–L4)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution, without Mathlib.
- Review 29 (issuecomment-7226312781) asks for the stabilised R00 results to be formalised now, in parallel with the experimental B4 work. The B4 semantics stays out of Lean.
- Read the records of these results on #58 with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
  - 7223562759: agent N, N2 and N9;
  - 7223741982: agent Q, Theorem 1;
  - 7224838632: agents D and K, D2, D4, Fox's theorem, K3 and Theorem T;
  - 7225524588: agent E;
  - 7225925637: agent F, the synthesis and Lemma U.

**R00** is the localised stellar model in `Experiments/LocalisedStellar` on main c00059e. It has:
- H1–H4, with H3 = AtMostOnePartner;
- the one-class pole and static saturation;
- finitely many classes, hMGU, MLL without units, and the root addresses.

**The agents' reports** hold the hand proofs you formalise. Paths are relative to EV = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence:
- EV/judgment-target-I/agent{N,Q,P,B}/final-report.md;
- EV/judgment-target-Ib/agent{D,K,E,F}/final-report.md, with their scripts.

The #58 records supersede the reports wherever they differ. Agent F elaborated 16 main names with `#check`, in EV/judgment-target-Ib/agentF/CheckF.lean.

**How M2.9 was done** is the model for your work. `research/c3-linear-sector` (worktree /root/research-worktrees/transcendental-syntax/c3-linear-sector) added these lines to lakefile.toml:
```
# Research probes for #58 (C3): <topic>. Never merged into main. Build with `lake build Probe`.
[[lean_lib]]
name = "Probe"
globs = ["Probe.+"]
```
It put its files under `Probe/`, each opening with a header naming the branch and "Never merged into main". Its M2.9 has since been promoted to main, as Experiments/LocalisedStellar/ErasedSeparation.lean.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your worktree> || exit 1`, with nothing before it.
   - `cd X && a; b` is not enough. For git, use `git -C <your worktree>`.
2. **Write only inside your own worktree, on your own branch.** You may read, but never edit:
   - the evidence worktree /root/research-worktrees/transcendental-syntax/c3-judgment-evidence;
   - the main reading copy /root/research-worktrees/transcendental-syntax/d2-reading;
   - the other agents' worktrees.
3. **Your worktree** was created from main c00059e, with a valid build cache: `lake build` replays in about 1.5 minutes.
   - Never edit main's existing files. Import them, and put new material under `Probe/`.
   - If something on main must change, write the changed copy under `Probe/` and say why.
4. **No shortcuts in proofs.** No `sorry`, no `admit`, no new `axiom`, and no `native_decide`.
   - For every headline theorem, run `#print axioms` and report the output. The expected set is within {propext, Classical.choice, Quot.sound}.
5. **Builds.**
   - Iterate with `lake env lean Probe/<File>.lean`.
   - Run at most one `lake build` at a time.
   - Finish with a `lake build` of your whole branch that succeeds, and report its job count.
6. **Commits.**
   - Commit on your branch, with messages that start "Part of #58 (C3), review 29: ".
   - Do not push. Never rebase, amend or force-push.
   - Never touch any other branch, worktree or remote.
7. **Statements first.** Before you prove anything, write each headline statement in Lean and check it against the hand proof.
   - If a hand statement is false or has a gap as stated, say so precisely, with the corrected statement. That is a result, not a failure.
   - Never weaken a statement silently.
8. **Scope.** If the whole task does not fit, formalise a well-defined core completely. Then list exactly what remains, with the statements you would prove next.
9. **No GitHub writes.** Read-only `gh api` calls that read #58 comments are allowed.
10. **Python**, if you need it, uses the standard library only. Save each script as a file and run it with `python3 -I <script>`. No heredocs, and no `-c`.
11. **Do not contact** other agents.
12. **Slips.** End your report with a "Slips" section. List anything that broke these rules or touched anything outside your worktree, however small.

## Labels
- [Lean research: name]: proved on your branch.
- [Lean main: name, file]: on main c00059e.
- [hand: you]: your argument.
- [hand: D] (or another agent): someone else's argument. Say whether you re-derived it.
- [computed]: a script, with its bounds.
- [hypothesis]: a conjecture.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections:
0. **Answers in brief.**
1. **Results.** Each headline theorem, with its Lean name, file, exact Lean statement (quoted), hypotheses and `#print axioms` output.
2. **Divergences.** Every place where the Lean statement differs from the hand statement, and why.
3. **Remainder.** What is not formalised, with precise statements.
4. **Supporting definitions** you added, with a short description.
5. **Branch state.** The commits, with hashes, the final `lake build` result, and the file sizes.
6. **Slips.**

