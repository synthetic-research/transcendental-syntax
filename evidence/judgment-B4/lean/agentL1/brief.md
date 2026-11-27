# Agent L1: Lean, priority 1 — D2 (pass/fail separation on admissible arrows) and D4 (the reusable objects)

You are agent L1. Work at maximum care.
- Your worktree is /root/research-worktrees/transcendental-syntax/c3-r00-separation, on branch `research/c3-r00-separation`.
- Your topic for the lakefile comment is "R00 separation and reusable objects (review 29)".

## Targets, in order
**1. Theorem D2** (agent D; EV/judgment-target-Ib/agentD/final-report.md, §1 for definitions and §3 for the proofs).
- **Setting.** Let Θ be a nonempty apart placement with leaves L, and let Φ₁, Φ₂ be admissible-shaped over Θ:
  - located at L;
  - exactly one site ray at each leaf, of the members' sign;
  - every star holds a site ray;
  - plain rays allowed.
- **(a)** Φ₁ ~E Φ₂ iff every T ∈ 𝒰ᵒ_L is orthogonal to both or to neither.
- **(b), the T₁ form.** If, moreover, Φ₁ and Φ₂ have equally many stars and Φ₁ ≁E Φ₂, then some test is passed by Φ₁ and failed by Φ₂, and another the other way round.
- **Corollary.** The result for admissible arrows (`IsAdmissibleArrow`), using D's note that every admissible member is admissible-shaped: `placed`, `AdmissibleAt`, `placed_atMostOneRayPerSite`, `placed_holdsSite`.
- **Start from main's M2.9.** `erasedEquivalent_iff_orthogonal`, in Experiments/LocalisedStellar/ErasedSeparation.lean, proves (a) on the sign-tested sector, with these ingredients:
  - `erasedEquivalent_iff_partitions`;
  - the colour-tree tests `exists_test_of_starPartition` and `exists_test_of_pairPart`;
  - (⇒), which is `orthogonal_erasedEquivalent_iff`.
- **What D2 adds.** Admissible-shaped members may have arbitrary payloads, not only variables:
  - Fact 0: ~E is equality of star partitions plus variant payload tuples, block by block;
  - case α: different star partitions, separated by a hub test (a tree against a double link, hence infinitely many classes; `not_finiteClasses_of_onCycle`);
  - cases β and γ: payload tuples that are not variants, separated by a generic ground instance with fresh unary symbols (Lemma G).
- Reuse M2.9's structure wherever it applies.

**2. Theorem D4** (agent D, §5).
- **Statement.** For a formula A without units, these are equivalent:
  - (i) there are δ ∈ 𝐀(A; A, A) and ε ∈ 𝐀(A; ) with ε ∘_b δ = id_A and σ·δ = δ, up to ~E;
  - (ii) A carries a commutative ⅋-comonoid in 𝐀, with every law up to ~ps;
  - (iii) A is a ⅋ of negative literals.
- **Uniqueness.** The structure is then unique up to ~ps: δ_A = ⊎ⱼ[+j@in(xⱼ), −j@a(xⱼ), −j@b(xⱼ)] and ε_A = ⊎ⱼ[+j@e(wⱼ)].
- **D's proof:**
  - (iii) ⇒ (ii) uses `placed_tensor`, `placed_par_cons` and `generators_mem`, with N9's computation leaf by leaf.
  - (i) ⇒ (iii) has eight steps: counts by `admissible_starCount`; symmetry; residuals of the counit law (`exWiredCut_equiv`, Lemma CL); triples; the count t = 0; payloads; signs (the generated test with `oneRay_test`); uniqueness.
- **Definitions.** Use the ∗-polycategory language already on main: P(A; B, C), composition along one object, the exchange action. Search Experiments/LocalisedStellar for it: ArrowStarPolycategory, StarPolycategoryLaws, AdmissibleCategory, UnitLaws, WiredCut. Define only what is missing, in `Probe/`.
- **If D4 does not fit, formalise in this order:**
  1. the forward half (iii) ⇒ (ii), with uniqueness;
  2. steps 1–5 of (i) ⇒ (iii), the shape;
  3. the payload and sign steps.

## Notes
- Agent L2 works in parallel on Lemma S, K3, Fox's theorem and Theorem T, on `research/c3-r00-products`. If you need a definition of comonoids or of ⅋ on arrows, write your own in `Probe/` and name it clearly; I will reconcile the two branches later. Don't read L2's worktree.
- D's scripts, d4_classify.py among them, are evidence that you may rerun from a copy.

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

