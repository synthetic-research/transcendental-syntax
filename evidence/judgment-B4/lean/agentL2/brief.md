# Agent L2: Lean, priority 2 — Lemma S, K3 (C_neg ≃ Fam_×(M)), Fox's theorem in C, and Theorem T

You are agent L2. Work at maximum care.
- Your worktree is /root/research-worktrees/transcendental-syntax/c3-r00-products, on branch `research/c3-r00-products`.
- Your topic for the lakefile comment is "R00 comonoid morphisms and products (review 29)".

## Targets, in order
Agent K's report (EV/judgment-target-Ib/agentK/final-report.md) holds the proofs. Agent F re-derived parts of them (EV/judgment-target-Ib/agentF/final-report.md, §1).

**1. Lemma S** (K §4.1; F §1 gives the general form).
- Every admissible arrow between negative ⅋-products has one star per input leaf, and each output lies in exactly one of these stars.
- More generally, in any admissible member of ⊢ X, A, the star that holds the input leaf also holds a leaf of A.
- The ingredients on main are `placed_starPartition_orth` (SequentStarPartitions.lean) and `admissible_starCount` (MemberCount.lean).

**2. K3** (K §§4.2–4.4).
- **The objects.** Write Y_i = X_i^⊥, and let M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b : b a term in x}. `indexTerm` is in Core.lean.
- **The classification.** Between negative ⅋-products Y_{δ₁}⅋…⅋Y_{δₘ} → Y_{γ₁}⅋…⅋Y_{γₙ}, the comonoid morphisms are exactly the typed unary term maps h_{φ,t} = ⊎_j [+p_j(x), −q_k(t_k) : φ(k) = j], with φ: [n] → [m] and t_k ∈ M(δ_{φ(k)}, γ_k). A comonoid morphism is an admissible arrow satisfying (M1) δ-preservation and (M2) ε-preservation.
- **What is excluded:** fresh output variables, input patterns and plain rays. Constants are allowed.
- **The correspondence is faithful.** Distinct (φ, t) are distinct up to ~ps and up to ~E, and ~ps = ~E on C.
- **The equivalence C_neg ≃ Fam_×(M),** on nonempty families. At least: a bijection on hom-sets that preserves composition (composition is substitution) and identities.

**3. Fox's theorem in C** (K §§3.2–3.4).
- In the category C of commutative ⅋-comonoids and comonoid morphisms, A⅋B is a product:
  - the pairing is (f⅋g)∘δ_Γ;
  - the projections go through ε;
  - uniqueness holds.
- **Which law each half uses.** Uniqueness uses only (M1); the projection laws use only (M2). State the two halves separately: K's C_δ and C_ε.
- **⅋ on arrows** (K §3.2). It is defined by ∂_{C,D}∘(f⅋g) = g∘_B(f∘_A∂_{A,B}), and is functorial. In 𝐀 it is f ⊎ g relocated. Check what main already has (ArrowTensor's `tensorArrow_isCotensor`, `wiredCut_bystander`, ArrowStarPolycategory, StarPolycategoryLaws), and add only what is missing.

**4. Theorem T** (K §5.1). C has no terminal object: for every T, the arrows π₁ ≠ π₂ on T⅋T.

## Notes
- **Agent L4** works in parallel on `research/c3-free-term-lifts`. It builds Fam_×(M) abstractly and proves F3.4 and F3.8 there. Your K3 is the bridge that carries them to C.
  - So state K3 so that it connects cleanly: the hom-sets of C between negative ⅋-products are in bijection with the pairs (φ, t), compatibly with composition and identities.
  - Keep your term-level description self-contained, in `Probe/`. I will reconcile the two descriptions later. Don't read L4's worktree.
- **Agent L1** works on D2 and D4, on `research/c3-r00-separation`, and may define comonoids itself. Write your own definitions in `Probe/`, named clearly.
- **K's evidence** includes k1_fz.py, k2_fox.py and k3_morphisms.py, with outputs. You may rerun them from copies.
- **If K3 does not fit,** formalise Lemma S and the (⇐) direction of K3 first: every h_{φ,t} is a comonoid morphism. Then do the (⇒) direction, step by step, as in K §4.2.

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

