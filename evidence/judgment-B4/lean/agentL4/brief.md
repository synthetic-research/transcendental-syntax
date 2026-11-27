# Agent L4: Lean, priorities 4 and 5 — Lemma U (free term substitutions) and comprehension in Fam_×(M): F3.4 and F3.6–F3.8

You are agent L4. Work at maximum care.
- Your worktree is /root/research-worktrees/transcendental-syntax/c3-free-term-lifts, on branch `research/c3-free-term-lifts`.
- Your topic for the lakefile comment is "free term lifts and comprehension in Fam_×(M) (review 29)".

## Targets, in order
**1. Lemma U, as a reusable theorem about free term substitutions** (record 7225925637, §3; review 29, 7226312781, §3(1)).
- **Generality.** State it for `TranscendentalSyntax.SourceStellar.Term σ` (TranscendentalSyntax/Syntax.lean), for any signature σ.
- **Dependencies.** Its file must import only TranscendentalSyntax.Syntax, or less, so that it is independent of R00. Review 29 asks for it not to be tied to R00.
- **The pieces:**
  - (a) Variable positions and substitution: if the variable x occurs in t, and t.subst θ = t.subst θ′, then θ x = θ′ x.
  - (b) **The lift decomposition**, for term tuples.
    - Let p = (t_k) be a tuple of terms in variables y₁ … y_m, σ a tuple of terms, and u a tuple, with p∘u the componentwise substitution.
    - Then any two solutions u, u′ of p∘u = σ agree on every variable that occurs in some t_k.
    - And changing a solution on variables that occur in no t_k gives a solution.
    - State the natural bijection {u | p∘u = σ} ≃ (solvable ? unit : empty) × (assignments of the unused variables), or the equivalent pair of statements, whichever is cleaner.
  - (c) **Naturality** under precomposition, if it is cheap.
- **Hypotheses (U1)–(U4)** must appear explicitly in the statement, as review 29 asks:
  - (U1) componentwise typing: if you include sorts, each component is chosen independently;
  - (U2) composition by substitution;
  - (U3) a free signature, with syntactic equality;
  - (U4) one tuple per arrow.
  - Put the reading of each in the file header.

**2. The category Fam_×(M) of R00's typed unary terms** (agent F, EV/judgment-target-Ib/agentF/final-report.md, §1; agent K, EV/judgment-target-Ib/agentK/final-report.md, §4).
- **M.** For sorts i, i′, M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b : b a term in the single variable x}.
  - Use the signature and `indexTerm` of Experiments/LocalisedStellar/Core.lean, with `dot` and the constants l, r, g. Check these names.
  - Composition is substitution.
- **Three facts:**
  - (M-a) every M(i, i′) contains the two distinct constants (indexTerm i′)·l and (indexTerm i′)·(l·l);
  - (M-b) no element of M is l or l·l;
  - (M-c) if t contains x, then w ↦ t[w/x] is injective.
- **Fam_×(M), on nonempty families.**
  - Objects: nonempty lists of sorts.
  - Arrows (δ_j)_{j≤m} → (γ_k)_{k≤n}: pairs (φ, t), with φ: [n] → [m] and t_k ∈ M(δ_{φ(k)}, γ_k).
  - Composition and identities as usual.
- This file may import Core.lean.

**3. F3.4** (F §4). In Fam_×(M), p has a pullback along every σ iff p is isomorphic over its codomain to a product projection, or p is an isomorphism.
- Define "has a pullback" concretely, as a universal cone.
- F's proof:
  - Step 1: every t_k = x, by a constant σ with no cone, using (M-b).
  - Step 2: φ is injective, by two distinct constants, using (M-a).
  - Step 3: p is then a projection.
- Prove the C⁺ and slice forms too, if they are cheap.

**4. F3.6–F3.8** (F §4). Let Fam_×(M)⁰ adjoin a strict initial object 0, with Γ⅋0 := 0.
- F3.6: r·x is carrable.
- F3.7: a map with a ground output is not carrable, even in Fam_×(M)⁰.
- F3.8: every comprehension-stable family is a proposition times a constant. State it via the sections of a carrable p.

**5. Optional.** E's Theorem P, the pullback criterion (EV/judgment-target-Ib/agentE/final-report.md): a pullback exists iff each component is unifiable, the mgu is well-typed, and exactly one variable is left free.

## Notes
- **Agent L2** works in parallel on K3, on `research/c3-r00-products`. K3 is the bridge from stellar comonoid morphisms to Fam_×(M), and it carries your F3.4 and F3.8 to the category C.
  - So keep your Fam_×(M) a plain, self-contained definition. I will reconcile the two branches.
  - Don't read L2's worktree.
- **Builds.** Your files should be light: they depend on Syntax.lean and Core.lean at most. Use `lake env lean` freely.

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

