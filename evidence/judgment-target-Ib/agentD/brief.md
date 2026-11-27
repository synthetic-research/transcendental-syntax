You are research agent D for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment". Target I(a) is complete (records on #58: issuecomment-7222919049, 7223562759, 7223741982).

In review 28 the user changed the order of Target I(b). It now starts inside regime R00, with:
- I(b1): separation on the admissible reusable layer (your task);
- I(b2): its cartesian structure (agent K, in parallel);
- then relative and dependent contexts;
- then PI⚓ and alternative execution.

Work by hand; small scripts are evidence only.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-Ib/agentD.

## Background (read, then check)
- **Evidence.** The reports and scripts of I(a) are on the read-only worktree /root/research-worktrees/transcendental-syntax/c3-judgment-evidence, under evidence/judgment-target-I/: agentN, agentQ, agentP, agentB, each with brief.md and final-report.md.
- **Agent N's Theorem N9** [hand: N; laws computed]. In R00's admissible ∗-polycategory 𝐀 (admissible arrows up to ~ps; units hold, `admissibleArrows_rightStarUnits`), every negative literal Y = Xᵢ^⊥ is a commutative ⅋-comonoid:
  - δ′ = [+in(x), −a(x), −b(x)], a sign-tested G-net of degree 1;
  - ε = [+e(u)], the atom's generic point: admissible, of degree −1, not sign-tested.
  - Agent N's scripts are in agentN/: comonoid_adm.py and comonoid_adm2.py. Their `wired` function implements the executed wired cut. Copy them, with N's copies of agent M's evaluator, into your folder before running.
- **Agent P's dispute adequacy** [hand: P; re-derived by the coordinator].
  - The dispute of a member against a test is its unique class, up to isomorphism fixing the test, with stars read after erasing plain rays.
  - For members of a nonempty apart placement, disputes against one generated test determine the member up to `~E`. This holds for every member, not only sign-tested ones, because `placed_test_tree` [Lean main] makes member ⊎ generated test a single tree.
  - Raw disputes give presentation equivalence.
  - Outputs (residual normal forms) miss groupings.
  - Dispute identity is a congruence for the wired cut (`erasedEquivalent_wiredCut`, `wiredCut_mem`).
- **M2.9** (`erasedEquivalent_iff_orthogonal`, ErasedSeparation.lean). Separation by pass/fail against every test of the universe is proved only for sign-tested members. Agent P checked it for the R00 atom X₀ only (its open problem 1).

## What review 28 requires of I(b1) (condensed)
- **Separation and congruence on the admissible ⅋-layer,** distinguishing two routes:
  - separation by **faithful recording**: disputes contain the whole member, so separation may follow from recording;
  - separation by **residual execution or pass/fail**.

  Is the dispute observation independently motivated (Locus Solum's disputes and incarnation: the renders S/next-phase-2/agentG/ls-render/p-032.png and p-059.png), compositional, invariant under the intended equivalence, and compatible with the comonoid operations?
- **Classify the reusable objects and arrows,** including those that preserve copying and discarding. You take the objects; agent K takes the comonoid morphisms.

## Tasks
1. **(D1) Recording.** State exactly what P's dispute adequacy establishes on 𝐀's layer (negative literals, their ⅋s, δ′, ε, projections), and what it does not.
2. **(D2) Pass/fail separation on 𝐀.** Decide whether pass/fail against tests of the universe separates admissible arrows up to ~E. That is M2.9 beyond the sign-tested sector.
   - At least on the reusable layer: arrows between ⅋-powers of negative literals, including δ′, ε, projections and term maps [+in(s), −out(t)].
   - Then in general, or give an explicit pair of admissible members that are not ~E and that no universe test separates.
   - If both separation routes hold, compare them.
3. **(D3) Congruence.** Show that the layer's operations descend to each quotient you establish: composition (the wired cut), ⅋ of arrows, the pairing (f⅋g)∘δ_Γ, and the projections id⅋ε. Or give a counterexample.
4. **(D4) Classifying the reusable objects.** Which formulas carry a commutative ⅋-comonoid (δ: A → [A, A], ε: A → [], counit laws, coassociativity, cocommutativity) in 𝐀?
   - Agent N found negative literals and their ⅋s, and none for positive literals.
   - Test formulas with tensors, mixed atoms, and duals of known cases.
   - Prove or refute: "exactly the ⅋s of negative literals, up to isomorphism".
   - Use `member_count`, `defect_eq_starSum`, `AdmissibleAt` and the basis of atoms (the members of ⊢ Xᵢ are [+ℓ(t)] with t ∈ Gen(i·Y), agent P's Proposition A1).

## Report
- Labels: [hand] (with who checked it), [computed] (bounds stated), [Lean main] (a statement you read), [reading] with pages, [hypothesis].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it.
- Give definitions, theorems with complete proofs or explicit counterexamples, exact scope, the structure each result supplies from outside the interaction, open problems, and your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or /root/research-worktrees/transcendental-syntax/d2-reading (read-only; main at c00059e). If a `cd` fails, run nothing after it. You may read files in the c3-judgment-evidence worktree, but copy anything you run into your folder. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean formalisation. Scratch .lean files are allowed in your folder, checked with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <file>`. Never run `lake build`.
- Python only with `-I`, from scripts in your own folder. Start long runs with the tool's background option, not nohup.
- A finite check can refute a claim, not establish one. No claims of novelty.
- Work alone; do not contact other agents.