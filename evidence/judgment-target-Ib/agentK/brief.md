You are research agent K for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment". Target I(a) is complete (records on #58: issuecomment-7222919049, 7223562759, 7223741982).

In review 28 the user changed the order of Target I(b). It now starts inside regime R00, with:
- I(b1): separation on the admissible reusable layer (agent D, in parallel);
- I(b2): its cartesian structure (your task);
- then relative and dependent contexts;
- then PI⚓ and alternative execution.

Work by hand; small scripts are evidence only.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-Ib/agentK.

## Background (read, then check)
- **Evidence.** The reports and scripts of I(a) are on the read-only worktree /root/research-worktrees/transcendental-syntax/c3-judgment-evidence, under evidence/judgment-target-I/: agentN, agentQ, agentP, agentB, each with brief.md and final-report.md.
- **Agent N's Theorem N9** [hand: N; laws computed]. In R00's admissible ∗-polycategory 𝐀 (admissible arrows up to ~ps; units hold, `admissibleArrows_rightStarUnits`), every negative literal Y = Xᵢ^⊥ is a commutative ⅋-comonoid:
  - δ′ = [+in(x), −a(x), −b(x)], a sign-tested G-net of degree 1;
  - ε = [+e(u)], the atom's generic point: admissible, of degree −1, not sign-tested.
- **N's claim, unchecked in general:** Fox's construction gives binary products ⅋ for commutative comonoids. N computed this only on Y⅋Y.
- **N's scripts** are in agentN/ (comonoid_adm.py, comonoid_adm2.py). Their `wired` function implements the executed wired cut. Copy them, with N's copies of agent M's evaluator, into your folder before running.
- **Agent Q's Theorem 1.** The sign-tested sector has no binary products A×A, because arrows there have degree ≥ 0. It does not cover 𝐀, whose arrows can have degree −1.
- **Agent P's Theorem C.** Arrows act on realisers by the wired cut (`wiredCut_mem`), unitally exactly on admissible ones (`comp_identity_iff`).

## What review 28 requires of I(b2) (condensed)
- **Keep four levels apart:**
  - an individual comonoid;
  - the category of comonoids (morphisms preserving copying and discarding);
  - a cartesian context category (products and a terminal context, with their universal properties);
  - a category with families.

  N9 gives the first level.
- **Prove the product universal property directly,** not merely the existence of comonoids. For f: Γ → A and g: Γ → B, the pairing ⟨f,g⟩ = (f⅋g)∘δ_Γ must satisfy:
  - π₁∘⟨f,g⟩ = f and π₂∘⟨f,g⟩ = g;
  - uniqueness: ⟨π₁∘h, π₂∘h⟩ = h.

  Also justify the ⅋-functoriality, and say how the absence of a represented ⅋ unit affects the construction.
- **Distinguish** separate duplication (agent N's Theorem N2 rules it out), shared dependency, and categorical diagonals.

## The coordinator's finding (verify it)
[computed: coordinator; script S/target-Ib/fz_naturality.py, output fz_naturality.out]

**Uniqueness fails for arbitrary admissible h.**
- Take f_z = [+qi(x), −o(z)]: Y → Y. It forgets its input and outputs a fresh generic point.
- f_z is admissible, and is a member by a hand argument: against the atom tests of ⊢ X, X^⊥ it gives a tree with independent equations. Check this.
- f_z is not a comonoid morphism:
  - δ∘f_z = [+qi(x), −c1(z), −c2(z)], one shared fresh point;
  - (f_z⅋f_z)∘δ = [+qi(x), −c1(z₁), −c2(z₂)], two independent fresh points.
- So h = δ∘f_z and ⟨f_z, f_z⟩ have the same projections but are different arrows.
- So Y⅋Y is not a product in the full subcategory of 𝐀. At best it is one in the category of comonoid morphisms, which is Fox's setting.
- The control, the term map [+qi(x), −o(i·x)], does commute with δ.
- **Interpretation:** copying a result differs from running the process twice. This is also Study 8's relational example.

## The coordinator's conjecture (prove or refute)
1. An admissible arrow between ⅋-powers of negative literals preserves δ if and only if its output terms contain no fresh variables.
2. It preserves ε if and only if its input patterns are variables.
3. `member_count` forbids a star that holds two input leaves of a tensor. So there are no genuinely binary term operations: an arrow Y⅋Y → Y cannot put both inputs and the output in one star.
4. Hence the category of comonoids and comonoid morphisms, restricted to ⅋-powers of one negative literal, is equivalent to the free cartesian category on the monoid of unary terms (under substitution), minus its terminal object.

## Tasks
1. **(K1)** Verify the f_z counterexample: membership, admissibility, and the computation.
2. **(K2)** In C = CComon_⅋(𝐀), commutative comonoids with comonoid morphisms:
   - prove, or refute, the product universal property directly, uniqueness included;
   - spell out ⅋-functoriality in the ∗-polycategory (composition along one object at a time);
   - give the role of the empty codomain list. Arrows into [] exist (counits), but the empty placement has no members, so [] has no identity.
3. **(K3)** Characterise the comonoid morphisms: the conjecture above, at least between ⅋-powers of negative literals, and more generally where you can.
4. **(K4) The terminal context.**
   - Does C have a terminal object, or what is the best substitute?
   - Check whether slices C/B, whose terminal object is id_B, are available. Their pullbacks belong to the next stage, so only record what you find.
5. **(K5)** Naturality of δ and ε with respect to comonoid morphisms, and closure of comonoid morphisms under composition and ⅋.
6. **(K6)** Exact scope statements: for every structure, say what interaction generates and what is supplied from outside.

## Report
- Labels: [hand] (with who checked it), [computed] (bounds stated), [Lean main] (a statement you read), [reading] with pages, [secondhand], [hypothesis].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it.
- Give definitions, theorems with complete proofs or explicit counterexamples, exact scope, open problems, and your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or /root/research-worktrees/transcendental-syntax/d2-reading (read-only; main at c00059e). If a `cd` fails, run nothing after it. You may read files in the c3-judgment-evidence worktree, but copy anything you run into your folder. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean formalisation. Scratch .lean files are allowed in your folder, checked with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <file>`. Never run `lake build`.
- Python only with `-I`, from scripts in your own folder. Start long runs with the tool's background option, not nohup.
- A finite check can refute a claim, not establish one. No claims of novelty.
- Work alone; do not contact other agents.