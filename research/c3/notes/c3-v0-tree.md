# C3 experiment: the typed linking against every compound test in `𝒰ᵒ`

*2026-11-22. Worktree `$S/f-tree` (detached at main `9dedf22`). Follows `c3-v0-objective.md` (issuecomment-7077298554). Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-tree/Probe/V0Tree.lean` (1535 lines), namespace `ProbeV0Tree`. It imports `Probe/V0Objective.lean`, which imports the earlier probes unchanged.
  - To check it: `$S/f-tree/.probe/chk.sh Probe/V0Tree.lean`. The earlier probes' `.olean`s are in `$S/f-tree/.probe/Probe/`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `#print axioms` gives `propext, Classical.choice, Quot.sound` for `typed_osequent`, `typed_glue`, `tree_singleClass`, `star_solution`, `tensor_test_shape`, `tside_joint`, `par_test_shape` and `vtest`. It gives `propext, Quot.sound` for `acyclic_of_tree`.
- *Probe-prev (name)*: a declaration of `V0Objective.lean` or earlier. *By hand*: argued here only.
- **Which class theory.** I used the probe copies (`LinksSolvedByS`, `singleClass_iffS`, `acyclic_of_singleClassS`, `finiteClasses_of_acyclicS`). I did not use #359's `ExecutionLinkPaths` or #360's library versions, which merged while this ran. Only `PresentedDiagram.step_of_link` and `exists_vertex_of_reach` come from main, inside `star_solution`.

## Scope

- **The universe.** `OU` is a *reconstructed objective-instance universe*: selected site rays `±ℓ(t)` with plain `t`, plus uncoloured padding (Probe-prev `OU`). It is **narrower** than ES2022's objective fragment after Def 2.2, which allows prefix rays of any colour with plain arguments, including other prefix colours such as `c` and `t`.
- **The claim.** Every result here is about the reconstruction, not the source fragment. It also assumes counting classes, the library's ray-injective execution, #292's linear base and stable sites. It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.
- **A later calibration (not done here).** Is excluding the other prefix colours essential or only convenient? By hand: the proofs use the exclusion in two places. First, every ray of a test is either a site ray or inert, so link classifications never meet a foreign coloured ray (`dual_obj`). Second, `strip` makes a solution plain by replacing coloured subterms. A test carrying `c`/`t` rays could link to itself or to other tests through those colours, and the shape lemmas would then need those links accounted for. I expect the exclusion to be essential for the shape lemmas as stated, and unknown for the soundness result.

## 1. Tree gluing (Probe)

**`acyclic_of_tree`.** It takes a rank `ρ` on stars and two hypotheses:
- every link changes the rank by exactly one;
- each star has **at most one** linked position towards lower ranks (its parent link).

Under these, the dependency graph is acyclic (`DependencyAcyclic`). Nothing bounds the links towards higher ranks, so stars may branch. This extends `acyclic_of_grading`, which also bounded upward links and so covered paths only.
- **The proof.** Parents are unique, so the ancestor at a given rank is unique. After going up, a non-backtracking walk keeps going up. A walk that starts by going down never returns to an ancestor-or-self of its start: re-entering would retrace the parent link.

**`tree_singleClass` (the tree gluing theorem).** The hypotheses:
- (i) a family `κ` of star substitutions solves every link (`LinksSolvedByS`). This is the **compatibility across branches**: one substitution per star serves all of that star's links, so variables shared within a star are respected;
- (ii) at most one partner per ray;
- (iii) acyclicity (for instance from `acyclic_of_tree`);
- (iv) a root star reaches every star.

Then there is exactly one correct saturated class, and finitely many classes.
- **Why (i) matters.** Individually unifiable links on a tree are not enough (#359's `mismatch_no_diagram`). (i) is a joint solution, and the proof below constructs one.

**The converse tool: `star_solution`.** Assume at most one partner per ray, a class `D`, and every star reaching `o`. Then one substitution `α` at `o` solves all of `o`'s links, each with the partner's own substitution. Several variables per ray are allowed (no `OneVariable`).

## 2. Shapes of compound tests (Probe; necessary direction only)

**`tensor_test_shape`.** A test `A` of `X₀ ⊗ X₁` at `r₀` is **one star** with:
- exactly one `−u₀(t₀)` and one `−u₁(t₁)` (`TSide`);
- no positive `uᵢ`-ray unifying with `tᵢ`;
- otherwise only padding.

One substitution `α` on that star solves `t₀ ≤ 0·Y` and `t₁ ≤ 1·Y` jointly.
- **The route.** Orthogonality to the member `[+u₀(X)] ⊎ [+u₁(X)]` gives the shape (`preT_of`, `linksH`, `tside_of`, connectivity by `allReach` and `reach_closed`).
- Orthogonality to `[+u₀(0·Y)] ⊎ [+u₁(1·Y)]` gives the joint solution (`tside_joint`). Each link is first forced to exist by a no-link argument; then `star_solution` applies.
- This reuses `test_side`'s method (generic generator, then the indexed one) and `hT_O`'s members, all through `gens_memO` and `mem_biorthO`.

**`par_test_shape`.** A test `P` of `X₀^⊥ ⅋ X₁^⊥` at `r₁` (`PSide`) has:
- at most one `+v₀(s₀)` and at most one `+v₁(s₁)`;
- the two in **different** stars;
- every star holding one of them;
- no negative `vᵢ`-ray unifying with `sᵢ`.

And each `sᵢ` unifies with `i·gᵢ` for **every** ground plain `g₀`, `g₁`.
- **The tool: `vtest`.** It is a `hT_O`-style lemma at the `v` sites: `[−v₀(q₀), −v₁(q₁)]` lies in `ointerp (X₀^⊥ ⅋ X₁^⊥) r₁` whenever `q₀`, `q₁` can be solved jointly against any two members' special payloads (`member_side`).
- **The shape** comes from the test `[−v₀(X), −v₁(Y)]` (`preP_of`, `linksK`, `pside_of`). The "different stars" part comes from the 2-cycle that would otherwise exist, contradicting `acyclic_of_singleClassS`.
- **Unifiability** comes from `[−v₀(0·g₀), −v₁(1·g₁)]` by a no-link argument (`pside_unif`).

**An observation (by hand).** The `+vᵢ` rays are **optional**. `P = ∅` passes every tensor test at `v`: by the `v`-analogue of `tensor_test_shape`, each such test is one star with no internal link, hence one class. So `∅` is a par test, and so is `[+v₁(1·Y)]` alone. The proof handles missing `p₀`/`p₁` uniformly. Whether degenerate par tests matter for (N)/properness is not examined here.

## 3. Joint solvability (Probe: `typed_glue`)

The union is `typedV ⊎ (A ⊎ P)`. Its links are `−u₀(t₀)–+u₀(X)`, `−u₁(t₁)–+u₁(X)`, `−v₀(X)–+v₀(s₀)` and `−v₁(X)–+v₁(s₁)` (`link_core`, `GL`). The tensor star's `t₀` and `t₁` may share variables. **The compatible family:**
- **The tensor star.** Take `α` from `tensor_test_shape`. Make it plain (`strip`: coloured subterms become `X`) and then ground (every variable becomes `idxTerm 0`). This gives `α'` with `t₀[α'] = 0·g₀` and `t₁[α'] = 1·g₁`, for ground plain `g₀`, `g₁`.
- **The wires.** `Wᵢ ↦ i·gᵢ`.
- **The par test.** `par_test_shape` gives `βᵢ` with `sᵢ[βᵢ] = i·gᵢ`. They live on different stars (`PSide.split`), so they never conflict.

Grounding is what separates the two sides: once the tensor star's values are fixed and ground, each par star only has to match its own ground term.

**The tree.** Ranks are 0 for the tensor star, 1 for the wires and 2 for the par stars. Each star has one parent link (`gl_step`, `gl_down`), and each ray has at most one partner (`gl_partner`). The root is the tensor star: it reaches the wires, and through them every par star (`PSide.cover`). `tree_singleClass` then gives `OU` at the sequent's sites and one class.

## 4. The universal statement (Probe)

**`typed_osequent : osequent Γc typedV`.** For `Γ = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`, the typed vehicle `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]` is one class with **every** admissible compound test `A ⊎ (P ⊎ ∅)` in `𝒰ᵒ`.
- It is the compound counterpart of `typed_realised`.
- **No counterexample:** none exists in `𝒰ᵒ`, since the theorem is universal.
- With Probe-prev `crossed_rejectedO`, the typed linking is in `⟦⊢ Γ⟧ᵒ` and the crossed one is not, both in Lean.

**Compositional discrimination (out of scope, an observation by hand).** For this `Γ`, no admissible test makes the typed wires each consistent but jointly inconsistent. Two facts make that impossible: the tensor test's sharing is bounded by `tside_joint`, and the par test's stars are separate. A test that discriminates compositionally would need a test star touching two wires *and* another star constraining the same variables. That first becomes possible with nested connectives (for example a par of tensors, whose tests can carry several site rays in one star).

## 5. What remains for general compound soundness (by hand)

1. **Shapes for arbitrary formulas.** `tensor_test_shape` and `par_test_shape` are specific to one level of connectives over atoms. In general, the necessary shape of `ointerp C w` tests needs an induction on `C` through `oitensor` and `oneg`. Par tests of compound premises are not one-ray stars.
2. **Joint solvability in general.** Grounding works here because each par star touches one wire. With nested connectives a test star can touch several wires on both sides, and the family `κ` must be built along the proof net's structure, presumably from the correctness criterion of the linking. This is where compositional discrimination can appear.
3. **Trees in general.** `acyclic_of_tree` covers branching. For a general vehicle, the rank must come from the sequent's structure (the depth in the test-vehicle tree), and the at-most-one-parent hypothesis must be proved from the shapes.
4. **Other universes.** Results hold in `𝒰ᵒ` only. Transport to ES2022's objective fragment (other prefix colours) is the calibration noted under Scope.

## 6. Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, (V0) passes universal compound soundness for `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` in Lean (`typed_osequent`). With `crossed_rejectedO`, the typed and crossed linkings are separated, by atom discrimination only.
- **Promote** these as general lemmas beside #360's star-scoped theory:
  - `acyclic_of_tree` (tree grading; the library's `DependencyAcyclic.of_grading` is the path case);
  - `tree_singleClass`;
  - `star_solution` (the multi-variable, star-scoped extraction);
  - `reach_closed`.
- **Next bounded step:** a sequent whose tests can link one star to two wires on each side, for example `⊢ (X₀ ⊗ X₁) ⅋ X₂, …`. It is the smallest place where the grounding argument fails and compositional discrimination could appear. Do it before any general induction.
- **The C3 plan.** No change is decided here. (V0) stays a research track.
