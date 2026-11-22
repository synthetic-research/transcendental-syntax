# C3 experiment: the nested identity sequent in `𝒰ᵒ`

*2026-11-22. Worktree `$S/f-nested` (detached at main `11db7e4`). Follows `c3-v0-tree.md` (issuecomment-7077882470). Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-nested/Probe/V0Nested.lean` (2509 lines), namespace `ProbeV0Nested`. It imports `Probe/V0Tree.lean` and the earlier probes, all unchanged.
  - To check it: `$S/f-nested/.probe/chk.sh Probe/V0Nested.lean`. The earlier `.olean`s are in `$S/f-nested/.probe/Probe/`; the whole chain builds in under a minute.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `#print axioms` gives `propext, Classical.choice, Quot.sound` for `nested_osequent`, `nested_glue`, `left_shape`, `right_shape`, `mm_mem`, `kk_ground`, `gl_glue`, `preTest_of`, `U3_noClass`, `B3_not_test` and `A3_test`. It gives `propext, Quot.sound` for `P3_not_solvable`.
- *Probe-prev (name)*: a declaration of `V0Tree.lean` or earlier. *Lean (name)*: a declaration on main. *By hand*: argued here only.
- **Which class theory.** Q1 and Q2 use the probe copies (`LinksSolvedByS`, `singleClass_iffS`, `acyclic_of_singleClassS`) through Probe-prev `tree_singleClass`, `allReach` and `star_solution`. Q3 uses #359's `ExecutionLinkPaths` (*Lean*: `LinkPath`, `LinkPath.not_singleClass`). Nothing depends on the parallel tree-lemma PR.

## Scope

- **The universe.** `OU` is a *reconstructed objective-instance universe*: selected site rays `±ℓ(t)` with plain `t`, plus uncoloured padding (Probe-prev `OU`). It is **narrower** than ES2022's objective fragment (the restriction after Def 2.2), which also allows prefix rays of other colours with plain arguments.
- **The claim.** Every result is about this reconstruction, not the source fragment. It also assumes counting classes, the library's ray-injective execution, #292's linear base and stable sites. It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.
- **Status.** (V0) is a serious but still experimental research direction; (c), syntactic typing under `JoinsDual`, remains the established reconstruction.

## The interpretation used for nesting

**No extension was needed** (Probe-prev `ointerp`, `oitests`, `oplacedTests`, `osequent`). `ointerp` is already recursive.
- `⟦A ⊗ B⟧ = (⟦A⟧ ⊙ ⟦B⟧)^⊥⊥` (`oitensor`).
- `⟦A ⅋ B⟧ = (¬⟦A⟧ ⊙ ¬⟦B⟧)^⊥`, up to the triple negation.
- Atoms are `Ωᵒ_i` and `¬Ωᵒ_i` at their addresses.
- Negations are taken in `𝒰ᵒ` at the formula's own sites.

**The sites** (Probe: `u0 … v2`):
- `Γ = ⊢ (X₀⊗X₁)⅋X₂, (X₀^⊥⅋X₁^⊥)⊗X₂^⊥` (`Γn`).
- Leaves `u₀ = (0,ll)`, `u₁ = (0,lr)`, `u₂ = (0,r)`, and `v₀`, `v₁`, `v₂` likewise under `(1, ε)`.
- The typed vehicle `typedN = [+u₀(X),−v₀(X)] ⊎ [+u₁(X),−v₁(X)] ⊎ [+u₂(X),−v₂(X)]`.

## Question 1, soundness. Verdict: holds in Lean, for every admissible test

**Theorem** *(Probe: `nested_osequent : osequent Γn typedN`)*. The typed linking is one class with every test `A ⊎ (B ⊎ ∅)`:
- `A` is any test of `(X₀⊗X₁)⅋X₂` at `r₀`;
- `B` is any test of `(X₀^⊥⅋X₁^⊥)⊗X₂^⊥` at `r₁`.

No counterexample exists in `𝒰ᵒ`.

**The route.**
1. **A vehicle/test frame** *(Probe: `VSide`, `PreTest`, `gl_links`, `gl_partner`, `preTest_of`, `gl_glue`, `no_double`)*.
   - `V` has one ray per site, of sign `σℓ`. `T` has at most one ray of sign `!σℓ` per site, not unifying with its own `σℓ` rays.
   - Then the links of `V ⊎ T` are exactly `V`'s ray at `ℓ` with `T`'s opposite ray at `ℓ`, and each ray has at most one partner.
   - With a rank (Probe-prev `acyclic_of_tree`), a per-star solution and a root, the union is one class.
   - The frame serves all four gluings: two kinds of member, the right test's members, and the sequent.
2. **Members of `⟦(X₀⊗X₁)⅋X₂⟧`** *(Probe: `mm_mem`)*. These are `[+ℓp(wp), +u₂(w₂)] ⊎ [+ℓs(ws)]` with `{ℓp, ℓs} = {u₀, u₁}`.
   - Against `ta ⊎ t₂`, the union is the tree `M₂ — ta — M₁`, `M₂ — t₂`.
   - `tensor_shapeL` is Probe-prev `tensor_test_shape` one level down.
3. **Left shape** *(Probe: `left_shape`)*, from four members:
   - a **main star** holds the one `−u₀(t₀)` and the one `−u₁(t₁)`, with a joint solution against `(0·Y, 1·Y)`;
   - possibly a **second star** holds the one `−u₂(t₂)`, with `t₂ ~ 2·Y`;
   - nothing else.
   - The generic members give the partition: a `−u₀`/`−u₂` or `−u₁`/`−u₂` star would close a cycle with a two-ray member star (`no_double`).
   - The indexed members give the joint solution and `t₂ ~ 2·Y`. Each link is first forced by a no-link argument, then extracted with `star_solution`.
4. **Right shape** *(Probe: `right_shape`, `kk_gen`, `kk_unif0/1`, `kk_ground`)*, from `[−v₀(q₀), −v₁(q₁)] ⊎ [−v₂(q₂)]`:
   - every star holds `+v₀` or `+v₁`, never both;
   - `+v₂` exists and shares a star with one of them;
   - **the joint clause**: for ground plain `g₀`, `g₁` and *any* plain `q₂ ~ 2·Y`, each star has **one** substitution sending its `+v₀`, `+v₁`, `+v₂` payloads to `0·g₀`, `1·g₁` and an instance of `q₂`.
5. **The gluing** *(Probe: `nested_glue`)*.
   - `A`'s main star is made plain and ground (Probe-prev `strip`), so wires `W₀`, `W₁` carry `0·g₀`, `1·g₁`.
   - `B`'s stars are solved by the joint clause with **`q₂ := t₂`, `A`'s second-star payload moved to `v₂`**. `W₂` takes `B`'s `+v₂` value, and `A`'s second star the matching instance.
   - The tree is `a — W₀ — b₀`, `a — W₁ — b₁`, `b₂ — W₂ — a₂` with `b₂ ∈ {b₀, b₁}` (ranks 0/1/2/3/4, `ρN`).

**Does grounding still work? (by hand, reading the proof).**
- **Partly.** Grounding still handles the left main star, which touches two wires, as in `c3-v0-tree.md`.
- **It does not settle** `B`'s star `b₂`. That star touches `v₂` and one of `v₀`/`v₁`, so it is constrained jointly by `A`'s ground main star *and* by `A`'s second star, whose payload is not ground.
- **What replaces it.** Orthogonality to **one** compound member, `[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(t₂)]`, encodes both constraints at once. This is legitimate because the two constraining stars of `A` are different stars, with independent variables; that independence is what `⊙` provides.
- So compositional constraints do appear, exactly at a test star touching two wires on the `⊗` side of the right formula. Admissibility forces them to be jointly solvable.

## Question 2, discrimination beyond one wire. Verdict: none here (by hand)

- **Which linkings are switching-correct (by hand).** The bijections `uᵢ ↦ v_{π(i)}` with `π(2) ≠ 2` all have a switching cycle `⊗_L — u_a — v₂ — ⊗_R — ⅋_R — v_b — u_b — ⊗_L`. So the correct linkings are `id` (typed) and `π = (0 1)`, the crossed `[+u₀,−v₁] ⊎ [+u₁,−v₀] ⊎ [+u₂,−v₂]`, the only mismatched one.
- **The crossed linking is rejected (by hand, not re-proved in Lean here).** Take `A = [−u₀(0·U), −u₁(1·U)] ⊎ ∅` and `B = [+v₀(0·Y), +v₂(Z)] ⊎ [+v₁(1·Y)]`. The wire `u₀–v₁` meets `0·_` against `1·_`. This is the single-wire failure of Probe-prev `crossed_fails_disc`.
  - Lean gap: `B`'s admissibility needs an `mm_mem` copy at the `v` sites.
- **Every rejection reduces to one wire (by hand, a sketch).** The argument rests on `left_shape` and `right_shape` (Lean).
  - The crossed union has the same tree shape as the typed one.
  - `right_shape`'s joint clause makes each `B` star's `v₂` constraint independent of its `v₀`/`v₁` constraint, so nothing propagates through `B`.
  - At `A`'s main star, `idxTerm` gives `0 = r` and `1 = l·r`. An index part of `tᵢ` unifying both with its typed index (admissibility) and with the swapped one (each crossed wire alone) must be a variable. The two variables must differ, else the typed joint solution fails.
  - So individual consistency of the crossed wires gives a joint solution.
  - Not formalised; I would rate it likely but unchecked, and it may depend on the numeral encoding `idxTerm`.

## Question 3, compositional consistency. Verdict: exists, but only with an inadmissible test (Lean)

**The witness** *(Probe: `U3_noClass`)*. Take
- `A₃ = [−u₀(0·(0·X)), −u₁(1·X)] ⊎ [−u₂(2·(1·X))]` and
- `B₃ = [+v₀(0·X), +v₂(2·X)] ⊎ [+v₁(1·X)]`.

Then `typedN ⊎ A₃ ⊎ B₃` has **no** correct saturated class:
- every link is a dual pair (pairwise unifiable), and each test-star–wire–test-star path is solvable alone (`U3_wires_alone`);
- yet the path `a — W₀ — b₀₂ — W₂ — a₂` is jointly inconsistent (`P3_not_solvable`: `0·x₀ = 1·x₄`).

**Where admissibility bites** *(Probe)*.
- `A3_test`: `A₃` is a test of `(X₀⊗X₁)⅋X₂`.
- `B3_not_test`: `B₃` is **not** a test of `(X₀^⊥⅋X₁^⊥)⊗X₂^⊥`. Its first star shares `X` between `+v₀` and `+v₂`, which violates `right_shape`'s joint clause.

With Q1, compositional inconsistency of the typed linking is possible in raw constellations and is excluded exactly by admissibility of the `⊗`-side test.

## What an induction over MLL formulas would need (by hand)

1. **A shape invariant for tests, by formula.** A test of `C` is a `PreTest` whose stars partition `C`'s leaves, one block per star. Here those blocks follow `C`'s switchings: `{u₀,u₁}`, `{u₂}` on the left, and `{v₀|v₁, v₂}` on the right. The invariant also needs a **solvability clause** for each star:
   - on the `⅋`-rooted side, one joint solution of the star's payloads against the indices, which can be made ground;
   - on the `⊗`-rooted side, one solution against *independent* targets from *different* dual stars.

   Both clauses must survive `⊗`/`⅋`, so the induction hypothesis has to carry them, not raw orthogonality.
2. **Sufficient members at each level** (like `mm_mem`, `kk_mem`, `vtestR`), to derive the shapes. The hypothesis therefore needs both directions: members exist, and tests have the shape.
3. **Transport of constraints.** The `⊗`-side member used for `B` was assembled from `A`'s data, ground values and raw payloads, star by star. In general this needs a "relocate the left test's stars to the right sites" lemma.
4. **Trees from the linking's correctness.** Ranks came from the switching structure. In general the at-most-one-parent condition should follow from the shape invariant plus Danos–Regnier.
5. **Universe.** Everything is in `𝒰ᵒ`. The calibration against ES2022's wider objective fragment is still open (see `c3-v0-tree.md`).

## Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, (V0) passes universal compound soundness for the nested identity sequent in Lean (`nested_osequent`). The only compositional constraint sits at a `⊗`-side test star touching two wires, and admissibility discharges it. A Lean witness (`U3_noClass`, `B3_not_test`) shows such constraints are real outside the admissible tests. Discrimination of the crossed linking stays single-wire (by hand).
- **Promote next** (after the parallel tree-lemma PR): the vehicle/test frame (`VSide`, `PreTest`, `gl_links`, `gl_partner`, `preTest_of`, `gl_glue`, `no_double`). It is general and it replaced most of the case analysis.
- **Next bounded step.** State the shape-plus-solvability invariant of item 1 and prove it for one generic connective step (tests of `A ⅋ B` and of `A ⊗ B` from those of `A`, `B`), before any full induction. Optionally close the Lean gap in Q2 (an `mm_mem` copy at the `v` sites, then the crossed rejection).
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the established reconstruction.
