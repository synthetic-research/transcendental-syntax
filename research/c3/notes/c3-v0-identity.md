# C3 experiment: identity vehicles in `𝒰ᵒ`, the member-based route

*2026-11-22. Worktree `$S/f-ident` (detached at main `08def59`). Follows `c3-v0-transport.md` (issuecomment-7081455370) and the source-contract comment after it. Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-ident/Probe/V0Ident.lean` (481 lines), namespace `ProbeV0Ident`. It imports `V0Transport` and the earlier probes, all unchanged.
  - To check it: `$S/f-ident/.probe/chk.sh Probe/V0Ident.lean`. The earlier `.olean`s loaded without a rebuild; `V0Ident.olean` is in `.probe/Probe/`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `Probe/V0IdentAxioms.lean` prints the axioms: every fact named below gives `propext, Classical.choice, Quot.sound`.
- *Probe-prev (name)*: a declaration of `V0Transport.lean` or earlier. *Lean (name)*: a declaration on main.
- *Computation*: `$S/f-ident-py/part.py`, `strong.py`, `witness.py` (Python), in a **partition abstraction**: a constellation is a partial partition of the leaves, orthogonality is "the bipartite star graph is a tree". It drops payloads, padding, several rays at one site and internal links, so it is evidence, not proof.
- *By hand*: argued here only.

## Scope

- **The universe.** `OU` is the reconstructed objective-instance universe with a site-only selection, **narrower** than ES2022's all-colour objective fragment (the source-contract comment). Counting classes, the library's ray-injective execution, #292's linear base, stable sites. Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) stays experimental; (c) stays the established reconstruction.
- **The pairs.** I read step 2's `B` as the sequent's second test, a test of `C^⊥` at `v` (as in `osequent`), not a member of `C^⊥`. Read literally it fails at once (by hand): for `C = X₀ ⅋ X₁`, `E = ∅ ⊎ ∅` is a test of `C` (Probe-prev `empty_gensTestO`), and `ρ(E)` is then a member of `C^⊥` by step 1, so with `T = E`, `B = ρ(E)` both wires are isolated.
- **Out of scope**, as agreed: arbitrary proof nets, full MLL soundness.

## Step 1, relocation invariance. Verdict: holds in Lean, as an equality, for every formula

It splits into two parts, neither of which needs case analysis.
- **Duality at one address** (Probe: `ointerp_dual : ointerp C.dual w = oitests C w`). By induction on `C`.
  - Every `ointerp C w` is an orthogonal in its own universe (`ointerp_eq_oneg`), so `⟦C⟧^⊥⊥ = ⟦C⟧` (`oneg_oneg_ointerp`, from *Lean* `PreBehaviour.triorthogonalIn` with `OOneAt.symm`).
  - The `⊗` case uses that twice, at the operands. The `⅋` case uses `A^⊥⊥⊥ = A^⊥` once, at the root.
- **Naturality** (Probe: `ointerp_reloc : Moves ρ w w' → ointerp C w' = image ρ.relocate (ointerp C w)`). `Moves ρ w w'` says that `ρ` sends each address `w·p` to `w'·p`.
  - The core is `otransport L`: a *Lean* `PreBehaviour.Transport` of `(OU L, OOneAt L)` onto `(OU (ρL), OOneAt (ρL))` along `ρ.relocate`, on site-prefixed constellations.
  - From it come `image_oneg` (`(ρA)^⊥ = ρ(A^⊥)`), `image_OΩ` (atoms) and `image_oitensor` (`⊗`, through *Lean* `PreBehaviour.image_pretensor`).
- **Headline** (Probe):
  - `ointerp_dual_reloc : ⟦C^⊥⟧_{w'} = ρ(oitests C w)`;
  - `oitests_dual_reloc : oitests C^⊥ w' = ρ(⟦C⟧_w)`, so the tests of the dual are the relocated members.
  - Both are **equalities** of pre-behaviours of `𝒰ᵒ`, not inclusions.
- **For `Γn`** (Probe: `swapRel`, `moves_swap`, `FL_dual`, `gammaN_reloc`). `swapRel 0 1` exchanges conclusions 0 and 1. It gives `oitests FR r₁ = ρ(⟦FL⟧_{r₀})` and `⟦FR⟧_{r₁} = ρ(oitests FL r₀)`.

## Step 2, coverage. Verdict: not refuted; proved for `Γn` and reduced in general, but the general proof is open

- **Reduction to `C` alone** (Probe: `coverage_iff`, `cover_dual_iff`, `hasRayAt_relocate`). The wire at leaf `ℓ` meets every admissible pair `(T, B)` exactly when no test `T` and no member `M` of `⟦C⟧_w` *both* miss `ℓ`.
  - No vehicle and no dual formula is involved.
  - `coverage_of_side`: it suffices that every test covers `ℓ`, or that every member covers it.
- **`Γn`** (Probe: `gammaN_coverage`, `gammaN_members_cover_u2`).
  - Every test of `FL` has rays at `u₀` and `u₁` (Probe-prev `left_shape`), and every test of `FR` has a ray at `v₂ = ρu₂` (Probe-prev `right_shape`). So every wire of `typedN` meets `A` or `B`.
  - By the reduction, every member of `⟦FL⟧` covers `u₂`.
- **General rule** (Computation, all 1308 leaf positions of the formulas with 2 to 5 positive atoms; the abstraction does not see polarity):
  - a leaf whose parent is `⊗` is covered by **every test**;
  - a leaf whose parent is `⅋`, or that is the root, is covered by **every member**.
  - In `C^⊥` the parent connective is the dual, so `T` covers the `⊗`-children of `C` and `B` covers its `⅋`-children. Coverage holds for every `C` up to 5 leaves.
  - `Γn` agrees: `u₀`, `u₁` sit under `⊗`, and `u₂` under `⅋`.
- **Why the general Lean proof is open (by hand).** The natural proof is forcing. For a `⊗`-child `ℓ`:
  1. Exhibit a member of `⟦C⟧` in which `ℓ` is a one-ray star, beside at least one other star (computation: such a **singleton witness** exists in every case checked).
  2. A test missing `ℓ` then leaves that star without a partner.

  Two gaps remain.
  - **Existence.** Singleton witnesses must be built through every ancestor. Pre-tensors give them only through `⊗` ancestors of members and `⅋` ancestors of tests. Through the other ancestors one needs elements of a bi-orthogonal, which is the switching combinatorics `c3-v0-transport.md` met at `⊗`. The obstacle is smaller here: existence of one witness, where transport needed all tests.
  - **Counting classes.** An unpartnered star beside a remainder with **no** class still counts as one class. `U3_noClass` (Probe-prev) shows that classless constellations exist. Forcing therefore also needs the remainder to have a class: for example, orthogonality to the same witness without the singleton, which works when `∅` is a test of the sibling. This is *Lean*'s `not_singleClass_of_noLinkAcross`, which needs a class on both sides.

## Step 3, wire contraction. Verdict: not entered (step 2 is not proved in general)

By hand, for orientation only.
- **The graph.** With coverage, a wire meeting both `T` and `B` is a subdivided edge of the graph of `ρ(T) ⊎ B`, and a wire meeting one side is a pendant star.
- **The payloads.** `[+u(X), −ρu(X)]` equates the two payloads exactly as unification of the relocated ray with `B`'s ray does.
- **The obligation.** The real work is a bijection of correct saturated classes. Repeated star occurrences and cycles are allowed (correct diagrams need not be trees), so this is more than graph contraction.
- I did not check whether the library's `Contraction*` modules (diagram steps) fit this vehicle-erasure map.

## Step 4, acceptance. Verdict: not entered

`nested_osequent` and `⊢ C, C^⊥` are not re-derived. For `Γn`, steps 1–2 hold in Lean (`gammaN_reloc`, `gammaN_coverage`), so only step 3 would remain for this instance.

## Reuse of `RelocationNaturality` / `StableRelocation`

- **Used directly.**
  - `PreBehaviour.Transport` and its `orthogonalIn_image`, `image_pretensor`.
  - From `SiteRelocation`: `relocate`, `relocate_disjointUnion`, `relocate_injective`, `colourMap_colour`, `colourUnmap_image`, `unterm`, `mapRays_mapRays`, `ray_plain`, `linearConstellations_relocate_iff`, `orthogonalOneClasses_relocate_natural`.
  - `SitePrefixed.of_objective`, `.disjointUnion`.
- **Not reusable as is.** `SiteRelocation.transport` is stated for `stableLocations.UniverseAt`, whose located rays are `±ℓ(y)` with a variable. `OU` allows plain payloads `±ℓ(t)`.
  - So `otransport` re-proves its `maps`/`onto` for `OLocated` (about 60 lines: `oloc_relocate`, `oloc_unterm`, `relocate_unterm'`, `OU_relocate_iff`). It mirrors `transport` and adds no new abstraction.
- **Not needed.** The one-operand fixed-test results. In step 1 both operands of every orthogonality move together, inside one relocated universe.

## Recommendation

- **Record on #58.**
  - In the reconstructed `𝒰ᵒ`, relocation invariance holds in general as an equality: `⟦C^⊥⟧_{w'} = ρ(oitests C w)` and `oitests C^⊥ w' = ρ(⟦C⟧_w)` (`ointerp_dual_reloc`, `oitests_dual_reloc`). It is built on the library's `PreBehaviour.Transport`.
  - Wire coverage reduces to a property of `C` alone (`coverage_iff`) and holds for `Γn` (`gammaN_coverage`). A partition computation supports a parent-connective rule up to 5 leaves.
  - The general coverage proof and steps 3–4 are open.
- **Next bounded step.**
  1. Prove the parent rule in Lean by forcing, with a singleton-witness existence lemma by induction on `C`.
  2. Try it first where the computation predicts it: one `⊗`-under-`⅋` level, such as `(X₀ ⊗ X₁) ⅋ X₂`.
  3. If existence fails at the `𝒰ᵒ` level (payloads, padding, classless remainders), that is the clean negative result to look for.
- **Promote later, after review.** `ointerp_dual`, `otransport` and `ointerp_reloc` are general and short. Promoting them would need the `𝒰ᵒ` definitions themselves in the library, which has not been decided. Nothing is promoted here.
- **Semantic foundations.**
  - Nothing here argues for reconsidering them yet. Step 1 is an equality, not an inclusion, and step 2 has no counterexample.
  - The counting-classes point above (an isolated star beside a classless remainder is "one class") deserves a separate check before step 3. If admissible tests can exploit it, the `OOneAt` reading rather than the route would be the thing to revisit.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the established reconstruction.
