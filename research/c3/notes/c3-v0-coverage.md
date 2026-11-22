# C3 experiment: signed coverage of identity vehicles in `𝒰ᵒ`

*2026-11-22. Branch `research/c3-v0-coverage`, from `cd719d8` (main at `08def59`, #361). Follows `c3-v0-identity.md` (issuecomment-7081998768), step 2. Experiment only: no PR, no comments, no library module changed.*

**Evidence labels.**
- *Lean (name)*: `Probe/V0Coverage.lean` (about 590 lines, namespace `ProbeV0Coverage`), unless another module is named. It imports `V0Ident` and the earlier probes, all unchanged.
  - Check: `lake build Probe.V0Coverage`, or `bash research/c3/check.sh` (every probe, then the axiom audit).
  - No `sorry`, no `native_decide`, no new axiom, no warnings. `Probe/V0CoverageAxioms.lean` prints the axioms: every fact named here is within `propext, Classical.choice, Quot.sound`.
- *By hand*: argued here only. *Open*: not settled here.

## Scope

- **Universe.** `OU`, the reconstructed objective-instance universe with a site-only selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes, the library's ray-injective execution, #292's linear base, stable sites. Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) stays experimental; (c) stays the established reconstruction.
- **Claim.** Statements about every test (`oitests`) and every member (`ointerp`) of one formula; relocation enters through `V0Ident`'s equalities of pre-behaviours. Coverage is a necessary condition for identity soundness, stated wire by wire: `V_C` is not built as one constellation, and the wire contraction (step 3 of `c3-v0-identity.md`) is open.

## Correction: `HasRayAt` forgets the sign

- `V0Ident`'s `coverage_iff`, `coverage_of_side` and `gammaN_coverage` use `HasRayAt`: a ray at `ℓ` of **either** sign (Lean, `V0Ident`). A wire end `bℓ(X)` links only a ray of sign `!b`: a located `Φ` has a partner for it exactly when it has a ray of sign `!b` at `ℓ` (Lean: `partner_iff`).
- Tests do carry member-sign rays: `[−ℓ(i·U), +ℓ(j·U)]` is a test of `Xᵢ` (Lean: `ProbeV0.twoTest_mem`, in the permissive universe `𝒰ⁱ`). So `HasRayAt T ℓ` can be witnessed by a ray that does not link the wire: `coverage_iff` is about rays, not partners.
- `gammaN_coverage`'s content survives: its proof read rays of the right signs off `left_shape` and `right_shape` (Lean, `V0Ident`). It is re-derived, signed, below.
- From here on everything is signed: `HasSignedRayAt Φ b ℓ` (Lean). `σ = sg C w` is the member sign (`+` at `Xᵢ`, `−` at `Xᵢ^⊥`); `!σ` is the test sign.

## The `⊗` rule. Verdict: holds in Lean, for every formula

`tensor_rule` (Lean): if `ℓ`'s parent in `C` is `⊗` (`TensorLeaf`), every test of `⟦C⟧_w` has a ray of sign `!σℓ` at `ℓ`. The hand proof went through.
1. **Isolating witness** (Lean: `iso_witness`, `Isolates`). Some `(W, G) ∈ WitF C w` has a star `a` whose rays are all at `ℓ` (so one ray: `G` is a generic side, `VSide.uniq`), and a second star `a'`.
   - At `ℓ`'s `⊗`-parent the union keeps the literal's `[σℓ ℓ(X)]` (`literal_witness`) beside a star of the other side (`some_witness`, from `ifaceC`'s base).
   - A `⊗` ancestor adds a union. At a `⅋` ancestor the fusion takes `a'`, not `a`, and any star of the other side, so `a` survives unchanged (`fuse_refX`, `fuse_refY`).
   - The star count `#⊗(F) + 1` of the hand proof is not needed: `Isolates` carries the second star through the recursion (Lean: `iso_witness`).
2. **Membership** (Lean: `Iface.gen`): `G ∈ ⟦C⟧_w`, a `GenSide`.
3. **Orthogonality** (Lean): for a test `T`, `G ⊎ T` is in `𝒰ᵒ` with one class (`OOneAt` puts `G` first).
4. **Isolation** (Lean: `gl_links`): the links of `G ⊎ T` join a ray of `G` to a test-sign ray of `T` at its site. `T` has no internal links by `PreTest.free`, which `Iface.tests` supplies.
5. **Solving family** (Lean: `gen_cons`, `gl_solved`): each variable of `G` goes to the payload of its unique partner (`PreTest.uniq`), the identity on `T`. This is #360's `LinksSolvedBySubstitutions`.
6. **Contradiction** (Lean: #360's `AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions` and `AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`, #361's `LinkReach.of_linkClosed`).
   - Every hypothesis holds: `SupportBelow` and `AtMostOnePartner` from `OU`'s linear base, the family from step 5.
   - Without a test-sign ray at `ℓ`, the star `a` is closed under links, so it cannot reach `a'`.
   - `c3-v0-identity.md`'s counting-classes worry (an isolated star beside a classless remainder) does not arise: with a solving family, one class is one component (Lean: the #360 iff).

## The `⅋` rule. Verdict: holds in Lean; its root clause only for `Xᵢ`

- **`par_rule`** (Lean): if `ℓ`'s parent is `⅋` (`ParLeaf`), every member of `⟦C⟧_w` has a ray of sign `σℓ` at `ℓ`. By duality, as in the hand proof:
  - `⟦C⟧_w = oitests C^⊥ w` (`ointerp_eq_oitests_dual`, from `ointerp_dual` and `dual_dual`);
  - `ℓ` is a `⊗`-leaf of `C^⊥` (`parLeaf_dual`);
  - the test sign of `C^⊥` is the member sign of `C` (`sg_dual`, from `negLeaf_dual`).
- **The root clause, corrected.** "Every member covers the root" holds for `Xᵢ` (Lean: `atom_root_members`, from `member_sideΩ`) and **fails for `Xᵢ^⊥`**: `∅` is a member of `⟦Xᵢ^⊥⟧` and has no ray (Lean: `negAtom_empty_member`).
  - There the tests cover the root (Lean: `negAtom_root_tests`; `member_side` is about the tests of `Xᵢ^⊥`).
  - The two clauses are one fact read twice: the members of `Xᵢ` are the tests of `Xᵢ^⊥` (Lean: `ointerp_dual`).
- **Every leaf is covered by one side** (Lean: `leaf_cases`, `side_cover`): a `⊗`-leaf or the root of `Xᵢ^⊥` by every test, a `⅋`-leaf or the root of `Xᵢ` by every member.

## Signed coverage for identity vehicles. Verdict: holds in Lean, for every formula

- **`identity_coverage`** (Lean). Let `ρ` move `w` to `w'` (`Moves`), `ℓ` a leaf of `C` at `w`, `T` a test of `C` at `w` and `B` a test of `C^⊥` at `w'`. Then `T` has a ray of `C`'s test sign at `ℓ`, or `B` has a ray of `C^⊥`'s test sign at `ρℓ`.
  - `oitests_dual_reloc` makes `B` a relocated member of `⟦C⟧_w`, and `side_cover` picks the side.
  - Signs move with `ρ` (`hasSignedRayAt_relocate`, `negLeaf_reloc`, `sg_dual_reloc`).
- **`identity_partner`** (Lean): the same, as partners of the wire `[σℓ ℓ(X), σ'ρℓ ρℓ(X)]`, with `σ'` the member sign of `C^⊥` and `σ'ρℓ = !σℓ` (`wire_signs`).
- So no wire of an identity vehicle is an isolated star against an admissible pair `(T, B)` in `𝒰ᵒ` (Lean, as above). Whether `V_C ⊎ T ⊎ B` is one class is open.

## Checks

- **`Γn`** (Lean: `gammaN_coverage_signed`): every test of `FL` has `−u₀` and `−u₁`, every test of `FR` has `+v₂` (`v₂ = ρu₂`), from `tensor_rule`, `par_rule` and `gammaN_reloc`. `gammaN_coverage_of_signed` recovers `gammaN_coverage`'s statement.
- **`C = (X₀ ⊗ X₁^⊥) ⅋ X₂`** at `r₀` (Lean: `fm_tests`, `fm_members`, `fm_coverage`, `fm_partner`).
  - Every test has `−u₀` and `+u₁`: the test signs of a positive and of a negative leaf under `⊗`.
  - Every member has `+u₂`; with `C^⊥ = (X₀^⊥ ⅋ X₁) ⊗ X₂^⊥` at `r₁`, every test of `C^⊥` has `+v₂`.

## Deviations from the hand proof

1. **The root of a negative literal** is covered by the tests, not the members (Lean: `negAtom_empty_member`, `negAtom_root_tests`). Coverage is unaffected.
2. **Steps 3, 5 and 6 were already packaged** in `Iface.tests`' tree clause (`gen_tree`, with the probe's copies of the #360 lemmas). Both routes are in Lean (`tensor_rule` through #360, `tensor_rule_of_tree` through the tree clause); the new content is steps 1 and 4.
3. **Nothing broke.** The witness family is as described (unions at `⊗`, fusions at any two stars at `⅋`: `WitT`, `WitP`), and no #360 hypothesis failed (Lean: `tensor_rule`).

## Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, signed coverage holds for the identity vehicle of every MLL formula: each wire of `V_C` has a partner in `T` or in `B`, for every test `T` of `C` and `B` of `C^⊥` (`identity_partner`). The `⊗` rule is forcing with an isolating witness and #360's star-scoped class lemmas (`tensor_rule`); the `⅋` rule is its dual (`par_rule`); the root of `Xᵢ^⊥` is covered by the tests (`negAtom_empty_member`). The signed statements supersede `V0Ident`'s `HasRayAt` ones.
- **Next bounded step.** Step 3 of `c3-v0-identity.md`: the wire-contraction gluing, `V_C ⊎ T ⊎ B` one class. Coverage now gives every wire a linking ray in `T` or `B`.
- **Promote later, after review.** Nothing here: it all rests on `𝒰ᵒ`'s definitions, which are not in the library.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the established reconstruction.
