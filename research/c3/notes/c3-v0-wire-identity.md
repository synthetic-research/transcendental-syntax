# C3 experiment: identity soundness without joint solvability, by fusing wires

*2026-11-22. Branch `research/c3-v0-wire-identity` (never merged), from `96ca6f9`
(`research/c3-v0-contraction`), with the library branch `proofs/wire-fusion` (`b3797d7`, module
`WireFusion`) merged. Follows `c3-v0-contraction.md`. Not posted.*

**Evidence labels.** *Lean (name)*: a declaration of `Probe/V0WireIdentity.lean` (namespace
`ProbeV0WireIdentity`), or of the library module `WireFusion` or its calibration
`WireFusionExamples` where named. `Probe/V0WireIdentityAxioms.lean` prints the axioms: every
headline fact depends on `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no
`native_decide` (`bash research/c3/check.sh` audits every probe). *By hand*: argued here only.
*Open*: neither.

## Scope

- **The universe.** `OU`, the reconstructed objective-instance universe with a site-only
  selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes, the
  library's ray-injective execution, #292's linear base, stable sites. Not ES2022 Def 6.1,
  Def 6.13 or Thm 6.14 as printed. (V0) stays a research track; (c) the established
  reconstruction.
- **The library part is `OU`-free.** `WireFusion` is stated for any signature, selection and
  constellation, counting classes, with no MGU hypothesis.

## Verdict

- **Identity soundness holds for every `C`, with no joint solvability** (Lean:
  `identity_osequent_fused`): `V_C ∈ ⟦⊢ C, C^⊥⟧ᵒ`, where `V0Contraction`'s `identity_osequent`
  needed `JointlySolved C r₀`.
- **`nested_osequent` is re-derived** (Lean: `nested_osequent_fused`, through `idVehicle_FL`),
  with exactly `V0Nested`'s statement.
- `JointlySolved` itself is not proved: it is no longer needed (by hand).

## The library lemma: fusing a wire (Lean, `WireFusion`)

- **The setting** (Lean: `RawConstellation.WireFusion`). A wire `[x, y]` whose only variable `X`
  occurs in `x`; a partner `z` of `x` in another star; at most one partner per ray; the link's
  equation `X = t`, with `t` plain (the colour-erased `z` is the colour-erased `x` with `t` for
  `X`); the fusion removes the wire and puts `y′ = y[X := t]` in place of `z`
  (`RawConstellation.fuseWireAt`); and the identification, every ray dual to `y` dual to `y′`.
  Other stars are arbitrary.
- **The classes correspond one to one** (Lean: `RawConstellation.WireFusion.classBijection`;
  corollaries `singleClass_iff`, `finiteClasses_iff`, `noClass_iff`).
  - Wires are inserted at the copies of the fused star (`insertWires`) and contracted back in a
    saturated diagram (`contractWires`, with the matching `xEdge`, `zEdge`), and inserting
    after contracting gives the diagram back up to isomorphism (`insertContractIsomorphism`).
  - Equations, separately and both ways (`insertWires_satisfied`, `satisfied_of_insertWires`):
    `X` takes the value of `t`, and the wire's link solves `X`, since `X` is `x`'s only variable
    and occurs in it.
  - Isomorphisms are transported and restricted (`insertIsomorphism`, `isoRestrict`), so the map
    on classes needs no representative or solution and is injective (`contractClass_class`,
    `contractClass_injective`).
- **Iterable** (Lean: `atMostOnePartner_fused`, `dual_unfuse_iff`,
  `RawConstellation.rayRef_fuseWireAt`, `RawConstellation.WireFusion.of_fuseWireAt`): at most
  one partner per ray survives, and duality in the fused constellation is duality back in the
  original, with `y` for `y′`.
- **The identification is needed** (Lean: `WireFusionExamples.mismatch_changes_classes`). In
  `[a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(X))] + [+c(q(g₂(X))), b(X)]`, fusing the middle star
  into its left partner meets every other condition (`wireFusion_of_identification`); the
  identification holds exactly when `g₁ = g₂` (`identification_iff`), and for `g₁ ≠ g₂` the
  classes go from none to two. The library-level form of `V0Contraction`'s
  `contraction_needs_identification`.

## A. Independent wires, one after another. Verdict: holds (Lean)

- **The family** (Lean: `WireData`, `WireData.Valid`, `WireData.stage`): wires `k < N`, each with
  `WireFusion`'s conditions checked in the first constellation `Φ`, independent: no wire is a
  partner, the partner rays are different, and no two `y`s are dual.
- **Each step is a fusion** (Lean: `WireData.stage_fusion`), at most one partner per ray kept
  along the way (`WireData.stage_atMostOnePartner`). The rays of a stage are `Φ`'s, except
  removed wires and fused partner rays (`WireData.stage_ref_cases`, `stage_ref_other`,
  `stage_ref_partner`, `stage_shape`). A ray dual to `y` at a stage is `Φ`'s, or an earlier `y′`,
  which descends to an earlier `y` and is excluded; so the identifications checked in `Φ`
  suffice.
- **So the classes of `Φ` and the last stage correspond** (Lean: `WireData.singleClass_iff`,
  `WireData.finiteClasses_iff`).

## B. The wires of a wire frame. Verdict: holds (Lean)

- **The choice** (Lean: `partnerChoice`, `wireData`, `wc_cases`). In `wire_glue`'s frame the wire
  at `ℓ` is `[σℓ ℓ(X), !σℓ (r ℓ)(X)]`.
  - If `M` has a ray `σℓ ℓ(s)`, its relocation `σℓ (r ℓ)(s)` in `B` is the partner of
    `x = !σℓ (r ℓ)(X)`; `y = σℓ ℓ(X)` and `y′ = σℓ ℓ(s)`, `M`'s ray. The identification: the
    only ray dual to `y` is `T`'s `!σℓ ℓ(t)`, dual to `y′` by `right_links`.
  - Otherwise coverage gives `T`'s `!σℓ ℓ(t)` as the partner of `x = σℓ ℓ(X)`; `y = !σℓ (r ℓ)(X)`
    and `y′ = !σℓ (r ℓ)(t)`. The identification is empty: a partner of `y` would be `B`'s
    `σℓ (r ℓ)(s)`, the relocation of a member-sign ray of `M`, which there is not.
- **The family is valid** (Lean: `wireData_valid`): in `V ⊎ (T ⊎ B)` each wire meets the
  conditions; the partner rays and the `y`s are at the wires' own sites, so they are
  independent; at most one partner per ray is `gl_partner`.

## C. The last stage and `T ⊎ M`. Verdict: holds (Lean)

- **Only unlinkable rays differ** (Lean: `last_correspondence`), against `∅ ⊎ (T ⊎ M)`, which
  has the positions of `V ⊎ (T ⊎ B)`. At a fused partner of `B` the ray is `M`'s; at a fused
  partner of `T` it is `T`'s ray moved to `r ℓ`; at an unfused ray of `B` it is a test-sign ray
  of `M` left at `r ℓ` (a member-sign ray of `M` is always a fused partner, `M` having at most one
  per site, `chosen_of_member`). The two kinds of moved rays are test-sign rays:
  - in the last stage, no ray of the member sign is left at a relocated site
    (Lean: `last_unlinked`);
  - in `∅ ⊎ (T ⊎ M)`, `T`'s test-sign ray at a site where `M` has no member-sign ray has no
    partner (`psi_unlinked_T`, by `PreTest.free`), and `M`'s test-sign rays have none
    (`psi_unlinked_M`, by Part A's `no_new_links` and `PreTest.free`).
- **Rays that no link uses change no class** (Lean: `linkCorrespondence_of_unlinkable`, through
  #205's `LinkCorrespondence` and `acrossBijection`; `singleClass_iff_of_linkCorrespondence`).
  `∅ ⊎ (T ⊎ M)` is a presentation of `M ⊎ T` (`disjointUnion_comm`,
  `disjointUnion_empty_right`).

## D. Soundness. Verdict: holds (Lean)

- **`wire_glue` without its solving family** (Lean: `wire_glue_fused`): with the frame's
  hypotheses, Part A, `right_links` and coverage, `V ⊎ (T ⊎ B)` is in `𝒰ᵒ` with one class,
  whenever `M ⊎ T` is. Its finiteness and its class come from `M ⊎ T`'s through the bijections.
- **For every `C`** (Lean: `identity_glue_fused`, `identity_osequent_fused`), with Part A
  (`no_new_links`), `right_links` and signed coverage (`ProbeV0Coverage.identity_coverage`), all
  proved before.
- **`Γn`** (Lean: `nested_osequent_fused`).

## Deviations from the plan

1. **No tree argument.** The plan lifted `M ⊎ T`'s unique class through the wires by a tree
   argument for "at least one class". `WireFusion` gives a bijection of classes, so both
   directions come at once; whether `M ⊎ T`'s component is a tree is not used (by hand).
2. **The comparison is with `∅ ⊎ (T ⊎ M)`**, at the positions of `V ⊎ (T ⊎ B)`, then by a
   presentation equivalence with `M ⊎ T`. Besides `T`'s moved rays, `M`'s test-sign rays, left
   at relocated sites in `B`, differ too; both are unlinkable on both sides (Lean, as above).
3. **The iteration is a probe lemma** (`WireData`), generic in the signature and selection; the
   library has the one-wire fusion and its persistence lemmas.

## Open

- The executions' entries, through the fusion (the library proves the classes, not the
  entries).
- `JointlySolved` as a statement about `M ⊎ T` (skeleton orthogonality): unproved, and no longer
  needed for identity soundness.

## Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, identity soundness holds for every MLL formula
  with no joint solvability (`identity_osequent_fused`), by fusing the identity vehicle's wires
  with the library's `WireFusion` (one-to-one correspondence of correct saturated classes for a
  wire fused into the only partner of one of its rays, given the identification) and comparing
  with `M ⊎ T` link for link. `nested_osequent` follows again (`nested_osequent_fused`).
- **Promote.** `WireFusion` is on `proofs/wire-fusion`, CI-clean, for a library PR. In the
  probe, `WireData` (independent wires one after another) and `linkCorrespondence_of_unlinkable`
  are stated for any signature and selection and could follow; the rest uses `𝒰ᵒ`'s notions.
