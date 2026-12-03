import Experiments.CaseTyped.ConstantSplitCensus
import Experiments.CaseTyped.CoproductEtaProofs
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.ExecutionLinkPaths
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.CyclicCovers

/-!
# R_c⁺: the census of the constant and its split under B1.5's execution and `⊥1`, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.ConstantSplitCensus`, after the review of #554 (review 6176184052), items 4 and 5: the
census of #546's constant `x ↦ v : 2 → T` and its ground split against B1.5's own execution, the
library's ray-injective execution of ES2022 Def 2.27, and its observation, ES2022 Def 5.1's `⊥1` as
`TranscendentalSyntax.Orthogonality` states it, and B1.5's contract for the interfaces that see
only the arrow's function. **The six statements, the census's four and the contract's two, are
proved as stated, and none was found false**: #554's hand argument (§4) holds, at every closed
value `v` of every generated type `T`. No statement of `CaseTyped.ConstantSplitCensus`, or of any
other module, is changed here, and every declaration is in the namespace `ConstantSplitCensus`.

**What it proves.**
- *Which rays are linked* (`dual_siteRay_iff_at`, `not_linkedRefs_constEmpty`,
  `not_linkedRefs_splitEmpty`, `linkedRefs_constPoint_iff`, `linkedRefs_splitPoint_iff`): two site
  rays are linked for a selection exactly when it selects both, their signs are opposite, their
  sites agree and their payloads unify, R00's `dual_siteRay_iff` for every selection. Each arrow
  has its `+` rays at the input site and its `−` rays at the output site, so nothing is linked
  against the raw empty test, for any selection; against the closed input point `[−i(inl ⋆)]`, the
  only link is the arrow's first guard with the point, for a selection of the input site's colour
  in both polarities, the split's second guard `inr ⋆` not unifying with `inl ⋆`.
- *The census at the raw empty test* (`emptyTestCensus_holds`): with no link, the classes are the
  stars (`unlinkedCensus`), each the one-vertex class on its star, whose entry is the star
  (`rayInjectiveExecution_single`): one for the constant, two for the split; the three stars are
  distinct entries (`groundStars_distinct`), a variant sending a `+` ray to a `+` ray.
- *Constellations with one link* (`linked_of_oneLink`, `atMostOnePartner_of_oneLink`,
  `dependencyAcyclic_of_oneLink`, `linkReach_of_oneLink`, `linkReach_zero_one`,
  `linkReach_one_zero`, `linksSolved_of_oneLink`): with one link, between `(0, 0)` and `(1, 0)`,
  every ray has at most one partner, the dependency graph is acyclic (`DependencyAcyclic.of_rank`),
  the stars reached from `0` or `1` are `0` and `1`, and one substitution per star solves the link
  when the guard at `(0, 0)` matches the point's `inl ⋆`. So the classes are the components of the
  links (`classes_components_of_linksSolvedBySubstitutions`,
  `singleClass_of_solvedTreeBySubstitutions`).
- *The class of the link and the unmatched branch* (`exists_linkClass`,
  `exists_singleClass_of_isolated`, `ne_of_onStars`): the diagram of the one link, on the stars `0`
  and `1` with one edge, is ray-injective, correct, and saturated, since its one free port, the
  output `−o(v)`, is linked to nothing (`rayInjectiveSaturated_of_not_linkable`); its entry is
  `[−o(v)]`, its free ray being ground (`rayInjectiveExecution_ground_eq`). The one-vertex diagram
  on a star with no link is saturated and correct whatever links the other stars have; its entry is
  that star (`rayInjectiveExecution_of_single`).
- *The census at the closed input point* (`inputPointCensus_holds`): the constant's two stars are
  one component, the class of the link; the split's first star and the point are the same class,
  with the same entry, and its second star, with no link, is the unmatched branch.
- *`⊥1`, `⊥fin` and `⊥R`* (`orthogonalOneCensus_holds`, `finRootsCensus_holds`): from the census.
  One class gives `⊥1` counting classes and on sets of entries; two distinct classes with distinct
  entries rule out both (`not_singleClass_of_two`, `not_singleEntry_of_two`). The classes are
  listed, so finitely many. Every ray is a site ray, coloured, so the star of uncoloured rays is
  empty (`rootRays_eq_nil`), and no entry is (`not_orthogonalRoots_of_entry`).
- *B1.5's contract, as conditionals* (`exists_constSplit_reps`, `not_agreeMultiplicity`,
  `not_contract_of_witnesses`, `inputPointContractFails_holds`, `rawEmptyTestContractFails_holds`):
  the constant and its split are case-defined arrows `2 → T` at the fixed typing, `≃_c` by #546's
  `constantSplitApart`, so with one class and one function (`CaseHom.ofRep_eq_ofRep_iff`); the
  census separates them at each test in `⊥1`, both readings, and in class multiplicity, one class
  against two, which no bijection matches. So an interface that sees only the function gives them
  one value, and the contract fails for every class of tests that contains the test.

**Where `HMGU` enters.** Only where an entry is read: `rayInjectiveExecution` takes it. The classes,
their number, their shapes, saturation and correctness, and `⊥1` and `⊥fin` counting classes take
none. Every statement about entries holds for every `hMGU`.

**Source contract.** The statements are `CaseTyped.ConstantSplitCensus`', from the review of #554
(review 6176184052), items 4 and 5; its source contract is theirs. The library facts used: from the
main library, `unlinkedCensus`, `RayInjectiveCorrectSaturatedDiagram.single`,
`DiagramOver.single_correct`, `rayInjectiveExecution_of_single` and `rayInjectiveExecution_single`
(`TranscendentalSyntax.ExecutionIdempotence`, ll. 173, 166, 106, 246 and 266);
`RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions`,
`RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect`,
`singleClass_of_solvedTreeBySubstitutions` and `DependencyAcyclic.of_rank`
(`TranscendentalSyntax.ExecutionLinkPaths`, ll. 297, 279, 325 and 476);
`rayInjectiveExecution_ground_eq` and `DiagramOver.freeRayValue_eq`
(`TranscendentalSyntax.ExecutionOneVariable`, ll. 429 and 245);
`rayInjectiveSaturated_of_not_linkable` and `portAvailable_of_ray`
(`TranscendentalSyntax.RayInjectiveSaturation`, ll. 930 and 965); `UnorderedAlphaStar.size` and
`IndexBijection.eq_of_fin` (`TranscendentalSyntax.CyclicCovers`, ll. 85 and 80);
`dual_colouredBy_iff` (`TranscendentalSyntax.ProofStructurePerCut`, l. 121);
`RawConstellation.rayRef_disjointUnion`, `RawConstellation.atMostOnePartner_iff_linked` and
`RawConstellation.exists_ray_of_rayRef` (`TranscendentalSyntax.LinearAssociativity`, ll. 939, 886
and 107); `OrthogonalOneClasses.orthogonalOne` and `OrthogonalRoots.orthogonalOne`
(`TranscendentalSyntax.Orthogonality`, ll. 280 and 295); `DiagramOver.rawRayAtAvailablePort`
(`TranscendentalSyntax.Actualisation`, l. 172); and `RawConstellation.ofList_isSome_iff`
(`TranscendentalSyntax.ConstellationLists`, l. 49). From R00: `LocalisedStellar.dual_siteRay_iff`,
`siteRay_inj`, `unifiable_X`, `subst_underlying_siteRay`, `value_of_rayRef` and `oneRay_rayRef`
(`LocalisedStellar.Core`, ll. 539, 491, 514, 527, 731 and 660), and `subst_eq_self_of_ground`
(`LocalisedStellar.TestFrames`, l. 112). From R_c⁺: `twoRayStar_rayRef` and `twoRayStar_isSome`
(`CaseTyped.HubChains`, ll. 1204 and 1232), `rayRef_groundSplit` and `occurs_groundSplit`
(`CaseTyped.Realisation`, ll. 191 and 184), `inlTerm_ne_inrTerm` (`CaseTyped.Exactness`,
l. 1237), `ground_of_isValue` (`CaseTyped.Grounding`, l. 561) and `InTWith.plainTerm`
(`CaseTyped.Sorts`, l. 410). For the contract: #546's `CoproductEta.constantSplitApart_holds`
(`CaseTyped.CoproductEtaProofs`, l. 889) and `CaseHom.ofRep_eq_ofRep_iff`
(`CaseTyped.ArrowCategory`, l. 833).

**What is not claimed.**
- Anything beyond the statements proved, which are about these two arrows, these two tests and
  the selections named. That either test is in B1.5's admissible class is not claimed: the
  contract's statements are conditionals on it.
- That finiteness fails, or that every possible typed observation fails: only `⊥1`, in both
  readings, and class multiplicity fail the contract here, for the interfaces that see only the
  arrow's function. The raw empty test is not necessarily a complete typed test.
- That `⊥fin` fails: it holds for both arrows at both tests. That `⊥R` separates them: it fails
  for both.
- A new interface, a universal property at the finer observation, a closure of C3 or of B1.5,
  anything about HoTT, dependent or identity types, or anything at N.

**Choices made here.**
- *The classes are counted by the components of the links* (#58's `ExecutionLinkPaths`), and the
  classes named in the statements are built directly, the link's diagram on two vertices and the
  one-vertex diagrams; the count then says that they are all.
- *The entries of the link's class are read off its ground free ray*
  (`rayInjectiveExecution_ground_eq`), with no principal solution constructed.
- *Saturation is the absence of a linkable free port* (#185's criterion,
  `rayInjectiveSaturated_of_not_linkable`), not an embedding argument.
- *`⊥R` is refuted on sets of entries*, which refutes it counting classes too, through
  `OrthogonalRootsClasses.orthogonalRoots`.

**Choice.** The class carrier depends on `Classical.choice`, through the library's correctness
(`SourceDiagram.correct2022`), and so do the entries (`rayInjectiveExecution`), `unlinkedCensus`
and #498's `CaseHom.toFun`. Of the 41 public declarations here, 18 use it: the six `_holds`
theorems; `onStars_of_single`, `eq_single_of_unlinked`, `single_ne_single`,
`exists_singleClass_of_isolated`, `ne_of_onStars`, `exists_linkClass`, `not_singleClass_of_two`,
`not_orthogonalRoots_of_entry` and `not_agreeMultiplicity`, through the carrier or the entries;
`not_contract_of_witnesses` and `exists_constSplit_reps`, through `CaseHom.toFun` and #546's
separation; and `rootRays_eq_nil`, through `simp`'s lemmas on lists. The other 23 rest on `propext`
and `Quot.sound` at most: the links, the stars, the one-link lemmas, `not_singleEntry_of_two` and
`mem_starRays`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`emptyTestCensus_holds`, `inputPointCensus_holds`, `orthogonalOneCensus_holds` and
`finRootsCensus_holds`, and `inputPointContractFails_holds` and `rawEmptyTestContractFails_holds`,
with their statements' items and given ids (G1.eqc, given S0.* and L.hMGU).
Support, proved: `dual_siteRay_iff_at`, `not_dual_sameSign`, `not_dual_of_site_ne`,
`not_dual_of_ground_ne`, `not_linkedRefs_constEmpty`, `not_linkedRefs_splitEmpty`,
`linkedRefs_constPoint_iff`, `linkedRefs_splitPoint_iff`, `linked_of_oneLink`,
`atMostOnePartner_of_oneLink`, `dependencyAcyclic_of_oneLink`, `linkReach_of_oneLink`,
`linkReach_zero_one`, `linkReach_one_zero` and `linksSolved_of_oneLink` (S0.duality);
`genValues_two` (S0.pres); `rayRef_splitArrow`, `listStar_eq_groundStar`, `groundStar_ne`,
`groundStars_distinct`, `outputStar_ne_groundStar`, `onStars_of_single`, `eq_single_of_unlinked`,
`single_ne_single`, `exists_singleClass_of_isolated`, `ne_of_onStars`, `exists_linkClass`,
`not_singleClass_of_two`, `not_singleEntry_of_two`, `mem_starRays`, `rootRays_eq_nil` and
`not_orthogonalRoots_of_entry` (S0.exec); `not_agreeMultiplicity`, `not_contract_of_witnesses` and
`exists_constSplit_reps` (S0.interface). The private helpers have no rows.

**Imports.** `CaseTyped.ConstantSplitCensus`, for the statements; through it the regime's
definitions and `TranscendentalSyntax.Orthogonality`. `TranscendentalSyntax.ExecutionIdempotence`,
`TranscendentalSyntax.ExecutionLinkPaths`, `TranscendentalSyntax.ExecutionOneVariable`,
`TranscendentalSyntax.RayInjectiveSaturation` and `TranscendentalSyntax.CyclicCovers`, for the
execution's facts above. `CaseTyped.CoproductEtaProofs`, for #546's `constantSplitApart_holds`. No
calibration module, and no module of #554.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ConstantSplitCensus

/-! ## Links between site rays, for any selection -/

/-- **Two site rays are linked for a selection exactly when it selects both, their signs are
opposite, their sites agree and their payloads unify** (support; ledger S0.duality): R00's
`dual_siteRay_iff`, which is at `selectStable`, for every selection `A`. No choice. -/
theorem dual_siteRay_iff_at {A : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) :
    Dual A (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b' ℓ' s) ↔
      A b ℓ.colour ∧ A b' ℓ'.colour ∧ b = !b' ∧ ℓ = ℓ' ∧ LocalisedStellar.Unifiable t s := by
  have hA := dual_colouredBy_iff (A := A) (hf := ℓ.colour_colourable)
    (hg := ℓ'.colour_colourable) (b := b) (b' := b') ht hs
  have hS := dual_colouredBy_iff (A := selectStable) (hf := ℓ.colour_colourable)
    (hg := ℓ'.colour_colourable) (b := b) (b' := b') ht hs
  have hU := LocalisedStellar.dual_siteRay_iff (b := b) (b' := b') (ℓ := ℓ) (ℓ' := ℓ') ht hs
  unfold LocalisedStellar.siteRay at hU ⊢
  rw [hA]
  constructor
  · rintro ⟨h1, h2, hr⟩
    exact ⟨h1, h2, hU.mp (hS.mpr ⟨⟨ℓ, rfl⟩, ⟨ℓ', rfl⟩, hr⟩)⟩
  · rintro ⟨h1, h2, hb⟩
    exact ⟨h1, h2, (hS.mp (hU.mpr hb)).2.2⟩

/-- **Site rays of one sign are not linked** (support; ledger S0.duality). No choice. -/
theorem not_dual_sameSign {A : Bool → Nat → Prop} {b : Bool} {ℓ ℓ' : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) :
    ¬ Dual A (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b ℓ' s) := fun h => by
  have hb := ((dual_siteRay_iff_at ht hs).mp h).2.2.1
  cases b <;> exact absurd hb (by decide)

/-- **Site rays at two sites are not linked** (support; ledger S0.duality). No choice. -/
theorem not_dual_of_site_ne {A : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) (hne : ℓ ≠ ℓ') :
    ¬ Dual A (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b' ℓ' s) := fun h =>
  hne ((dual_siteRay_iff_at ht hs).mp h).2.2.2.1

/-- **Site rays with two distinct closed payloads are not linked** (support; ledger S0.duality):
closed terms unify only when they are equal. No choice. -/
theorem not_dual_of_ground_ne {A : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) (hgt : Term.Ground t)
    (hgs : Term.Ground s) (hne : t ≠ s) :
    ¬ Dual A (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b' ℓ' s) := fun h => by
  obtain ⟨α, β, e⟩ := ((dual_siteRay_iff_at ht hs).mp h).2.2.2.2
  rw [LocalisedStellar.subst_eq_self_of_ground hgt, LocalisedStellar.subst_eq_self_of_ground hgs]
    at e
  exact hne e

/-! ## The payloads -/

private theorem plainTerm_X : PlainTerm X := .var 0

private theorem plainTerm_inl : PlainTerm (inlTerm unitTerm) :=
  InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) (τ := Fixtures.two) (.inl .unit)

private theorem plainTerm_inr : PlainTerm (inrTerm unitTerm) :=
  InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) (τ := Fixtures.two) (.inr .unit)

private theorem ground_inl : Term.Ground (inlTerm unitTerm) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)

private theorem ground_inr : Term.Ground (inrTerm unitTerm) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inr .unit)

/-! ## The rays of the four unions -/

section Rays

variable {v : Term signature}

/-- **The values of `2`, listed** (support; ledger S0.pres): `inl ⋆`, then `inr ⋆`. No choice. -/
theorem genValues_two : genValues Fixtures.two = [inlTerm unitTerm, inrTerm unitTerm] := rfl

/-- **The rays of the split** (support; ledger S0.exec): at `0`, `+i(inl ⋆)` and `−o(v)`; at `1`,
`+i(inr ⋆)` and `−o(v)`. No choice. -/
theorem rayRef_splitArrow {k p : Nat} {x : Term signature}
    (h : (splitArrow v).rayRef k p = some x) :
    (k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm)) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v))) ∨
    (k = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v))) := by
  obtain ⟨c, hc, hx⟩ := rayRef_groundSplit.mp h
  rw [genValues_two] at hc
  match k, hc with
  | 0, hc =>
      cases hc
      exact .inl ⟨rfl, hx⟩
  | 1, hc =>
      cases hc
      exact .inr ⟨rfl, hx⟩
  | n + 2, hc => simp at hc

/-- **The rays of the empty test**: none (a private helper). -/
private theorem rayRef_emptyTest {k p : Nat} {x : Term signature}
    (h : emptyTest.rayRef k p = some x) :
    False := by
  simp [RawConstellation.rayRef, emptyTest, emptyConstellation] at h

/-- **The rays of `x ↦ v` against the raw empty test** (a private helper): the constant's `+i(x)` at
`(0, 0)` and `−o(v)` at `(0, 1)`. -/
private theorem rayRef_constEmpty {k p : Nat} {x : Term signature}
    (h : ((CoproductContexts.constArrow v).disjointUnion emptyTest).rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    obtain ⟨h0, hx⟩ := twoRayStar_rayRef h
    exact ⟨by omega, hx⟩
  · rw [ite_eq_right hk] at h
    exact (rayRef_emptyTest h).elim

/-- **The rays of the split against the raw empty test** (a private helper): `+i(inl ⋆)` and `−o(v)`
at `0`, `+i(inr ⋆)` and `−o(v)` at `2`. -/
private theorem rayRef_splitEmpty {k p : Nat} {x : Term signature}
    (h : ((splitArrow v).disjointUnion emptyTest).rayRef k p = some x) :
    (k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm)) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v))) ∨
    (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v))) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    rcases rayRef_splitArrow h with ⟨h0, hx⟩ | ⟨h1, hx⟩
    · exact .inl ⟨by omega, hx⟩
    · exact .inr ⟨by omega, hx⟩
  · rw [ite_eq_right hk] at h
    exact (rayRef_emptyTest h).elim

/-- **The rays of `x ↦ v` against the closed input point** (a private helper): the constant's
`+i(x)` at `(0, 0)` and `−o(v)` at `(0, 1)`, and the point's `−i(inl ⋆)` at `(1, 0)`. -/
private theorem rayRef_constPoint {k p : Nat} {x : Term signature}
    (h : ((CoproductContexts.constArrow v).disjointUnion inputPoint).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
    (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) ∨
    (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    obtain ⟨h0, hx | hx⟩ := twoRayStar_rayRef h
    · exact .inl ⟨by omega, hx⟩
    · exact .inr (.inl ⟨by omega, hx⟩)
  · rw [ite_eq_right hk] at h
    obtain ⟨h0, hp, hx⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr (.inr ⟨by omega, hp, hx⟩)

/-- **The rays of the split against the closed input point** (a private helper): `+i(inl ⋆)` and
`−o(v)` at `0`, the point's `−i(inl ⋆)` at `(1, 0)`, and `+i(inr ⋆)` and `−o(v)` at `2`. -/
private theorem rayRef_splitPoint {k p : Nat} {x : Term signature}
    (h : ((splitArrow v).disjointUnion inputPoint).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm)) ∨
    (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) ∨
    (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) ∨
    (k = 2 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)) ∨
    (k = 2 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    rcases rayRef_splitArrow h with ⟨h0, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩ | ⟨h1, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩
    · exact .inl ⟨by omega, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
    · exact .inr (.inr (.inr (.inl ⟨by omega, hp, hx⟩)))
    · exact .inr (.inr (.inr (.inr ⟨by omega, hp, hx⟩)))
  · rw [ite_eq_right hk] at h
    obtain ⟨h0, hp, hx⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr (.inr (.inl ⟨by omega, hp, hx⟩))

end Rays

/-! ## Which rays are linked -/

section Links

variable {A : Bool → Nat → Prop} {v : Term signature}

/-- **The arrow's guard and the point are linked** (a private helper), when the selection matches
the input point and the guard unifies with `inl ⋆`. -/
private theorem dual_guard_point (hA : MatchesInput A) {t : Term signature} (ht : PlainTerm t)
    (hu : LocalisedStellar.Unifiable t (inlTerm unitTerm)) :
    Dual A (LocalisedStellar.siteRay true (rootSite 0) t)
      (LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) :=
  (dual_siteRay_iff_at ht plainTerm_inl).mpr ⟨hA.1, hA.2, rfl, rfl, hu⟩

/-- **Nothing is linked in `x ↦ v ⊎ ∅`, for any selection** (support; ledger S0.duality): its
`+` ray is at the input site and its `−` ray at the output site. No choice. -/
theorem not_linkedRefs_constEmpty (hv : PlainTerm v) (a b : Nat × Nat) :
    ¬ ((CoproductContexts.constArrow v).disjointUnion emptyTest).LinkedRefs A a b := by
  rintro ⟨x, y, hx, hy, hd⟩
  have p0 := plainTerm_X
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  have s10 : rootSite 1 ≠ rootSite 0 := by decide
  rcases rayRef_constEmpty hx with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    rcases rayRef_constEmpty hy with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    first
      | exact not_dual_sameSign (by assumption) (by assumption) hd
      | exact not_dual_of_site_ne (by assumption) (by assumption) (by assumption) hd

/-- **Nothing is linked in the split `⊎ ∅`, for any selection** (support; ledger S0.duality): its
`+` rays are at the input site and its `−` rays at the output site. No choice. -/
theorem not_linkedRefs_splitEmpty (hv : PlainTerm v) (a b : Nat × Nat) :
    ¬ ((splitArrow v).disjointUnion emptyTest).LinkedRefs A a b := by
  rintro ⟨x, y, hx, hy, hd⟩
  have p1 := plainTerm_inl
  have p2 := plainTerm_inr
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  have s10 : rootSite 1 ≠ rootSite 0 := by decide
  rcases rayRef_splitEmpty hx with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    rcases rayRef_splitEmpty hy with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    first
      | exact not_dual_sameSign (by assumption) (by assumption) hd
      | exact not_dual_of_site_ne (by assumption) (by assumption) (by assumption) hd

/-- **In `x ↦ v ⊎ [−i(inl ⋆)]`, the constant's guard and the point are linked, and nothing else**
(support; ledger S0.duality), for a selection that matches the input point. No choice. -/
theorem linkedRefs_constPoint_iff (hA : MatchesInput A) (hv : PlainTerm v) (a b : Nat × Nat) :
    ((CoproductContexts.constArrow v).disjointUnion inputPoint).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
  have hd0 := dual_guard_point hA plainTerm_X (LocalisedStellar.unifiable_X _)
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k, p⟩ := a
    obtain ⟨j, q⟩ := b
    have p0 := plainTerm_X
    have p1 := plainTerm_inl
    have s01 : rootSite 0 ≠ rootSite 1 := by decide
    have s10 : rootSite 1 ≠ rootSite 0 := by decide
    rcases rayRef_constPoint hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases rayRef_constPoint hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨rfl, rfl⟩
        | exact absurd hd (not_dual_sameSign (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_site_ne (by assumption) (by assumption) (by assumption))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, _, rfl, rfl, hd0⟩
    · exact ⟨_, _, rfl, rfl, hd0.symm⟩

/-- **In the split `⊎ [−i(inl ⋆)]`, its first guard and the point are linked, and nothing else**
(support; ledger S0.duality), for a selection that matches the input point: the second guard,
`inr ⋆`, does not unify with `inl ⋆`. No choice. -/
theorem linkedRefs_splitPoint_iff (hA : MatchesInput A) (hv : PlainTerm v) (a b : Nat × Nat) :
    ((splitArrow v).disjointUnion inputPoint).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
  have hd0 := dual_guard_point hA plainTerm_inl ⟨fun x => .var x, fun x => .var x, rfl⟩
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k, p⟩ := a
    obtain ⟨j, q⟩ := b
    have p1 := plainTerm_inl
    have p2 := plainTerm_inr
    have s01 : rootSite 0 ≠ rootSite 1 := by decide
    have s10 : rootSite 1 ≠ rootSite 0 := by decide
    have g12 : inlTerm unitTerm ≠ inrTerm unitTerm := inlTerm_ne_inrTerm
    have g21 : inrTerm unitTerm ≠ inlTerm unitTerm := fun h => inlTerm_ne_inrTerm h.symm
    have gl := ground_inl
    have gr := ground_inr
    rcases rayRef_splitPoint hx with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases rayRef_splitPoint hy with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨rfl, rfl⟩
        | exact absurd hd (not_dual_sameSign (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_site_ne (by assumption) (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_ground_ne (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, _, rfl, rfl, hd0⟩
    · exact ⟨_, _, rfl, rfl, hd0.symm⟩

end Links

/-! ## The stars and their entries -/

section Stars

variable {v : Term signature}

/-- **The constant's star is `[+i(x), −o(v)]`, DT's star at the generic guard** (support; ledger
S0.exec): its presentation as a list is `groundStar X v`. No choice. -/
theorem listStar_eq_groundStar (t : Term signature) :
    listStar [LocalisedStellar.siteRay true (rootSite 0) t,
      LocalisedStellar.siteRay false (rootSite 1) v] = groundStar t v :=
  congrArg (Sigma.mk 2) (funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl)

/-- **Two of DT's stars with guards that no renaming identifies are distinct entries** (support;
ledger S0.exec): a variant of `[+i(t), −o(v)]` sends its `+` ray to a `+` ray, so it renames `t`
to the other guard. No choice. -/
theorem groundStar_ne {t t' : Term signature} (hne : ∀ ρ : Nat → Nat, Term.rename ρ t ≠ t') :
    (Quotient.mk _ (groundStar t v) : UnorderedAlphaStar signature) ≠
      Quotient.mk _ (groundStar t' v) := fun h => by
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ ⟨0, Nat.zero_lt_two⟩
  change LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward t) =
    (if (π.forward ⟨0, Nat.zero_lt_two⟩).val = 0 then LocalisedStellar.siteRay true (rootSite 0) t'
      else LocalisedStellar.siteRay false (rootSite 1) v) at h0
  split at h0
  · exact hne _ (LocalisedStellar.siteRay_inj h0).2.2
  · exact absurd (LocalisedStellar.siteRay_inj h0).1 (by decide)

/-- **The constant's guard is no renaming of a closed value** (a private helper). -/
private theorem rename_X_ne {u : Term signature} (hu : Term.Ground u) (ρ : Nat → Nat) :
    Term.rename ρ X ≠ u := fun h => by
  rw [← h] at hu
  exact hu

/-- **A closed term renames to itself**, so to no other term (a private helper). -/
private theorem rename_ground_ne {u u' : Term signature} (hu : Term.Ground u) (hne : u ≠ u')
    (ρ : Nat → Nat) : Term.rename ρ u ≠ u' := by
  rw [Term.rename_eq_self fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp hu x)]
  exact hne

/-- **The three stars of the census at the raw empty test are distinct entries** (support;
ledger S0.exec): `[+i(x), −o(v)]`, `[+i(inl ⋆), −o(v)]` and `[+i(inr ⋆), −o(v)]`. No choice. -/
theorem groundStars_distinct :
    (Quotient.mk _ (groundStar X v) : UnorderedAlphaStar signature) ≠
        Quotient.mk _ (groundStar (inlTerm unitTerm) v) ∧
      (Quotient.mk _ (groundStar X v) : UnorderedAlphaStar signature) ≠
        Quotient.mk _ (groundStar (inrTerm unitTerm) v) ∧
      (Quotient.mk _ (groundStar (inlTerm unitTerm) v) : UnorderedAlphaStar signature) ≠
        Quotient.mk _ (groundStar (inrTerm unitTerm) v) :=
  ⟨groundStar_ne (rename_X_ne ground_inl), groundStar_ne (rename_X_ne ground_inr),
    groundStar_ne (rename_ground_ne ground_inl inlTerm_ne_inrTerm)⟩

/-- **The output ray alone and the unmatched branch are distinct entries** (support; ledger
S0.exec): one ray against two (`UnorderedAlphaStar.size`). No choice. -/
theorem outputStar_ne_groundStar (t : Term signature) :
    (Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v)) :
        UnorderedAlphaStar signature) ≠ Quotient.mk _ (groundStar t v) := fun h => by
  have h' := congrArg UnorderedAlphaStar.size h
  change 1 = 2 at h'
  omega

/-- **The star at `0` of `x ↦ v ⊎ ∅` is the constant's** (a private helper). -/
private theorem starAt_constEmpty
    (h : (((CoproductContexts.constArrow v).disjointUnion emptyTest) 0).isSome) :
    ((CoproductContexts.constArrow v).disjointUnion emptyTest).starAt ⟨0, h⟩ =
      groundStar X v :=
  (Option.get_of_eq_some _
    (show ((CoproductContexts.constArrow v).disjointUnion emptyTest) 0 = _ by rfl)).trans
    (listStar_eq_groundStar (v := v) X)

/-- **The star at `0` of the split `⊎ X` is `[+i(inl ⋆), −o(v)]`**, whatever the test `X` (a private
helper). -/
private theorem starAt_splitZero {X' : RawConstellation signature}
    (h : (((splitArrow v).disjointUnion X') 0).isSome) :
    ((splitArrow v).disjointUnion X').starAt ⟨0, h⟩ = groundStar (inlTerm unitTerm) v :=
  Option.get_of_eq_some _ (show ((splitArrow v).disjointUnion X') 0 = _ by rfl)

/-- **The star at `2` of the split `⊎ X` is `[+i(inr ⋆), −o(v)]`**, whatever the test `X` (a private
helper). -/
private theorem starAt_splitTwo {X' : RawConstellation signature}
    (h : (((splitArrow v).disjointUnion X') 2).isSome) :
    ((splitArrow v).disjointUnion X').starAt ⟨2, h⟩ = groundStar (inrTerm unitTerm) v :=
  Option.get_of_eq_some _ (show ((splitArrow v).disjointUnion X') 2 = _ by rfl)

end Stars

/-! ## The one-vertex classes -/

section Single

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- **A class of the one-vertex diagram on `o` is on the star `o`, with no edge** (support; ledger
S0.exec). Choice: through the class carrier, the library's `SourceDiagram.correct2022`. -/
theorem onStars_of_single {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
    {o : R.Occurrence} (hd : sourceDiagramOf (DiagramOver.single A o) = d.val.val) :
    OnStars d [o.val] 0 :=
  ⟨DiagramOver.single A o, hd, rfl, rfl, fun k => match k with | ⟨0, _⟩ => rfl⟩

/-- **With no link, the classes are the occurrences, listed** (support; ledger S0.exec): the class
of every occurrence is the one-vertex class on it (`unlinkedCensus`). Choice: through
`unlinkedCensus`. -/
theorem eq_single_of_unlinked (hR : DependencyEdge R A → False)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∃ o : R.Occurrence, d = RayInjectiveCorrectSaturatedDiagram.single hR o :=
  ⟨(unlinkedCensus hR).forward d, ((unlinkedCensus hR).leftInv d).symm⟩

/-- **Distinct occurrences give distinct one-vertex classes** (support; ledger S0.exec). Choice:
through `unlinkedCensus`. -/
theorem single_ne_single (hR : DependencyEdge R A → False) {o o' : R.Occurrence}
    (hne : o.val ≠ o'.val) :
    RayInjectiveCorrectSaturatedDiagram.single hR o ≠
      RayInjectiveCorrectSaturatedDiagram.single hR o' := fun h => by
  have e : ∀ o'' : R.Occurrence, (unlinkedCensus hR).forward
      (RayInjectiveCorrectSaturatedDiagram.single hR o'') = o'' :=
    (unlinkedCensus hR).rightInv
  have h' := congrArg (unlinkedCensus hR).forward h
  rw [e, e] at h'
  exact hne (congrArg Subtype.val h')

end Single

/-! ## The census at the raw empty test -/

section Empty

variable {A : Bool → Nat → Prop} {v : Term signature}

/-- **No dependency edge in `x ↦ v ⊎ ∅`** (a private helper). -/
private theorem noEdge_constEmpty (hv : PlainTerm v) :
    DependencyEdge ((CoproductContexts.constArrow v).disjointUnion emptyTest) A → False :=
  fun d => not_linkedRefs_constEmpty hv (d.source, d.left.index.val)
    (d.target, d.right.index.val) ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.dual⟩

/-- **No dependency edge in the split `⊎ ∅`** (a private helper). -/
private theorem noEdge_splitEmpty (hv : PlainTerm v) :
    DependencyEdge ((splitArrow v).disjointUnion emptyTest) A → False :=
  fun d => not_linkedRefs_splitEmpty hv (d.source, d.left.index.val)
    (d.target, d.right.index.val) ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.dual⟩

/-- **The one star of `x ↦ v ⊎ ∅` is at `0`** (a private helper). -/
private theorem eq_zero_of_constEmpty {i : Nat}
    (h : (((CoproductContexts.constArrow v).disjointUnion emptyTest) i).isSome) : i = 0 := by
  unfold RawConstellation.disjointUnion at h
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at h
    have := twoRayStar_isSome h
    omega
  · rw [ite_eq_right hi] at h
    simp [emptyTest, emptyConstellation] at h

/-- **The two stars of the split `⊎ ∅` are at `0` and `2`** (a private helper). -/
private theorem eq_zero_or_two_of_splitEmpty {i : Nat}
    (h : (((splitArrow v).disjointUnion emptyTest) i).isSome) : i = 0 ∨ i = 2 := by
  unfold RawConstellation.disjointUnion at h
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at h
    have := occurs_groundSplit.mp h
    rw [genValues_two] at this
    change i / 2 < 2 at this
    omega
  · rw [ite_eq_right hi] at h
    simp [emptyTest, emptyConstellation] at h

/-- **The census at the raw empty test, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU;
the statement `emptyTestCensus`): no link, for any selection (`not_linkedRefs_constEmpty`,
`not_linkedRefs_splitEmpty`), so the classes are the stars (`unlinkedCensus`): one for the constant
and two for the split, each the one-vertex class on its star, whose entry is the star
(`rayInjectiveExecution_single`); the three stars are distinct (`groundStars_distinct`). -/
theorem emptyTestCensus_holds : emptyTestCensus := by
  intro T v hv A
  have pv : PlainTerm v := InTWith.plainTerm hv
  have hC := noEdge_constEmpty (A := A) pv
  have hS := noEdge_splitEmpty (A := A) pv
  let o₀ : ((CoproductContexts.constArrow v).disjointUnion emptyTest).Occurrence := ⟨0, rfl⟩
  let s₀ : ((splitArrow v).disjointUnion emptyTest).Occurrence := ⟨0, rfl⟩
  let s₂ : ((splitArrow v).disjointUnion emptyTest).Occurrence := ⟨2, rfl⟩
  have hc : ∀ d : Classes A (CoproductContexts.constArrow v) emptyTest,
      d = RayInjectiveCorrectSaturatedDiagram.single hC o₀ := fun d => by
    obtain ⟨o, rfl⟩ := eq_single_of_unlinked hC d
    obtain rfl : o = o₀ := Subtype.ext (eq_zero_of_constEmpty o.property)
    rfl
  have hs : ∀ d : Classes A (splitArrow v) emptyTest,
      d = RayInjectiveCorrectSaturatedDiagram.single hS s₀ ∨
        d = RayInjectiveCorrectSaturatedDiagram.single hS s₂ := fun d => by
    obtain ⟨o, rfl⟩ := eq_single_of_unlinked hS d
    rcases eq_zero_or_two_of_splitEmpty o.property with h | h
    · exact .inl (congrArg _ (Subtype.ext h))
    · exact .inr (congrArg _ (Subtype.ext h))
  have ec : ∀ hMGU : HMGU, rayInjectiveExecution hMGU
      (RayInjectiveCorrectSaturatedDiagram.single hC o₀) = Quotient.mk _ (groundStar X v) :=
    fun hMGU => (rayInjectiveExecution_single hMGU hC o₀).trans
      (congrArg _ (starAt_constEmpty o₀.property))
  have es₀ : ∀ hMGU : HMGU, rayInjectiveExecution hMGU
      (RayInjectiveCorrectSaturatedDiagram.single hS s₀) =
        Quotient.mk _ (groundStar (inlTerm unitTerm) v) :=
    fun hMGU => (rayInjectiveExecution_single hMGU hS s₀).trans
      (congrArg _ (starAt_splitZero s₀.property))
  have es₂ : ∀ hMGU : HMGU, rayInjectiveExecution hMGU
      (RayInjectiveCorrectSaturatedDiagram.single hS s₂) =
        Quotient.mk _ (groundStar (inrTerm unitTerm) v) :=
    fun hMGU => (rayInjectiveExecution_single hMGU hS s₂).trans
      (congrArg _ (starAt_splitTwo s₂.property))
  refine ⟨not_linkedRefs_constEmpty pv, not_linkedRefs_splitEmpty pv,
    ⟨_, hc, onStars_of_single (o := o₀) rfl, ec⟩,
    ⟨_, _, single_ne_single hS (show (0 : Nat) ≠ 2 by decide), hs,
      onStars_of_single (o := s₀) rfl, onStars_of_single (o := s₂) rfl,
      fun hMGU => ⟨es₀ hMGU, es₂ hMGU⟩⟩, fun hMGU => ⟨fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩,
    groundStars_distinct⟩
  · rintro ⟨d, rfl⟩
    rw [hc d]
    exact ec hMGU
  · rintro rfl
    exact ⟨_, ec hMGU⟩
  · rintro ⟨d, rfl⟩
    rcases hs d with rfl | rfl
    · exact .inl (es₀ hMGU)
    · exact .inr (es₂ hMGU)
  · rintro (rfl | rfl)
    · exact ⟨_, es₀ hMGU⟩
    · exact ⟨_, es₂ hMGU⟩

end Empty

/-! ## Constellations with one link

A constellation whose only link joins the references `(0, 0)` and `(1, 0)`, as both unions with the
closed input point are (`linkedRefs_constPoint_iff`, `linkedRefs_splitPoint_iff`). -/

section OneLink

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- **With one link, between `(0, 0)` and `(1, 0)`, only the stars `0` and `1` are linked**
(support; ledger S0.duality). No choice. -/
theorem linked_of_oneLink
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)))
    {i j : Nat} (h : R.Linked A i j) : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  obtain ⟨r, s, hd⟩ := h
  rcases (hL (i, r.index.val) (j, s.index.val)).mp ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · exact .inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩

/-- **With one link, every ray has at most one partner** (support; ledger S0.duality). No
choice. -/
theorem atMostOnePartner_of_oneLink
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) :
    R.AtMostOnePartner A :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hab hac => by
    rcases (hL a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (hL _ c).mp hac with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rfl
    · exact absurd (congrArg Prod.fst h) (by decide)
    · exact absurd (congrArg Prod.fst h) (by decide)
    · rfl

/-- **With one link, the dependency graph is acyclic** (support; ledger S0.duality): by the rank
`1` at the star `1` and `0` elsewhere (`DependencyAcyclic.of_rank`). No choice. -/
theorem dependencyAcyclic_of_oneLink
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) :
    DependencyAcyclic R A := by
  refine DependencyAcyclic.of_rank (atMostOnePartner_of_oneLink hL)
    (fun k => if k = 1 then 1 else 0) (fun i p j q h => ?_)
    (fun i p q j p' k q' h h' _ _ => ?_)
  · rcases (hL _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]
      exact .inl rfl
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]
      exact .inr rfl
  · have hp : p = 0 := by
      rcases (hL _ _).mp h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact (Prod.mk.inj h1).2
    have hq : q = 0 := by
      rcases (hL _ _).mp h' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact (Prod.mk.inj h1).2
    rw [hp, hq]

/-- **With one link, the stars reached from `0` or `1` are `0` and `1`** (support; ledger
S0.duality). No choice. -/
theorem linkReach_of_oneLink
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)))
    {o j : Nat} (h : R.LinkReach A o j) (ho : o = 0 ∨ o = 1) : j = 0 ∨ j = 1 := by
  induction h with
  | refl => exact ho
  | tail _ hl _ =>
      rcases linked_of_oneLink hL hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr rfl
      · exact .inl rfl

/-- **With one link, the star `0` reaches the star `1`** (support; ledger S0.duality). No
choice. -/
theorem linkReach_zero_one
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) :
    R.LinkReach A 0 1 := by
  obtain ⟨x, y, hx, hy, hd⟩ := (hL (0, 0) (1, 0)).mpr (.inl ⟨rfl, rfl⟩)
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact .tail .refl ⟨r, s, hd⟩

/-- **With one link, the star `1` reaches the star `0`** (support; ledger S0.duality). No
choice. -/
theorem linkReach_one_zero
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) :
    R.LinkReach A 1 0 := by
  obtain ⟨x, y, hx, hy, hd⟩ := (hL (1, 0) (0, 0)).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact .tail .refl ⟨r, s, hd⟩

/-- **With one link, between a guard `+i(g)` at `(0, 0)` and the point `−i(inl ⋆)` at `(1, 0)`, one
substitution per star solves it** (support; ledger S0.duality): `θ₀` at the star `0`, sending `g`
to `inl ⋆`, and the variables themselves elsewhere. No choice. -/
theorem linksSolved_of_oneLink {g : Term signature} (hg : PlainTerm g)
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)))
    (hr0 : R.rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0) g))
    (hr1 : R.rayRef 1 0 = some (LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)))
    {θ₀ : Nat → Term signature} (hθ : Term.subst θ₀ g = inlTerm unitTerm) :
    R.LinksSolvedBySubstitutions A (fun i => if i = 0 then θ₀ else Term.var) := by
  have key : Term.subst θ₀ (Term.underlying (LocalisedStellar.siteRay true (rootSite 0) g)) =
      Term.subst Term.var
        (Term.underlying (LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm))) := by
    rw [LocalisedStellar.subst_underlying_siteRay _ _ _ hg,
      LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_inl, hθ,
      LocalisedStellar.subst_eq_self_of_ground ground_inl]
  intro i j s s' hd
  rcases (hL (i, s.index.val) (j, s'.index.val)).mp ⟨_, _, s.rayRef_eq, s'.rayRef_eq, hd⟩
    with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : i = 0 := congrArg Prod.fst h1
    obtain rfl : j = 1 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 hr0, LocalisedStellar.value_of_rayRef s' h2 hr1]
    exact key
  · obtain rfl : i = 1 := congrArg Prod.fst h1
    obtain rfl : j = 0 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 hr1, LocalisedStellar.value_of_rayRef s' h2 hr0]
    exact key.symm

/-- **The one-vertex diagram on a star with no link is saturated and correct**, whatever links the
other stars have (support; ledger S0.exec): no port of it is linkable
(`rayInjectiveSaturated_of_not_linkable`), and it has no equation. Choice: through the class
carrier, the library's `SourceDiagram.correct2022`. -/
theorem exists_singleClass_of_isolated (o : R.Occurrence)
    (hiso : ∀ a b, R.LinkedRefs A a b → a.1 ≠ o.val ∧ b.1 ≠ o.val) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
      sourceDiagramOf (DiagramOver.single A o) = c.val.val := by
  have hsat : RayInjectiveSaturated (⟨sourceDiagramOf (DiagramOver.single A o),
      DiagramOver.single_rayInjective o⟩ : RayInjectiveDiagram (quotientOfRaw R) A) := by
    refine rayInjectiveSaturated_of_not_linkable _ _ fun p _ hl => ?_
    obtain ⟨out, d, hd1, -⟩ := hl
    have hl' : R.LinkedRefs A (d.source, d.left.index.val) (d.target, d.right.index.val) :=
      ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.dual⟩
    have h := hiso _ _ hl'
    cases out
    · exact h.2 hd1
    · exact h.1 hd1
  exact ⟨⟨_, hsat, DiagramOver.single_correct o⟩, rfl⟩

/-- **Two classes on lists of stars of different lengths are distinct** (support; ledger S0.exec):
isomorphic representatives have as many vertices. Choice: through the class carrier. -/
theorem ne_of_onStars {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
    {l l' : List Nat} {e e' : Nat} (h : OnStars d l e) (h' : OnStars d' l' e')
    (hne : l.length ≠ l'.length) : d ≠ d' := by
  rintro rfl
  obtain ⟨δ, hδ, hv, -, -⟩ := h
  obtain ⟨δ', hδ', hv', -, -⟩ := h'
  obtain ⟨iso⟩ := Quotient.exact (hδ.trans hδ'.symm)
  exact hne (hv.symm.trans ((IndexBijection.eq_of_fin iso.vertex).trans hv'))

end OneLink

/-! ## The class of the link -/

section LinkClass

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- The graph with two vertices and one edge, from the first to the second. -/
private abbrev twoGraph : FiniteMultigraph := ⟨2, 1, fun _ => 0, fun _ => 1⟩

private theorem twoGraph_connected : twoGraph.Connected := by
  refine ⟨by decide, fun u w => ?_⟩
  have h : ∀ x : Fin 2, FiniteMultigraph.Walk twoGraph 0 x := fun x => match x with
    | ⟨0, _⟩ => .refl _
    | ⟨1, _⟩ => .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact (h u).symm.trans (h w)

private theorem twoGraph_edge_eq (f g : Fin twoGraph.edgeCount) : f = g :=
  Fin.ext (by
    have hf : f.val < 1 := f.isLt
    have hg : g.val < 1 := g.isLt
    omega)

/-- The presented diagram of one link `e`, from the star `0` to the star `1`. -/
private def linkPresented (e : DependencyEdge R A) (h0 : e.source = 0) (h1 : e.target = 1) :
    PresentedDiagram R A where
  presentation :=
    { graph := twoGraph
      map :=
        { vertex := fun k => k.val
          vertexDefined := fun k => match k with
            | ⟨0, _⟩ => by
                show (R 0).isSome = true
                rw [← h0, e.left.found]
                rfl
            | ⟨1, _⟩ => by
                show (R 1).isSome = true
                rw [← h1, e.right.found]
                rfl
          edge := fun _ => e
          preservesSource := fun _ => h0
          preservesTarget := fun _ => h1 } }
  connected := twoGraph_connected
  rayLinksSimple :=
    ⟨fun _ h => absurd (congrArg (fun p => p.vertex.val) h) (show (0 : Nat) ≠ 1 by decide),
      fun f g hfg => absurd (twoGraph_edge_eq f g) hfg⟩

/-- **The class of one link between the stars `0` and `1`, and its entry** (support; ledger
S0.exec): when the only link of `R` joins `(0, 0)` and `(1, 0)`, the star `0` has two rays, the
second the output `−o(v)` with `v` closed, the star `1` has one ray, and the diagrams of `R` are
correct, the diagram of that link is a correct saturated class, on the stars `0` and `1` with one
edge; its one free ray is `−o(v)`, so its entry is `[−o(v)]` (`rayInjectiveExecution_ground_eq`).
Saturation: the free port's reference is linked to nothing
(`rayInjectiveSaturated_of_not_linkable`). Choice: through `rayInjectiveExecution`. -/
theorem exists_linkClass {v : Term signature} (hv : Term.Ground v)
    (hL : ∀ a b, R.LinkedRefs A a b ↔ (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)))
    (h0 : ∀ p x, R.rayRef 0 p = some x → p = 0 ∨ p = 1)
    (h1 : ∀ p x, R.rayRef 1 p = some x → p = 0)
    (hout : R.rayRef 0 1 = some (LocalisedStellar.siteRay false (rootSite 1) v))
    (hcorr : R.DiagramsCorrect A) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars c [0, 1] 1 ∧
      ∀ hMGU : HMGU, rayInjectiveExecution hMGU c =
        Quotient.mk _ (unaryStar (LocalisedStellar.siteRay false (rootSite 1) v)) := by
  obtain ⟨x, y, hx, hy, hd⟩ := (hL (0, 0) (1, 0)).mpr (.inl ⟨rfl, rfl⟩)
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  let e : DependencyEdge R A := ⟨0, 1, r, s, hd⟩
  let D := linkPresented e rfl rfl
  let δ := presentedDiagramOver D
  have hi : DiagramRayInjective δ := fun _ f g _ _ => twoGraph_edge_eq f g
  have hports : ∀ p : RayPort twoGraph, PortIncident δ p ↔
      p = ⟨0, 0⟩ ∨ p = ⟨1, 0⟩ := by
    intro p
    have hl : δ.diagram.presentation.leftPort (0 : Fin twoGraph.edgeCount) =
        (⟨0, 0⟩ : RayPort twoGraph) := by
      show (⟨0, r.index.val⟩ : RayPort twoGraph) = ⟨0, 0⟩
      rw [hr]
    have hr' : δ.diagram.presentation.rightPort (0 : Fin twoGraph.edgeCount) =
        (⟨1, 0⟩ : RayPort twoGraph) := by
      show (⟨1, s.index.val⟩ : RayPort twoGraph) = ⟨1, 0⟩
      rw [hs]
    constructor
    · rintro ⟨f, hf | hf⟩
      · rw [twoGraph_edge_eq f 0, hl] at hf
        exact .inl hf.symm
      · rw [twoGraph_edge_eq f 0, hr'] at hf
        exact .inr hf.symm
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin twoGraph.edgeCount), .inl hl⟩
      · exact ⟨(0 : Fin twoGraph.edgeCount), .inr hr'⟩
  have hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram (quotientOfRaw R) A) := by
    refine rayInjectiveSaturated_of_not_linkable δ hi fun p hp hlk => hp ((hports p).mpr ?_)
    obtain ⟨out, d, hd1, hd2⟩ := hlk
    obtain ⟨pv, pp⟩ := p
    have hl' : R.LinkedRefs A (d.source, d.left.index.val) (d.target, d.right.index.val) :=
      ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.dual⟩
    have hpv : cond out d.source d.target = pv.val := hd1
    have hpp : cond out d.left.index.val d.right.index.val = pp := hd2
    have key : (pv.val = 0 ∧ pp = 0) ∨ (pv.val = 1 ∧ pp = 0) := by
      rcases (hL _ _).mp hl' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        obtain ⟨hs1, hs2⟩ := Prod.mk.inj h1' <;> obtain ⟨ht1, ht2⟩ := Prod.mk.inj h2' <;>
        cases out <;> simp only [cond] at hpv hpp <;> omega
    rcases key with ⟨hv0, hp0⟩ | ⟨hv1, hp0⟩
    · exact .inl (by rw [hp0]; exact congrArg (fun k => (⟨k, 0⟩ : RayPort twoGraph)) (Fin.ext hv0))
    · exact .inr (by rw [hp0]; exact congrArg (fun k => (⟨k, 0⟩ : RayPort twoGraph)) (Fin.ext hv1))
  let c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A :=
    ⟨⟨sourceDiagramOf δ, hi⟩, hsat, hcorr D⟩
  obtain ⟨r1, hr1, hr1v⟩ := RawConstellation.exists_ray_of_rayRef hout
  have hfree : FreePort δ (⟨0, 1⟩ : RayPort twoGraph) := by
    refine ⟨portAvailable_of_ray δ (⟨0, 1⟩ : RayPort twoGraph) r1 hr1, fun h => ?_⟩
    rcases (hports _).mp h with h | h
    · exact absurd (congrArg RayPort.position h) (by decide)
    · exact absurd (congrArg (fun p => p.vertex.val) h) (by decide)
  have honly : ∀ p : RayPort twoGraph, FreePort δ p → p = ⟨0, 1⟩ := by
    rintro ⟨pv, pp⟩ ⟨hav, hni⟩
    obtain ⟨r', hr'⟩ := δ.rawRayAtAvailablePort ⟨pv, pp⟩ hav
    have hrr : R.rayRef pv.val pp = some r'.value := by
      have h := r'.rayRef_eq
      rw [show r'.index.val = pp from hr'] at h
      exact h
    have hlt : pv.val < 2 := pv.isLt
    by_cases hv0 : pv.val = 0
    · rw [hv0] at hrr
      rcases h0 _ _ hrr with rfl | rfl
      · exact absurd ((hports _).mpr (.inl (by congr 1; exact Fin.ext hv0))) hni
      · congr 1
        exact Fin.ext hv0
    · have hv1 : pv.val = 1 := by omega
      rw [hv1] at hrr
      obtain rfl := h1 _ _ hrr
      exact absurd ((hports _).mpr (.inr (by congr 1; exact Fin.ext hv1))) hni
  let ord : IndexBijection (Fin 1) {p : RayPort δ.graph // FreePort δ p} :=
    { forward := fun _ => ⟨(⟨0, 1⟩ : RayPort twoGraph), hfree⟩
      backward := fun _ => 0
      leftInv := fun i => Fin.ext (by
        have hi : i.val < 1 := i.isLt
        show 0 = i.val
        omega)
      rightInv := fun p => Subtype.ext (honly p.val p.property).symm }
  have hlabels : ∀ k : Fin δ.graph.vertexCount,
      [0, 1][k.val]? = some (δ.diagram.presentation.map.vertex k) := by
    intro k
    have hk : k.val < 2 := k.isLt
    change [0, 1][k.val]? = some k.val
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h <;> rw [h] <;> rfl
  refine ⟨c, ⟨δ, rfl, rfl, rfl, hlabels⟩, fun hMGU => ?_⟩
  exact rayInjectiveExecution_ground_eq hMGU δ rfl
    (fun _ => LocalisedStellar.siteRay false (rootSite 1) v)
    (fun _ x ⟨_, hx⟩ => Term.ground_iff_forall_not_hasVar.mp hv x hx) ord
    (fun _ => (DiagramOver.freeRayValue_eq δ ⟨(⟨0, 1⟩ : RayPort twoGraph), hfree⟩ r1 hr1).trans
      hr1v)

end LinkClass

/-! ## The census at the closed input point -/

section Point

variable {A : Bool → Nat → Prop} {v : Term signature}

/-- **The stars of `x ↦ v ⊎ [−i(inl ⋆)]` are at `0` and `1`** (a private helper). -/
private theorem occ_constPoint {i : Nat}
    (h : (((CoproductContexts.constArrow v).disjointUnion inputPoint) i).isSome) :
    i = 0 ∨ i = 1 := by
  unfold RawConstellation.disjointUnion at h
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at h
    have := twoRayStar_isSome h
    omega
  · rw [ite_eq_right hi] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- **The stars of the split `⊎ [−i(inl ⋆)]` are at `0`, `1` and `2`** (a private helper). -/
private theorem occ_splitPoint {i : Nat}
    (h : (((splitArrow v).disjointUnion inputPoint) i).isSome) : i = 0 ∨ i = 1 ∨ i = 2 := by
  unfold RawConstellation.disjointUnion at h
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at h
    have := occurs_groundSplit.mp h
    rw [genValues_two] at this
    change i / 2 < 2 at this
    omega
  · rw [ite_eq_right hi] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- **The census at the closed input point, proved** (generated; ledger G1.eqc, given S0.* and
L.hMGU; the statement `inputPointCensus`). The one link of either union joins the arrow's guard to
the point (`linkedRefs_constPoint_iff`, `linkedRefs_splitPoint_iff`), and one substitution per star
solves it: `x := inl ⋆` for the constant, nothing for the split (`linksSolved_of_oneLink`). So the
classes are the components of the links (`classes_components_of_linksSolvedBySubstitutions`): the
constant's two stars make one, the class of the link (`exists_linkClass`), whose entry is the
output `[−o(v)]`; the split's first star and the point make the same, and its second star, with no
link, is the one-vertex class (`exists_singleClass_of_isolated`), whose entry is its star
(`rayInjectiveExecution_of_single`). -/
theorem inputPointCensus_holds : inputPointCensus := by
  intro T v hv A hA
  have pv : PlainTerm v := InTWith.plainTerm hv
  have gv : Term.Ground v := ground_of_isValue hv
  have hLc := linkedRefs_constPoint_iff (v := v) hA pv
  have hLs := linkedRefs_splitPoint_iff (v := v) hA pv
  have hκc : ((CoproductContexts.constArrow v).disjointUnion inputPoint).LinksSolvedBySubstitutions
      A (fun i => if i = 0 then fun _ => inlTerm unitTerm else Term.var) :=
    linksSolved_of_oneLink plainTerm_X hLc rfl rfl rfl
  have hκs : ((splitArrow v).disjointUnion inputPoint).LinksSolvedBySubstitutions
      A (fun i => if i = 0 then Term.var else Term.var) :=
    linksSolved_of_oneLink plainTerm_inl hLs rfl rfl
      (LocalisedStellar.subst_eq_self_of_ground ground_inl _)
  -- the class of the link, for the constant and for the split
  obtain ⟨c, hcOn, hcE⟩ := exists_linkClass gv hLc
    (fun p x h => by
      rcases rayRef_constPoint h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h0, -, -⟩
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd h0 (by decide))
    (fun p x h => by
      rcases rayRef_constPoint h with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨-, rfl, -⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · rfl)
    rfl hκc.diagramsCorrect
  obtain ⟨c₁, hc₁On, hc₁E⟩ := exists_linkClass gv hLs
    (fun p x h => by
      rcases rayRef_splitPoint h with
        ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
      · exact .inl rfl
      · exact .inr rfl
      all_goals exact absurd h0 (by decide))
    (fun p x h => by
      rcases rayRef_splitPoint h with
        ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨-, rfl, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · rfl
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide))
    rfl hκs.diagramsCorrect
  -- the unmatched branch
  let s₂ : ((splitArrow v).disjointUnion inputPoint).Occurrence := ⟨2, rfl⟩
  obtain ⟨c₂, hc₂⟩ := exists_singleClass_of_isolated (A := A) s₂ fun a b h => by
    rcases (hLs a b).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide⟩
    · exact ⟨show (1 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide⟩
  have hc₂On : OnStars c₂ [2] 0 := onStars_of_single (o := s₂) hc₂
  have hc₂E : ∀ hMGU : HMGU, rayInjectiveExecution hMGU c₂ =
      Quotient.mk _ (groundStar (inrTerm unitTerm) v) :=
    fun hMGU => (rayInjectiveExecution_of_single hMGU hc₂).trans
      (congrArg _ (starAt_splitTwo s₂.property))
  -- the constant has one class
  have hsc : ((CoproductContexts.constArrow v).disjointUnion inputPoint).SingleClass A :=
    singleClass_of_solvedTreeBySubstitutions (N := 2)
      (fun i hi => by rcases occ_constPoint hi with rfl | rfl <;> decide)
      (atMostOnePartner_of_oneLink hLc) (dependencyAcyclic_of_oneLink hLc) ⟨⟨0, rfl⟩⟩
      (fun o o' => by
        rcases occ_constPoint o.property with h | h <;>
          rcases occ_constPoint o'.property with h' | h' <;> rw [h, h']
        · exact .refl
        · exact linkReach_zero_one hLc
        · exact linkReach_one_zero hLc
        · exact .refl)
      hκc
  obtain ⟨d₀, hd₀⟩ := hsc
  have hallc : ∀ d : Classes A (CoproductContexts.constArrow v) inputPoint, d = c :=
    fun d => (hd₀ d).trans (hd₀ c).symm
  -- the split has two: the components of its links
  obtain ⟨f, hsurj, hiff⟩ :=
    RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions (N := 3)
      (fun i hi => by rcases occ_splitPoint hi with rfl | rfl | rfl <;> decide)
      (atMostOnePartner_of_oneLink hLs) hκs (dependencyAcyclic_of_oneLink hLs)
  let o₀ : ((splitArrow v).disjointUnion inputPoint).Occurrence := ⟨0, rfl⟩
  let o₁ : ((splitArrow v).disjointUnion inputPoint).Occurrence := ⟨1, rfl⟩
  have h10 : f o₁ = f o₀ := (hiff o₁ o₀).mpr (linkReach_one_zero hLs)
  have hd2 : ∀ d, d = f o₀ ∨ d = f s₂ := fun d => by
    obtain ⟨o, rfl⟩ := hsurj d
    rcases occ_splitPoint o.property with h | h | h
    · exact .inl (congrArg f (Subtype.ext h))
    · exact .inl ((congrArg f (Subtype.ext h : o = o₁)).trans h10)
    · exact .inr (congrArg f (Subtype.ext h))
  have hne : c₁ ≠ c₂ := ne_of_onStars hc₁On hc₂On (by decide)
  have hall : ∀ d, d = c₁ ∨ d = c₂ := fun d => by
    rcases hd2 c₁ with h1 | h1 <;> rcases hd2 c₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rcases hd2 d with h | h
      · exact .inl (h.trans h1.symm)
      · exact .inr (h.trans h2.symm)
    · rcases hd2 d with h | h
      · exact .inr (h.trans h2.symm)
      · exact .inl (h.trans h1.symm)
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨hLc, hLs, ⟨c, hallc, hcOn, hcE⟩,
    ⟨c₁, c₂, hne, hall, hc₁On, hc₂On, c₂.property.1, c₂.property.2,
      fun hMGU => ⟨hc₁E hMGU, hc₂E hMGU⟩⟩,
    fun hMGU => ⟨fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩, outputStar_ne_groundStar _⟩
  · rintro ⟨d, rfl⟩
    rw [hallc d]
    exact hcE hMGU
  · rintro rfl
    exact ⟨_, hcE hMGU⟩
  · rintro ⟨d, rfl⟩
    rcases hall d with rfl | rfl
    · exact .inl (hc₁E hMGU)
    · exact .inr (hc₂E hMGU)
  · rintro (rfl | rfl)
    · exact ⟨_, hc₁E hMGU⟩
    · exact ⟨_, hc₂E hMGU⟩

end Point

/-! ## `⊥1`, `⊥fin` and `⊥R` -/

section Orthogonality

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- **Two distinct classes rule out exactly one** (support; ledger S0.exec): `⊥1` counting classes
fails. Choice: through the class carrier. -/
theorem not_singleClass_of_two {c₁ c₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
    (hne : c₁ ≠ c₂) : ¬ R.SingleClass A := fun ⟨_, hd⟩ => hne ((hd c₁).trans (hd c₂).symm)

/-- **Two distinct entries rule out exactly one** (support; ledger S0.exec): `⊥1` on sets of
entries fails. No choice. -/
theorem not_singleEntry_of_two {E : UnorderedAlphaStar signature → Prop}
    {e₁ e₂ : UnorderedAlphaStar signature} (h₁ : E e₁) (h₂ : E e₂) (hne : e₁ ≠ e₂) :
    ¬ SingleEntry E := fun ⟨_, hs⟩ => hne (((hs e₁).mp h₁).trans ((hs e₂).mp h₂).symm)

/-- **The rays of a star, listed, are its rays** (support; ledger S0.exec). No choice. -/
theorem mem_starRays {n : Nat} {f : Fin n → Term signature} {t : Term signature}
    (h : t ∈ starRays n f) : ∃ k, f k = t := by
  induction n with
  | zero => exact absurd h List.not_mem_nil
  | succ n ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, rfl⟩
      · obtain ⟨k, rfl⟩ := ih h
        exact ⟨k.succ, rfl⟩

/-- **With every ray coloured, the star of uncoloured rays is empty** (support; ledger S0.exec):
`Roots(Φ)` of ES2022 Def 5.1, as `Orthogonality` states it. Choice: through `simp`'s lemmas on
lists. -/
theorem rootRays_eq_nil (h : ∀ i p x, R.rayRef i p = some x → x.hasColour = true) (N : Nat) :
    R.rootRays N = [] := by
  unfold RawConstellation.rootRays
  refine List.flatMap_eq_nil_iff.mpr fun i _ => ?_
  split
  · rfl
  · rename_i s hs
    refine List.filter_eq_nil_iff.mpr fun t ht => ?_
    obtain ⟨k, rfl⟩ := mem_starRays ht
    have hk : R.rayRef i k.val = some (s.2 k) := by
      simp [RawConstellation.rayRef, hs, k.isLt]
    simp [h i k.val _ hk]

/-- **With every ray coloured, `⊥R` asks for the empty star as the one entry** (support; ledger
S0.exec): so a union whose entries are exactly one nonempty star is not `⊥R`-orthogonal. Choice:
through the entries, `rayInjectiveExecution`. -/
theorem not_orthogonalRoots_of_entry (hMGU : HMGU) {Φ X : RawConstellation signature}
    (hcol : ∀ i p x, (Φ.disjointUnion X).rayRef i p = some x → x.hasColour = true)
    {e : UnorderedAlphaStar signature}
    (hE : ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion X) A s ↔ s = e)
    (hsize : e.size ≠ 0) : ¬ OrthogonalRoots hMGU A Φ X := by
  rintro ⟨N, -, hN⟩
  have he : e = (Φ.disjointUnion X).roots N := (hN e).mp ((hE e).mpr rfl)
  have hs := congrArg UnorderedAlphaStar.size he
  change e.size = ((Φ.disjointUnion X).rootRays N).length at hs
  rw [rootRays_eq_nil hcol N] at hs
  exact hsize hs

/-- **`⊥1` at the two tests, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `orthogonalOneCensus`): from the census. One class gives `⊥1` counting classes, and so on
sets of entries (`OrthogonalOneClasses.orthogonalOne`); two distinct classes, with two distinct
entries, rule out both readings (`not_singleClass_of_two`, `not_singleEntry_of_two`). -/
theorem orthogonalOneCensus_holds : orthogonalOneCensus := by
  intro T v hv A
  obtain ⟨-, -, ⟨c, hc, -⟩, ⟨c₁, c₂, hne, -⟩, hE, -, -, h12⟩ :=
    emptyTestCensus_holds T v hv A
  refine ⟨⟨⟨c, hc⟩, not_singleClass_of_two hne, fun hMGU =>
    ⟨OrthogonalOneClasses.orthogonalOne hMGU A ⟨c, hc⟩, ?_⟩⟩, fun hA => ?_⟩
  · exact not_singleEntry_of_two (((hE hMGU).2 _).mpr (.inl rfl))
      (((hE hMGU).2 _).mpr (.inr rfl)) h12
  · obtain ⟨-, -, ⟨d, hd, -⟩, ⟨d₁, d₂, hne', -⟩, hE', h'⟩ := inputPointCensus_holds T v hv A hA
    refine ⟨⟨d, hd⟩, not_singleClass_of_two hne', fun hMGU =>
      ⟨OrthogonalOneClasses.orthogonalOne hMGU A ⟨d, hd⟩, ?_⟩⟩
    exact not_singleEntry_of_two (((hE' hMGU).2 _).mpr (.inl rfl))
      (((hE' hMGU).2 _).mpr (.inr rfl)) h'

/-- **`⊥fin` and `⊥R` at the two tests, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU;
the statement `finRootsCensus`): the classes are listed by the census, so finitely many; every ray
of the four unions is a site ray, coloured, so `Roots` is the empty star (`rootRays_eq_nil`), which
no entry is, the constant's being one nonempty star (`not_orthogonalRoots_of_entry`); and the split
is not `⊥1`-orthogonal (`orthogonalOneCensus_holds`), which `⊥R` implies
(`OrthogonalRoots.orthogonalOne`). -/
theorem finRootsCensus_holds : finRootsCensus := by
  intro T v hv A
  obtain ⟨-, -, ⟨c, hc, -⟩, ⟨c₁, c₂, -, hs, -⟩, hE, -⟩ := emptyTestCensus_holds T v hv A
  have hO := orthogonalOneCensus_holds T v hv A
  refine ⟨⟨⟨[c], fun d => List.mem_singleton.mpr (hc d)⟩, ⟨[c₁, c₂], fun d => ?_⟩,
    fun hMGU => ⟨not_orthogonalRoots_of_entry hMGU (fun i p x h => ?_) ((hE hMGU).1)
      (show 2 ≠ 0 by decide),
      fun hR => (hO.1.2.2 hMGU).2 (OrthogonalRoots.orthogonalOne hMGU A hR)⟩⟩,
    fun hA => ?_⟩
  · rcases hs d with rfl | rfl <;> simp
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_constEmpty h <;> rfl
  · obtain ⟨-, -, ⟨d, hd, -⟩, ⟨d₁, d₂, -, hs', -⟩, hE', -⟩ := inputPointCensus_holds T v hv A hA
    refine ⟨⟨[d], fun d' => List.mem_singleton.mpr (hd d')⟩, ⟨[d₁, d₂], fun d' => ?_⟩,
      fun hMGU => ⟨not_orthogonalRoots_of_entry hMGU (fun i p x h => ?_) ((hE' hMGU).1)
        (show 1 ≠ 0 by decide),
        fun hR => ((hO.2 hA).2.2 hMGU).2 (OrthogonalRoots.orthogonalOne hMGU A hR)⟩⟩
    · rcases hs' d' with rfl | rfl <;> simp
    · rcases rayRef_constPoint h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

end Orthogonality

/-! ## B1.5's contract, as conditionals -/

section Contract

variable {A : Bool → Nat → Prop}

/-- **One class against two distinct ones: class multiplicity disagrees** (support; ledger
S0.interface): a bijection would send the two back to the one class and forward again. Choice:
through the class carrier. -/
theorem not_agreeMultiplicity {Φ Ψ X : RawConstellation signature} {c : Classes A Φ X}
    (hc : ∀ d, d = c) {c₁ c₂ : Classes A Ψ X} (hne : c₁ ≠ c₂) : ¬ AgreeMultiplicity A Φ Ψ X :=
  fun ⟨b⟩ => hne ((b.rightInv c₁).symm.trans
    ((congrArg b.forward ((hc _).trans (hc _).symm)).trans (b.rightInv c₂)))

/-- **Two arrows with one function that an admissible test tells apart refute the contract for an
interface that sees only the function** (support; ledger S0.interface): such an interface gives
them one value, and the contract then asks that they agree on the test. Choice: through
`CaseHom.toFun` in the statement. -/
theorem not_contract_of_witnesses {ι : Type} {T : CaseSort genSignature.Base}
    {I : CaseArrowRep Fixtures.two T → ι} (hI : SeesOnlyFunction I)
    {Adm : RawConstellation signature → Prop}
    {Agree : RawConstellation signature → RawConstellation signature →
      RawConstellation signature → Prop}
    {X : RawConstellation signature} (hX : Adm X) {f g : CaseArrowRep Fixtures.two T}
    (hfun : CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g))
    (hnot : ¬ Agree f.1 g.1 X) : ¬ Contract I Adm Agree :=
  fun hC => hnot (hC f g (hI f g hfun) X hX)

/-- **The constant and its split are case-defined arrows `2 → T` with one function** (support;
ledger S0.interface): #546's `constantSplitApart`, clause 1, at the fixed typing `arrowTyping 2 T`,
gives them case-defined and `≃_c`; `≃_c` representatives have one class
(`CaseHom.ofRep_eq_ofRep_iff`), so one function. Choice: through `constantSplitApart_holds` and
`CaseHom.toFun`. -/
theorem exists_constSplit_reps {T : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature T v) :
    ∃ f g : CaseArrowRep Fixtures.two T, f.1 = CoproductContexts.constArrow v ∧
      g.1 = splitArrow v ∧ CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep g) := by
  obtain ⟨⟨hc, hs, heq⟩, -, -⟩ :=
    CoproductEta.constantSplitApart_holds (arrowTyping Fixtures.two T) 0 1 T v rfl rfl hv
  exact ⟨⟨_, hc⟩, ⟨_, hs⟩, rfl, rfl,
    congrArg CaseHom.toFun (CaseHom.ofRep_eq_ofRep_iff.mpr heq)⟩

/-- **If the closed input point is an admissible test, no interface that sees only the arrow's
function meets B1.5's contract for `⊥1` or for class multiplicity, proved** (generated; ledger
G1.eqc, given S0.* and L.hMGU; the statement `inputPointContractFails`): the constant and its split
have one function (`exists_constSplit_reps`), and against the point the census separates them, in
`⊥1` counting classes and on sets of entries (`orthogonalOneCensus_holds`) and in class
multiplicity, one class against two (`inputPointCensus_holds`, `not_agreeMultiplicity`); so the
contract fails for every class of tests containing the point (`not_contract_of_witnesses`). -/
theorem inputPointContractFails_holds : inputPointContractFails := by
  intro T v hv A hA
  obtain ⟨f, g, hf, hg, hfun⟩ := exists_constSplit_reps hv
  have hO := (orthogonalOneCensus_holds T v hv A).2 hA
  obtain ⟨-, -, ⟨c, hc, -⟩, ⟨c₁, c₂, hne, -⟩, -⟩ := inputPointCensus_holds T v hv A hA
  have n1 : ¬ AgreeOneClasses A f.1 g.1 inputPoint := fun h => by
    rw [hf, hg] at h
    exact hO.2.1 (h.mp hO.1)
  have n2 : ∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 inputPoint := fun hMGU h => by
    rw [hf, hg] at h
    exact (hO.2.2 hMGU).2 (h.mp (hO.2.2 hMGU).1)
  have n3 : ¬ AgreeMultiplicity A f.1 g.1 inputPoint := by
    rw [hf, hg]
    exact not_agreeMultiplicity hc hne
  refine ⟨⟨f, g, hf, hg, hfun, n1, n2, n3⟩, ?_⟩
  intro Adm hAdm ι I hI
  exact ⟨not_contract_of_witnesses hI hAdm hfun n1,
    fun hMGU => not_contract_of_witnesses hI hAdm hfun (n2 hMGU),
    not_contract_of_witnesses hI hAdm hfun n3⟩

/-- **The same at the raw empty test, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU;
the statement `rawEmptyTestContractFails`): against the raw empty test the census separates the
constant from its split, in `⊥1` in both readings (`orthogonalOneCensus_holds`) and in class
multiplicity (`emptyTestCensus_holds`), for every selection; the raw empty test is not necessarily a
complete typed test. -/
theorem rawEmptyTestContractFails_holds : rawEmptyTestContractFails := by
  intro T v hv A
  obtain ⟨f, g, hf, hg, hfun⟩ := exists_constSplit_reps hv
  have hO := (orthogonalOneCensus_holds T v hv A).1
  obtain ⟨-, -, ⟨c, hc, -⟩, ⟨c₁, c₂, hne, -⟩, -⟩ := emptyTestCensus_holds T v hv A
  have n1 : ¬ AgreeOneClasses A f.1 g.1 emptyTest := fun h => by
    rw [hf, hg] at h
    exact hO.2.1 (h.mp hO.1)
  have n2 : ∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 emptyTest := fun hMGU h => by
    rw [hf, hg] at h
    exact (hO.2.2 hMGU).2 (h.mp (hO.2.2 hMGU).1)
  have n3 : ¬ AgreeMultiplicity A f.1 g.1 emptyTest := by
    rw [hf, hg]
    exact not_agreeMultiplicity hc hne
  refine ⟨⟨f, g, hf, hg, hfun, n1, n2, n3⟩, ?_⟩
  intro Adm hAdm ι I hI
  exact ⟨not_contract_of_witnesses hI hAdm hfun n1,
    fun hMGU => not_contract_of_witnesses hI hAdm hfun (n2 hMGU),
    not_contract_of_witnesses hI hAdm hfun n3⟩

end Contract

end ConstantSplitCensus

end TranscendentalSyntax.MLL.CaseTyped
