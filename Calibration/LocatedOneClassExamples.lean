import Calibration.DerivationConnectednessExamples
import Calibration.LocatedStrictMLLExamples
import TranscendentalSyntax.LocatedOneClass
import TranscendentalSyntax.LocatedStrictMLL

/-!
# The relative one-class relation: no empty test, `StrictOne`, MIX, and the third ray

A calibration of `LocatedOneClass` (#58, C3, §7 of the MLL-laws study). `OneAt L X Y` asks that
`X ⊎ Y` lie in the linear universe `𝒰_L` at the stable sites and have exactly one correct saturated
class. Everything here is a reconstruction (#58's evidence label 6), counting classes, on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for. It is a located analogue
of ES2022 Def 5.1's `⊥¹` and Lemma 5.2, not those items as printed, which use `⊥¹` among all
constellations; not the reading on sets of entries; not thesis Def 37.28 with roots.

- **No empty test** (`empty_mem_not_oneAt`): `∅` lies in `𝒰_L`, yet `∅` is not related to `∅`
  (`not_oneAt_empty`). `OneAt` is a relation that is not a pole (#334).
- **`StrictOne Γ` is a `⊥¹` behaviour relative to `𝒰_L`** (`strictOne_eq_orthogonalIn`,
  `strictOne_isBehaviourIn`, `strictOne_biorthogonal`): #337's located strict interpretation is the
  orthogonal of the located switching tests for `⊥¹` counting classes (`OrthogonalOneClasses`),
  taken in `𝒰_L`, so it equals its own bi-orthogonal. Closing `Tests(⊢ Γ)^{⊥¹}` adds nothing.
- **Contracting every site** (`mixAxioms_contracted`, `tensorAxioms_contracted`). With `M = ∅`,
  `sitesEliminable_oneAt` replaces `V ⊎ Test(⊢ Γ)^ϕ` by a member of `𝒰_∅` that every member of
  `𝒰_∅` meets as it meets the union. For #329's `mixAxioms` it has at least two classes, for
  `tensorAxioms` exactly one: the contraction keeps the count that separates MIX.
- **"Only partners" cannot be dropped** (`onlyPartners_needed`). The test
  `[−ℓ(X)] + [+ℓ(X), +ℓ(X)]`, at any site `ℓ`, has a third ray at the site: `−ℓ(X)` has two
  partners (`thirdRay_partners`), so the test is not in the linear base (`thirdRay_not_linear`).
  Merging along one of the two links gives the one star `[X, X, +ℓ(X)]`, a one-class member of
  `𝒰_L` (`thirdRayMerged_oneClass`). So `MergeSetup.oneAt_iff` fails without its hypothesis that
  the two linked rays are each other's only partners. This is the shape of #300's doubted test and
  of `LinearFreezing`'s converse failure: a ray of two partners, outside the linear base.
  It shows the hypothesis is needed for the generic merge setup. It does not show a separate
  "only partners" condition is needed inside `𝒰_L`, where `AtMostOnePartner` already implies it.

**Not claimed.** The located `⟦⊢ Γ⟧` stays MLL+MIX (#334); no connective law for `OneAt` at located
sites; an exact count of two classes for `mixAxioms` (at least two is proved). The finite partition
models of the study are not included: their kernel checks take one and a half to two minutes.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassExamples

open SourceStellar ProofLikeStructure DerivationConnectednessExamples

/-! ## No empty test -/

/-- **`𝒰_L` holds `∅`, yet `∅` is not `O¹_L`-related to `∅`**: the universe of the relative
one-class relation is a pole of nothing (`not_oneAt_empty`, #334). -/
theorem empty_mem_not_oneAt (L : StableSite → Prop) :
    stableLocations.LinearAt selectStable L (emptyConstellation signature) ∧
      ¬ OneAt L (emptyConstellation signature) (emptyConstellation signature) :=
  ⟨(Locations.isPole_linearAt stableLocations selectStable L).hasEmptyTest.1, not_oneAt_empty L⟩

/-! ## `StrictOne` as a behaviour -/

/-- The located switching tests of `⊢ Γ`, as a pre-behaviour. -/
def Tests (Γ : List Formula) : PreBehaviour signature := fun T => ∃ ϕ, T = switchingTest Γ ϕ

/-- `⊥¹` counting classes is symmetric. -/
theorem orthogonalOneClasses_symm {X Y : RawConstellation signature}
    (h : OrthogonalOneClasses selectStable X Y) : OrthogonalOneClasses selectStable Y X :=
  RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h

/-- **`StrictOne Γ = Tests(⊢ Γ)^{⊥¹}` relative to `𝒰_L`**, for `⊥¹` counting classes
(`OrthogonalOneClasses`) at the leaf sites of `Γ`. -/
theorem strictOne_eq_orthogonalIn (Γ : List Formula) :
    StrictOne Γ = PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable (leafSites Γ))
      (OrthogonalOneClasses selectStable) (Tests Γ) :=
  funext fun _ => propext
    ⟨fun ⟨hV, h⟩ => ⟨hV, fun _ ⟨ϕ, hT⟩ => hT ▸ orthogonalOneClasses_symm (h ϕ)⟩,
      fun ⟨hV, h⟩ => ⟨hV, fun ϕ => orthogonalOneClasses_symm (h _ ⟨ϕ, rfl⟩)⟩⟩

/-- **`StrictOne Γ` is a `⊥¹` behaviour relative to `𝒰_L`**: the orthogonal of tests in `𝒰_L`. -/
theorem strictOne_isBehaviourIn (Γ : List Formula) :
    PreBehaviour.IsBehaviourIn (stableLocations.LinearAt selectStable (leafSites Γ))
      (OrthogonalOneClasses selectStable) (StrictOne Γ) :=
  ⟨Tests Γ, fun _ ⟨ϕ, hT⟩ => hT ▸ switchingTest_linearAt Γ ϕ, strictOne_eq_orthogonalIn Γ⟩

/-- **So it is its own bi-orthogonal**: closing `Tests(⊢ Γ)^{⊥¹}` adds nothing. -/
theorem strictOne_biorthogonal (Γ : List Formula) :
    StrictOne Γ = PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable (leafSites Γ))
      (OrthogonalOneClasses selectStable)
      (PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable (leafSites Γ))
        (OrthogonalOneClasses selectStable) (StrictOne Γ)) :=
  (PreBehaviour.isBehaviourIn_iff (fun _ _ => orthogonalOneClasses_symm) _).mp
    (strictOne_isBehaviourIn Γ)

/-! ## Contracting every site: MIX keeps two classes, the tensor one -/

/-- **At least two classes**, for a member of the linear universe with a star and not exactly one
class: classes are its components. -/
theorem two_classes_of_not_singleClass {M : StableSite → Prop} {X : RawConstellation signature}
    (hX : stableLocations.UniverseAt selectStable linearBase M X) (hne : ∃ i, (X i).isSome)
    (h : ¬ X.SingleClass selectStable) :
    ∃ d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw X) selectStable, d ≠ d' := by
  obtain ⟨N, hN⟩ := hX.1.1
  have hone : X.AtMostOnePartner selectStable := hX.1.2.1
  obtain ⟨f, -, -⟩ := hone.classes_components hN (Locations.LocatedAt.renamingLinked hX.2)
    (Locations.LinearAt.dependencyAcyclic hX)
  obtain ⟨i, hi⟩ := hne
  exact Classical.byContradiction fun hall =>
    h ⟨f ⟨i, hi⟩, fun d => Classical.byContradiction fun hne => hall ⟨d, _, hne⟩⟩

/-- `∅ ⊎ X` has one class exactly when `X` has. -/
theorem singleClass_empty_left_iff (X : RawConstellation signature) :
    ((emptyConstellation signature).disjointUnion X).SingleClass selectStable ↔
      X.SingleClass selectStable :=
  ⟨RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_empty_left X),
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_left X).symm⟩

/-- `∅` is a member of `𝒰_∅`. -/
theorem empty_mem_none :
    stableLocations.UniverseAt selectStable linearBase (fun _ => False)
      (emptyConstellation signature) :=
  (Locations.isPole_linearAt stableLocations selectStable _).hasEmptyTest.1

/-- **`O¹` against `∅` at no site is exactly one class**, for a member of `𝒰_∅`. -/
theorem oneAt_none_empty_iff {X : RawConstellation signature}
    (hX : stableLocations.UniverseAt selectStable linearBase (fun _ => False) X) :
    OneAt (fun _ => False) (emptyConstellation signature) X ↔ X.SingleClass selectStable :=
  ⟨fun h => (singleClass_empty_left_iff X).mp h.2, fun h =>
    ⟨linearAt_of_presentationEquiv (RawConstellation.disjointUnion_empty_left X).symm hX,
      (singleClass_empty_left_iff X).mpr h⟩⟩

/-- **`mixAxioms` keeps at least two classes after contracting every site**: for every located
switching `ϕ`, the union `V ⊎ Test(⊢ Γ)^ϕ` of #329's `mixAxioms`' vehicle and the test, a member of
`𝒰_L` at the leaf sites, eliminates to a member `σ` of `𝒰_∅` (`sitesEliminable_oneAt`, with every
site foreign), which has at least two correct saturated classes. -/
theorem mixAxioms_contracted (ϕ : Switching) :
    ∃ σ', stableLocations.UniverseAt selectStable linearBase (fun _ => False) σ' ∧
      (∀ Φ, stableLocations.UniverseAt selectStable linearBase (fun _ => False) Φ →
        (OneAt (leafSites Γmix) Φ (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ)) ↔
          OneAt (fun _ => False) Φ σ')) ∧
      ∃ d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw σ') selectStable, d ≠ d' := by
  obtain ⟨hwf, hcut, hty, hΓ, hV⟩ := mixAxioms.structure_facts
  obtain ⟨σ', hσ', hocc, hiff⟩ := sitesEliminable_oneAt (M := fun _ => False)
    (fun _ h => h.elim) (LocatedStrictMLLExamples.mixAxioms_orthogonal ϕ)
  refine ⟨σ', hσ', hiff, two_classes_of_not_singleClass hσ' ?_ fun h => ?_⟩
  · obtain ⟨o⟩ := (ProofStructure.nonempty_switchingTest_iff hwf hcut hty hΓ hV ϕ).mpr
      (by decide)
    exact hocc.mp ⟨o.val, o.property⟩
  · have h₁ := ((hiff _ empty_mem_none).mpr ((oneAt_none_empty_iff hσ').mpr h)).2
    rw [singleClass_empty_left_iff] at h₁
    obtain ⟨d, d', hne⟩ := LocatedStrictMLLExamples.mixAxioms_two_classes ϕ
    obtain ⟨c, hc⟩ := h₁
    exact hne ((hc d).trans (hc d').symm)

/-- **`tensorAxioms` keeps exactly one class after contracting every site**: for every located
switching `ϕ`, `V ⊎ Test(⊢ Γ)^ϕ` for #329's `tensorAxioms` eliminates to a member of `𝒰_∅` with
exactly one correct saturated class. -/
theorem tensorAxioms_contracted (ϕ : Switching) :
    ∃ σ', stableLocations.UniverseAt selectStable linearBase (fun _ => False) σ' ∧
      (∀ Φ, stableLocations.UniverseAt selectStable linearBase (fun _ => False) Φ →
        (OneAt (leafSites Γtensor) Φ
            (tensorAxioms.vehicle.disjointUnion (switchingTest Γtensor ϕ)) ↔
          OneAt (fun _ => False) Φ σ')) ∧
      σ'.SingleClass selectStable := by
  have hU := tensorAxioms.correctMIX_iff_orthogonal.mp tensorAxioms.correctMIX ϕ
  obtain ⟨σ', hσ', -, hiff⟩ := sitesEliminable_oneAt (M := fun _ => False) (fun _ h => h.elim) hU
  refine ⟨σ', hσ', hiff, (oneAt_none_empty_iff hσ').mp ((hiff _ empty_mem_none).mp ⟨?_, ?_⟩)⟩
  · exact linearAt_of_presentationEquiv (RawConstellation.disjointUnion_empty_left _).symm hU
  · exact (singleClass_empty_left_iff _).mpr (LocatedStrictMLLExamples.tensorAxioms_strictOne.2 ϕ)

/-! ## The third ray: "only partners" cannot be dropped -/

section ThirdRay

variable (ℓ : StableSite)

/-- The star `[−ℓ(X)]`. -/
def minusStar : RawStar signature := unaryStar (stableRay false ℓ)

/-- The star `[+ℓ(X), +ℓ(X)]`. -/
def plusPlusStar : RawStar signature := binaryStar (stableRay true ℓ) (stableRay true ℓ)

/-- **The test `[−ℓ(X)] + [+ℓ(X), +ℓ(X)]`**: the ray `−ℓ(X)` has two partners, the second `+ℓ(X)`
being the third ray at the site. -/
def thirdRay : RawConstellation signature := RawConstellation.ofList [minusStar ℓ, plusPlusStar ℓ]

/-- **Its merge along the first link**, `−ℓ(X)` at `(0, 0)` with `+ℓ(X)` at `(1, 0)`, both erased to
`X`: the one star `[X, X, +ℓ(X)]`. -/
def thirdRayMerged : RawConstellation signature :=
  (thirdRay ℓ).replaceTwo 0 1 (RawStar.mergeErasing X (minusStar ℓ) 0 (plusPlusStar ℓ) 0)

/-- The rays at the site are dual exactly when their signs are opposite. -/
theorem dual_stableRay_same (b b' : Bool) :
    Dual selectStable (stableRay b ℓ) (stableRay b' ℓ) ↔ b = !b' := by
  rw [dual_stableRay_iff]
  exact ⟨fun h => h.2.2.1, fun h => ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, h, rfl⟩⟩

/-- **The link and the third ray**: `−ℓ(X)` at `(0, 0)` is dual to `+ℓ(X)` at `(1, 0)` and to the
third ray `+ℓ(X)` at `(1, 1)`. -/
theorem thirdRay_partners :
    (thirdRay ℓ).rayRef 0 0 = some (stableRay false ℓ) ∧
      (thirdRay ℓ).rayRef 1 0 = some (stableRay true ℓ) ∧
      (thirdRay ℓ).rayRef 1 1 = some (stableRay true ℓ) ∧
      Dual selectStable (stableRay false ℓ) (stableRay true ℓ) :=
  ⟨by simp [RawConstellation.rayRef, thirdRay, RawConstellation.ofList, minusStar, unaryStar],
    by simp [RawConstellation.rayRef, thirdRay, RawConstellation.ofList, plusPlusStar, binaryStar],
    by simp [RawConstellation.rayRef, thirdRay, RawConstellation.ofList, plusPlusStar, binaryStar],
    (dual_stableRay_same ℓ false true).mpr rfl⟩

/-- **The test is not in the linear base**: `−ℓ(X)` has two partners. -/
theorem thirdRay_not_linear : ¬ linearBase (thirdRay ℓ) := fun h => by
  obtain ⟨h₀, h₁, h₂, hd⟩ := thirdRay_partners ℓ
  have := (RawConstellation.atMostOnePartner_iff_refs.mp h.2.1) (0, 0) (1, 0) (1, 1) _ _ _ h₀ h₁
    h₂ hd hd
  simp at this

/-- **The rays of the merge** are `X` and `+ℓ(X)`, at the merged star `0`. -/
theorem thirdRayMerged_rays {a : Nat × Nat} {v : Term signature}
    (h : (thirdRayMerged ℓ).rayRef a.1 a.2 = some v) :
    a.1 = 0 ∧ (v = X ∨ v = stableRay true ℓ) := by
  obtain ⟨j, t⟩ := a
  unfold thirdRayMerged RawConstellation.rayRef RawConstellation.replaceTwo at h
  by_cases h₁ : j = 1
  · simp [h₁] at h
  by_cases h₀ : j = 0
  · subst h₀
    simp only [Nat.zero_ne_one, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    by_cases ht : t < 3
    · simp only [RawStar.mergeErasing, minusStar, plusPlusStar, unaryStar, binaryStar] at h
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp at h <;>
        simp [← h]
    · simp [RawStar.mergeErasing, minusStar, plusPlusStar, unaryStar, binaryStar, ht] at h
  · have hn : thirdRay ℓ j = none := List.getElem?_eq_none (by simp; omega)
    simp [h₁, h₀, hn] at h

/-- **The merge has no link**: its only selected ray is `+ℓ(X)`, which is not dual to itself. -/
theorem thirdRayMerged_no_dual {a b : Nat × Nat} {v w : Term signature}
    (ha : (thirdRayMerged ℓ).rayRef a.1 a.2 = some v)
    (hb : (thirdRayMerged ℓ).rayRef b.1 b.2 = some w) : ¬ Dual selectStable v w := by
  intro hd
  rcases (thirdRayMerged_rays ℓ ha).2 with rfl | rfl
  · exact not_selected_var 0 hd.1
  rcases (thirdRayMerged_rays ℓ hb).2 with rfl | rfl
  · exact not_selected_var 0 hd.2.1
  · exact absurd ((dual_stableRay_same ℓ true true).mp hd) (by decide)

/-- **The merge has its star at `0` only.** -/
theorem thirdRayMerged_isSome {j : Nat} (h : (thirdRayMerged ℓ j).isSome) : j = 0 := by
  unfold thirdRayMerged RawConstellation.replaceTwo at h
  by_cases h₁ : j = 1
  · simp [h₁] at h
  by_cases h₀ : j = 0
  · exact h₀
  · have hn : thirdRay ℓ j = none := List.getElem?_eq_none (by simp; omega)
    simp [h₁, h₀, hn] at h

/-- **The merge is a one-class member of `𝒰_L`** for any `L` containing the site: one star, no
link. -/
theorem thirdRayMerged_oneClass {L : StableSite → Prop} (hL : L ℓ) :
    stableLocations.LinearAt selectStable L (thirdRayMerged ℓ) ∧
      (thirdRayMerged ℓ).SingleClass selectStable := by
  have hN : (thirdRayMerged ℓ).SupportBelow 1 := fun j hj => by
    rw [thirdRayMerged_isSome ℓ hj]
    omega
  have hone : (thirdRayMerged ℓ).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b _ v w _ ha hb _ hd _ =>
      absurd hd (thirdRayMerged_no_dual ℓ ha hb)
  have hloc : stableLocations.LocatedAt L selectStable (thirdRayMerged ℓ) := by
    intro i r hr
    rcases (thirdRayMerged_rays ℓ (a := (i, r.index.val)) r.rayRef_eq).2 with h | h
    · rw [h] at hr
      exact absurd hr (not_selected_var 0)
    · rw [h]
      exact ⟨ℓ, hL, stableRay_at true ℓ⟩
  have hac : DependencyAcyclic (thirdRayMerged ℓ) selectStable := fun t _ _ _ => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    exact thirdRayMerged_no_dual ℓ hv hw hd
  have hlink : (thirdRayMerged ℓ).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked hloc
  have hf : (thirdRayMerged ℓ).FiniteClasses selectStable :=
    (hone.finiteClasses_iff_dependencyAcyclic hN hlink).mpr hac
  refine ⟨⟨⟨⟨1, hN⟩, hone, hf⟩, hloc⟩, (hone.singleClass_iff hN hlink hac).mpr
    ⟨⟨⟨0, by simp [thirdRayMerged, RawConstellation.replaceTwo]⟩⟩, fun o o' => ?_⟩⟩
  rw [thirdRayMerged_isSome ℓ o.property, thirdRayMerged_isSome ℓ o'.property]
  exact .refl

/-- **"Only partners" cannot be dropped** from `MergeSetup.oneAt_iff`: with every site foreign
(`M = ∅`, against `∅ ∈ 𝒰_∅`), the test with a third ray is not `O¹_L`-related to `∅`, while its
merge along a link of that ray is. Every field of `MergeSetup` but the two "only partners" ones
holds for this merge (`thirdRay_partners`). The test is deliberately outside `𝒰_L`: this is
sharpness of the generic merge setup, not a failure inside the linear universe. -/
theorem onlyPartners_needed {L : StableSite → Prop} (hL : L ℓ) :
    ¬ OneAt L (emptyConstellation signature) (thirdRay ℓ) ∧
      OneAt L (emptyConstellation signature) (thirdRayMerged ℓ) := by
  obtain ⟨h₁, h₂⟩ := thirdRayMerged_oneClass ℓ hL
  refine ⟨fun h => thirdRay_not_linear ℓ ?_, ⟨?_, (singleClass_empty_left_iff _).mpr h₂⟩⟩
  · exact (linearAt_of_presentationEquiv (RawConstellation.disjointUnion_empty_left _) h.1).1
  · exact linearAt_of_presentationEquiv (RawConstellation.disjointUnion_empty_left _).symm h₁

end ThirdRay

end TranscendentalSyntax.MLL.LocatedOneClassExamples
