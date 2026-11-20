import Calibration.DerivationConnectednessExamples
import Calibration.EtaStructureCorrectnessExamples
import Calibration.StructureRepresentationExamples
import TranscendentalSyntax.LocatedStrictMLL

/-!
# The located strict interpretation for MLL rejects MIX and keeps η

A calibration of `LocatedStrictMLL` (#58, C3, item (c) of the MLL-observation study). `StrictOne Γ V`
is a located analogue, counting classes and with no basis, of ES2022 Def 6.13's strict
interpretation `⟪⊢ Γ⟫¹`: `V ∈ 𝒰_L` and exactly one correct saturated class against every located
switching test. It is not Def 6.13 as printed (`⊥^1` or `⊥^R` among all constellations), and not
Thm 6.14. A reconstruction (#58's evidence label 6), on the library's ray-injective execution, which
ES2022 Def 2.16 does not ask for, at the stable sites.

- **MIX is rejected** (`mixAxioms_not_strictOne`): the vehicle of #329's `mixAxioms`, two axioms
  side by side on `⊢ X₀, X₀^⊥, X₁, X₁^⊥`, is not in `StrictOne`; against every located switching
  test it has at least two classes (`mixAxioms_two_classes`), one for each axiom's component.
- **Yet it lies in `⟦⊢ Γ⟧`** over #310's `oneRayBasis` (`mixAxioms_mem`, by #321's
  `LocatedBasis.vehicle_mem`), and is orthogonal (#292's `O_L`, finitely many classes) to every
  located switching test (`mixAxioms_orthogonal`). So `⟦⊢ Γ⟧` stays an MLL+MIX semantics (#334),
  and `StrictOne` separates the two: the point of this calibration.
- **Correct MLL structures are accepted**: #329's `tensorAxioms` (`tensorAxioms_strictOne`, from
  MIX-freeness), #310's `right₆` (`right₆_strictOne`), and every η-expanded `etaStructure A`
  (`eta_strictOne`).

**Not claimed.** Def 6.13 and Thm 6.14 as printed; any connective law for `StrictOne`; a count of
exactly two classes for `mixAxioms` (at least two is proved).
-/

namespace TranscendentalSyntax.MLL.LocatedStrictMLLExamples

open SourceStellar ProofLikeStructure DerivationConnectednessExamples
  LocatedStructuralCompletenessExamples StructureRepresentationExamples
  EtaStructureCorrectnessExamples

/-! ## MIX -/

/-- **`mixAxioms`' vehicle is not in the located strict interpretation**: its structure is not
`CorrectMLL` (#329's `mixAxioms_not_correctMLL`). -/
theorem mixAxioms_not_strictOne : ¬ StrictOne Γmix mixAxioms.vehicle := fun h => by
  have := mixAxioms.correctMLL_iff_strictOne.mpr h
  rw [mixAxioms_not_correctMLL] at this
  cases this

/-- **At least two classes against every located switching test**: `mixAxioms` has no par, so
every switching gives its one switching graph, which is not connected; the union is acyclic and
has a star, and with no cycle its classes are its components. -/
theorem mixAxioms_two_classes (ϕ : Switching) :
    ∃ d d' : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ))) selectStable,
      d ≠ d' := by
  obtain ⟨hwf, hcut, hty, hΓ, hV⟩ := mixAxioms.structure_facts
  have hnot : ¬ (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ)).SingleClass
      selectStable := fun h => by
    obtain ⟨hne, hf, hc⟩ :=
      (ProofStructure.switchingTest_singleClass_iff hwf hcut hty hΓ hV ϕ).mp h
    have hpars : (structureOf Γmix mixAxioms.linking).pars = [] := by decide
    have hcorr : (structureOf Γmix mixAxioms.linking).CorrectMLL = true := by
      refine ProofStructure.correctMLL_iff.mpr ⟨hwf, hne, fun c hlen => ?_⟩
      have e : c = (structureOf Γmix mixAxioms.linking).switchingOf ϕ := by
        rw [hpars] at hlen
        have h₀ := ProofStructure.switchingOf_length (p := structureOf Γmix mixAxioms.linking) ϕ
        rw [hpars] at h₀
        rw [List.length_eq_zero_iff.mp hlen, List.length_eq_zero_iff.mp h₀]
      rw [e]
      exact ⟨hf, hc⟩
    rw [mixAxioms_not_correctMLL] at hcorr
    cases hcorr
  obtain ⟨_, hNV⟩ := ProofStructure.stableVehicle_supportBelow hV
  obtain ⟨_, hNT⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γmix 0)
  have hN : (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ)).SupportBelow _ :=
    hNV.disjointUnion hNT
  have hone : (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ)).AtMostOnePartner
      selectStable := ProofStructure.union_atMostOnePartner hwf hcut hty hΓ hV ϕ
  have hlink : (mixAxioms.vehicle.disjointUnion (switchingTest Γmix ϕ)).RenamingLinked
      selectStable :=
    Locations.LocatedAt.renamingLinked (Locations.LocatedAt.disjointUnion
      (ProofStructure.stableVehicle_linearAt hwf hcut hty hΓ hV).2 (switchingTest_linearAt _ ϕ).2)
  have hac := ProofStructure.switchingTest_acyclic_of_correctMIX hwf hcut hty hΓ hV
    mixAxioms_correctMIX ϕ
  obtain ⟨f, hsurj, -⟩ := hone.classes_components hN hlink hac
  obtain ⟨o⟩ := (ProofStructure.nonempty_switchingTest_iff hwf hcut hty hΓ hV ϕ).mpr
    (by decide)
  refine Classical.byContradiction fun hall => hnot ⟨f o, fun d => ?_⟩
  exact Classical.byContradiction fun hne => hall ⟨d, f o, hne⟩

/-- **`mixAxioms`' vehicle lies in `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧` over `oneRayBasis`**: #321's
soundness for MLL+MIX derivations (`LocatedBasis.vehicle_mem`). -/
theorem mixAxioms_mem : (oneRayBasis.sequent Γmix).carrier mixAxioms.vehicle :=
  oneRayBasis.vehicle_mem oneRayBasis_axiom mixAxioms

/-- **`mixAxioms`' vehicle is orthogonal to every located switching test** for #292's `O_L`
(#319, through #325's `CorrectMIX`). -/
theorem mixAxioms_orthogonal (ϕ : Switching) :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γmix) mixAxioms.vehicle
      (switchingTest Γmix ϕ) :=
  mixAxioms.correctMIX_iff_orthogonal.mp mixAxioms_correctMIX ϕ

/-! ## Correct MLL structures -/

/-- **`tensorAxioms`' vehicle is in the located strict interpretation**, from MIX-freeness. -/
theorem tensorAxioms_strictOne : StrictOne Γtensor tensorAxioms.vehicle :=
  tensorAxioms.strictOne_of_mixFree ⟨trivial, trivial⟩

/-- **`right₆`'s stable vehicle is in the located strict interpretation** of `⊢ Γ₆`. -/
theorem right₆_strictOne : ∃ V, right₆.stableVehicle? = some V ∧ StrictOne Γ₆ V := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  exact ⟨_, right₆_stableVehicle, (ProofStructure.correctMLL_iff_strictOne hwf hcut hty hΓ
    right₆_stableVehicle).mp right₆_correctMLL⟩

/-- **Every η-expanded structure's stable vehicle is in the located strict interpretation** of
`⊢ A, A^⊥`, for every formula `A`. -/
theorem eta_strictOne (A : Formula) :
    ∃ V, (etaStructure A).stableVehicle? = some V ∧ StrictOne [A, A.dual] V := by
  obtain ⟨V, hV⟩ := eta_stableVehicle A
  exact ⟨V, hV, (ProofStructure.correctMLL_iff_strictOne EtaStructure.wellFormed rfl
    EtaStructure.wellTyped EtaStructure.conclusions_label hV).mp EtaStructure.correctMLL⟩

end TranscendentalSyntax.MLL.LocatedStrictMLLExamples
