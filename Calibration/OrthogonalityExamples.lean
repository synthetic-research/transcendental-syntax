import Calibration.ExecutionMultiplicity
import Calibration.ProofStructureTestNormalisationExamples
import Calibration.SharedRayCounterexample
import TranscendentalSyntax.ProofStructureOrthogonality

/-!
# Orthogonality: four calibrations

Calibrations of `Orthogonality` and `ProofStructureOrthogonality` (ES2022 Def 5.1 and
Lemma 5.2, thesis §69.4 and Lemma 69.8; #135):
- **`⊢ X⊥ ⅋ X` against its tests.** For #201's cut-free `parAxiom`, its test `Φ` for
  either switching and its vehicle `Ψ`, `Φ ⊥ Ψ` exactly when `Ex(Φ) ⊥ Ψ`, for `⊥^fin` and
  `⊥^1` read on sets of entries, with no hypothesis left (`parAxiom_orthogonal_iff`).
- **Lemma 5.2 fails as printed, in Def 5.1's terms.** #194's `[+c] + [−c]` against
  `[−c]`: `Φ ⊥^1 Φ′` on sets of entries, but not `Ex(Φ) ⊥^1 Φ′`
  (`sharedRay_lemma5_2_fails`), while Def 3.15's condition holds.
- **The star of uncoloured rays depends on the presentation.** `[f(X)] + [f(X)]` and
  `[f(X)] + [f(Y)]` present one constellation (`same_apart_quotient`), but their stars of
  uncoloured rays are `[f(X), f(X)]` and `[f(X), f(Y)]` (`same_rootRays`,
  `apart_rootRays`), which are not variants (`roots_depends_on_presentation`). ES2022
  Def 5.1 and thesis §69.4 define `Roots` on a constellation, so as printed it is
  not a function of the constellation; the sources' uses give every star the one
  variable `X` (thesis Figure 70.1).
- **One entry, two classes.** Thesis §52.3's `[X, +c(X)] + [−c(X)] + [−c(X)]` has
  exactly two correct saturated classes, both with the entry `[X]`
  (`ExecutionMultiplicity`), so its execution has a single entry but not a single
  class (`multiplicity_singleEntry_not_singleClass`): the set reading and the class
  reading of `|Ex|` differ.

Scope: as in `Orthogonality`: the ray-injective reconstruction of ES2022's execution,
under `hMGU`; the orthogonality judgements are read on sets of entries.
-/

namespace TranscendentalSyntax.SourceStellar.OrthogonalityExamples

/-! ## `⊢ X⊥ ⅋ X` against its tests -/

section ParAxiom

open MLL MLL.ProofStructure MLL.ProofStructureTestExecutionExamples
  MLL.ProofStructureTestNormalisationExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists MLL.signature (Fin n))

/-- **Lemma 5.2 for `⊥^fin` and `⊥^1`, on sets of entries, for the tests of
`⊢ X⊥ ⅋ X`**, with no hypothesis left: for either switching, `Φ ⊥ Ψ` exactly when
`Ex(Φ) ⊥ Ψ`. -/
theorem parAxiom_orthogonal_iff (b : Bool) :
    ∃ Φ Ψ : RawConstellation MLL.signature,
      parAxiom.test? [b] = some Φ ∧ parAxiom.testVehicle? = some Ψ ∧
        (OrthogonalFin hMGU selectCT Φ Ψ ↔
          OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ) ∧
        (OrthogonalOne hMGU selectCT Φ Ψ ↔
          OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, _, hΦ, parAxiom_testVehicle,
    test_vehicle_orthogonalFin_iff hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle,
    test_vehicle_orthogonalOne_iff hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle⟩

end ParAxiom

/-! ## Lemma 5.2 fails as printed -/

/-- **ES2022 Lemma 5.2 fails for `⊥^1`, on sets of entries**, in Def 5.1's terms: #194's
`Φ = [+c] + [−c]` and `Φ′ = [−c]` have `Φ ⊥^1 Φ′` but not `Ex(Φ) ⊥^1 Φ′`, although
Def 3.15's condition holds (`SharedRayCounterexample.no_variable`). -/
theorem sharedRay_lemma5_2_fails
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists SharedRayCounterexample.σ (Fin n)) :
    OrthogonalOne hMGU SharedRayCounterexample.S SharedRayCounterexample.Φ
        SharedRayCounterexample.Φ' ∧
      ¬ OrthogonalOne hMGU SharedRayCounterexample.S
        (rayInjectiveExecutionRaw hMGU SharedRayCounterexample.Φ SharedRayCounterexample.S)
        SharedRayCounterexample.Φ' :=
  SharedRayCounterexample.lemma5_2_fails hMGU

/-! ## The star of uncoloured rays depends on the presentation -/

/-- One plain unary symbol `f` (`0`), and no colour. -/
def rootsσ : Signature where
  arity := fun _ => 1
  colourable := fun _ => False

/-- `f(x)`, for the variable `x`. -/
def fVar (x : Nat) : Term rootsσ := .app (.plain 0) (fun _ => .var x)

/-- The star `[f(x)]`. -/
def fStar (x : Nat) : RawStar rootsσ := ⟨1, fun _ => fVar x⟩

/-- `[f(X)] + [f(X)]`. -/
def Φsame : RawConstellation rootsσ := RawConstellation.ofList [fStar 0, fStar 0]

/-- `[f(X)] + [f(Y)]`. -/
def Φapart : RawConstellation rootsσ := RawConstellation.ofList [fStar 0, fStar 1]

/-- **They present one constellation**: the second stars, `[f(X)]` and `[f(Y)]`, are one
star up to renaming its variables. -/
theorem same_apart_quotient : quotientOfRaw Φsame = quotientOfRaw Φapart := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(0, 1)]
    (fun p hp q hq => by
      simp only [List.mem_singleton] at hp hq
      subst hp hq
      exact ⟨fun _ => rfl, fun _ => rfl⟩)
  have h01 : ρ.forward 0 = 1 := hρ (0, 1) (List.mem_singleton.mpr rfl)
  have halpha : alphaClassOfRaw (fStar 0) = alphaClassOfRaw (fStar 1) := by
    refine congrArg (Sigma.mk 1) (Quotient.sound ⟨ρ, ?_⟩)
    funext i
    change Term.rename ρ.forward (fVar 0) = fVar 1
    change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) = fVar 1
    rw [h01]
    rfl
  funext i
  match i with
  | 0 => rfl
  | 1 => exact congrArg some halpha
  | _ + 2 => rfl

/-- **The uncoloured rays of `[f(X)] + [f(X)]`**: `f(X)` twice. -/
theorem same_rootRays : Φsame.rootRays 2 = [fVar 0, fVar 0] := rfl

/-- **The uncoloured rays of `[f(X)] + [f(Y)]`**: `f(X)` and `f(Y)`. -/
theorem apart_rootRays : Φapart.rootRays 2 = [fVar 0, fVar 1] := rfl

/-- The two positions of a star of two rays. -/
private theorem fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  have hk := k.isLt
  by_cases h : k.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by show k.val = 1; omega))

/-- **The star of uncoloured rays depends on the presentation**: `[f(X)] + [f(X)]` and
`[f(X)] + [f(Y)]` present one constellation, but their stars of uncoloured rays,
`[f(X), f(X)]` and `[f(X), f(Y)]`, are not variants. A variant would rename the one
variable of the first into the two of the second. -/
theorem roots_depends_on_presentation :
    quotientOfRaw Φsame = quotientOfRaw Φapart ∧ Φsame.roots 2 ≠ Φapart.roots 2 := by
  refine ⟨same_apart_quotient, fun h => ?_⟩
  unfold RawConstellation.roots at h
  rw [same_rootRays, apart_rootRays] at h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ 0
  have h1 := hρ 1
  change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) =
    [fVar 0, fVar 1].get (π.forward 0) at h0
  change Term.app (.plain 0) (fun _ => Term.var (ρ.forward 0)) =
    [fVar 0, fVar 1].get (π.forward 1) at h1
  have hne : π.forward 0 ≠ π.forward 1 := by
    intro he
    have := congrArg π.backward he
    rw [π.leftInv, π.leftInv] at this
    exact absurd this (by decide)
  have hget : [fVar 0, fVar 1].get (π.forward 0) = [fVar 0, fVar 1].get (π.forward 1) :=
    h0.symm.trans h1
  rcases fin_two_cases (π.forward 0) with ha | ha <;>
    rcases fin_two_cases (π.forward 1) with hb | hb
  · exact hne (ha.trans hb.symm)
  · rw [ha, hb] at hget
    change fVar 0 = fVar 1 at hget
    injection hget with _ hargs
    have := congrFun hargs ⟨0, by decide⟩
    injection this with hx
    exact absurd hx (by decide)
  · rw [ha, hb] at hget
    change fVar 1 = fVar 0 at hget
    injection hget with _ hargs
    have := congrFun hargs ⟨0, by decide⟩
    injection this with hx
    exact absurd hx (by decide)
  · exact hne (ha.trans hb.symm)

/-! ## A single entry from two classes -/

/-- **One entry, two classes**: in thesis §52.3's printed constellation
`[X, +c(X)] + [−c(X)] + [−c(X)]` (`ExecutionMultiplicity`), the two correct saturated
classes, one through each `[−c(X)]`, both have the entry `[X]`. So its execution has a
single entry but not a single class: counting entries, as ES2022 does, and counting
classes, as the thesis does, part ways. -/
theorem multiplicity_singleEntry_not_singleClass
    (hMGU' : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists ExecutionMultiplicity.σ (Fin n)) :
    SingleEntry
        (rayInjectiveExecutionEntries hMGU' ExecutionMultiplicity.Φ ExecutionMultiplicity.C) ∧
      ¬ ExecutionMultiplicity.Φ.SingleClass ExecutionMultiplicity.C := by
  refine ⟨⟨Quotient.mk _ ⟨1, fun _ => ExecutionMultiplicity.X⟩, fun s => ⟨fun ⟨d, hd⟩ =>
      hd.symm.trans (ExecutionMultiplicity.rayInjectiveExecution_eq_X hMGU' d), fun hs =>
      ⟨ExecutionMultiplicity.classesBijectionBool.forward true,
        (ExecutionMultiplicity.rayInjectiveExecution_eq_X hMGU' _).trans hs.symm⟩⟩⟩, ?_⟩
  rintro ⟨d, hd⟩
  have ht := ExecutionMultiplicity.classesBijectionBool.leftInv true
  have hf := ExecutionMultiplicity.classesBijectionBool.leftInv false
  rw [hd (ExecutionMultiplicity.classesBijectionBool.forward true)] at ht
  rw [hd (ExecutionMultiplicity.classesBijectionBool.forward false)] at hf
  exact Bool.noConfusion (ht.symm.trans hf)

end TranscendentalSyntax.SourceStellar.OrthogonalityExamples
