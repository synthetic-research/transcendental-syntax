import Calibration.CutNormalFormExamples
import TranscendentalSyntax.ProofStructureCorrectMLLReduction

/-!
# Correct structures normalise: calibration

A calibration of `ProofStructureCorrectReduction` (#346) and `ProofStructureCorrectMLLReduction`
(#58, C3): `CorrectMIX ⇒ CutAcyclic` on
well-typed structures, and ES2022 Thm 4.19 for every well-typed `CorrectMIX` structure, as sets
of entries, for the library's ray-injective execution under `hMGU`. `CorrectMIX` is decided by
`decide`, on the library's Boolean check.

- **ES2022 Example 4.20 and #312's `cutPair` are `CorrectMIX`** (`example420_correctMIX`,
  `cutPair_correctMIX`), so `CutAcyclic` follows from correctness
  (`example420_cutAcyclic_of_correct`, `cutPair_cutAcyclic_of_correct`), with no rank, and
  Thm 4.19 holds with a correct cut-free normal form constructed
  (`example420_cutElimination_of_correct`, `cutPair_cutElimination_of_correct`).
- **ES2022 Example 4.21 and `doubleCut` are not `CorrectMIX`**, by the contrapositive: both are
  well typed and not `CutAcyclic` (`example421_not_correctMIX`, `doubleCut_not_correctMIX'`).
  `decide` agrees (`example421_correctMIX_eq_false`, `CutNormalFormExamples.doubleCut_not_correctMIX`).
- **The converse fails** (`figure29_cutAcyclic_not_correctMIX`): Figure 29's structure is well
  typed and `CutAcyclic` but not `CorrectMIX`.
- **The MLL counterpart** (`ProofStructureCorrectMLLReduction`): Example 4.20 and `cutPair` are
  `CorrectMLL` (`example420_correctMLL`, `cutPair_correctMLL`), so Thm 4.19 holds with a
  `CorrectMLL` cut-free normal form constructed (`example420_cutElimination_of_correctMLL`,
  `cutPair_cutElimination_of_correctMLL`); the hand normal forms `example420₃` and `cutPairNormal`
  are `CorrectMLL` by `decide` as well (`example420₃_correctMLL`, `cutPairNormal_correctMLL`).
- **The MIX and MLL results differ** (`mixCutPair_normalForm`): `cutPair` beside a separate axiom
  is well typed and `CorrectMIX` but not `CorrectMLL`, and its cut-free normal form, one ax/cut
  step away, is `CorrectMIX` and not `CorrectMLL`; #346's theorem applies to it, the MLL one does
  not. This is a MIX-versus-MLL distinction on a MIX-only starting example; it is not evidence that
  connectivity is needed inside the preservation proof.

Not claimed: thesis §67.10's `≃_S`, Thm 4.19 counting classes, confluence, and anything about
Figure 24 with cuts.
-/

namespace TranscendentalSyntax.MLL.CorrectNormalFormExamples

open SourceStellar ProofStructure ProofStructureExamples CutNormalFormExamples

/-! ## Example 4.20 -/

theorem example420_correctMIX : example420.CorrectMIX = true := by decide +kernel

/-- **Example 4.20 is `CutAcyclic` because it is correct**, without the rank `rank420`. -/
theorem example420_cutAcyclic_of_correct : example420.CutAcyclic :=
  cutAcyclic_of_correctMIX example420_wellTyped example420_correctMIX

/-- **ES2022 Thm 4.19 for Example 4.20, from correctness**, as sets of entries, with a correct
cut-free normal form constructed. -/
theorem example420_cutElimination_of_correct
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∃ ΦR S V, example420.computationalContent? = some ΦR ∧ CutStep.Reduces example420 S ∧
      S.cuts = [] ∧ S.WellTyped label420 = true ∧ S.CorrectMIX = true ∧
      S.conclusions = example420.conclusions ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_correctMIX hMGU example420_wellTyped example420_correctMIX

/-! ## `cutPair` -/

open LocatedCompositionExamples

theorem cutPair_correctMIX : cutPair.CorrectMIX = true := by decide

theorem cutPair_cutAcyclic_of_correct : cutPair.CutAcyclic :=
  cutAcyclic_of_correctMIX cutPair_typed.1 cutPair_correctMIX

/-- **ES2022 Thm 4.19 for `cutPair`, from correctness**, as sets of entries. -/
theorem cutPair_cutElimination_of_correct
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∃ ΦR S V, cutPair.computationalContent? = some ΦR ∧ CutStep.Reduces cutPair S ∧
      S.cuts = [] ∧ S.WellTyped cutPairLabel = true ∧ S.CorrectMIX = true ∧
      S.conclusions = cutPair.conclusions ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_correctMIX hMGU cutPair_typed.1 cutPair_correctMIX

/-! ## Example 4.21 and `doubleCut`: not correct, by the contrapositive -/

/-- **Example 4.21 is not `CorrectMIX`**: it is well typed, and correctness would make it
`CutAcyclic`. -/
theorem example421_not_correctMIX : example421.CorrectMIX ≠ true := fun h =>
  example421_not_cutAcyclic (cutAcyclic_of_correctMIX example421_wellTyped.2 h)

theorem example421_correctMIX_eq_false : example421.CorrectMIX = false := by decide

/-- **`doubleCut` is not `CorrectMIX`**, by the same contrapositive. -/
theorem doubleCut_not_correctMIX' : doubleCut.CorrectMIX ≠ true := fun h =>
  doubleCut_not_cutAcyclic (cutAcyclic_of_correctMIX doubleCut_wellTyped.2 h)

/-! ## The converse fails -/

open ProofStructureTestExamples in
/-- **`CutAcyclic` does not give `CorrectMIX`**: Figure 29's structure is well typed and
`CutAcyclic` (it has no cut) but not `CorrectMIX`. -/
theorem figure29_cutAcyclic_not_correctMIX :
    ∃ label, figure29.WellTyped label = true ∧ figure29.CutAcyclic ∧
      figure29.CorrectMIX = false :=
  ⟨_, figure29_cutAcyclic.2.1, figure29_cutAcyclic.2.2.1, figure29_cutAcyclic.2.2.2⟩

/-! ## The MLL counterpart -/

theorem example420_correctMLL : example420.CorrectMLL = true := by decide +kernel

/-- **ES2022 Thm 4.19 for Example 4.20, with an MLL normal form**, as sets of entries: the
constructed cut-free normal form is `CorrectMLL`. -/
theorem example420_cutElimination_of_correctMLL
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∃ ΦR S V, example420.computationalContent? = some ΦR ∧ CutStep.Reduces example420 S ∧
      S.cuts = [] ∧ S.WellTyped label420 = true ∧ S.CorrectMLL = true ∧
      S.conclusions = example420.conclusions ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_correctMLL hMGU example420_wellTyped example420_correctMLL

/-- The hand normal form of Example 4.20, the axiom `(3, 6)`, is `CorrectMLL`. -/
theorem example420₃_correctMLL : example420₃.CorrectMLL = true := by decide +kernel

open LocatedCompositionExamples in
theorem cutPair_correctMLL : cutPair.CorrectMLL = true := by decide

open LocatedCompositionExamples in
/-- **ES2022 Thm 4.19 for `cutPair`, with an MLL normal form**, as sets of entries. -/
theorem cutPair_cutElimination_of_correctMLL
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∃ ΦR S V, cutPair.computationalContent? = some ΦR ∧ CutStep.Reduces cutPair S ∧
      S.cuts = [] ∧ S.WellTyped cutPairLabel = true ∧ S.CorrectMLL = true ∧
      S.conclusions = cutPair.conclusions ∧ S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_correctMLL hMGU cutPair_typed.1 cutPair_correctMLL

open LocatedCompositionExamples in
/-- The hand normal form of `cutPair`, the axiom `(0, 3)`, is `CorrectMLL`. -/
theorem cutPairNormal_correctMLL : cutPairNormal.CorrectMLL = true := by decide

/-! ## MIX and MLL differ -/

/-- **`cutPair` beside a separate axiom**: the axioms `(0, 1)`, `(2, 3)` and `(4, 5)`, and the cut
`(1, 2)`. -/
def mixCutPair : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 1), (2, 3), (4, 5)]
  tensors := []
  pars := []
  cuts := [(1, 2)]

/-- The labels `X₀, X₀^⊥, X₀, X₀^⊥, X₀, X₀^⊥`. -/
def mixCutPairLabel (v : Fin 6) : Formula := if v.val % 2 = 0 then .atom 0 else .negAtom 0

/-- **It is well typed and `CorrectMIX`, but not `CorrectMLL`**: its switching graph has two
components. -/
theorem mixCutPair_correct :
    mixCutPair.WellTyped mixCutPairLabel = true ∧ mixCutPair.CorrectMIX = true ∧
      mixCutPair.CorrectMLL = false := by
  decide

/-- Its normal form: the axioms `(4, 5)` and `(0, 3)`. -/
def mixCutPairNormal : ProofStructure 6 := mixCutPair.reduceAxiom 1 0 2 3

/-- **The MIX and MLL results differ**: `mixCutPair` reduces in one ax/cut step to a cut-free
structure that is `CorrectMIX`, as #346's `exists_cutFree_of_correctMIX` guarantees, and not
`CorrectMLL`; `exists_cutFree_of_correctMLL` does not apply, as `mixCutPair` is not
`CorrectMLL`. -/
theorem mixCutPair_normalForm :
    ∃ S, CutStep.Reduces mixCutPair S ∧ S.cuts = [] ∧ S.CorrectMIX = true ∧
      S.CorrectMLL = false :=
  ⟨mixCutPairNormal,
    .head (.axiomCut _ 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      (.refl _),
    by decide, by decide, by decide⟩

end TranscendentalSyntax.MLL.CorrectNormalFormExamples
