import Calibration.CompoundAxiomExamples
import Calibration.LocatedDenotationalCutExamples
import Calibration.ProofStructureTestExamples
import TranscendentalSyntax.ProofStructureCutNormalForm

/-!
# Cut-free normal forms: calibration

A calibration of `ProofStructureCutNormalForm` (#58, C3): which structures satisfy its
hypothesis `CutAcyclic` (no periodic point of "axiom partner after cut partner"), and what
happens without it or without the typing. A reconstruction for the library's `CutStep`; the
execution results are ES2022 Thm 4.19 as sets of entries, for the ray-injective execution
under `hMGU`. `CutAcyclic` is checked through a rank that every step lowers
(`ProofStructure.cutAcyclic_of_rank`), and refuted by a cycle.

- **ES2022 Example 4.20 and #312's `cutPair` are `CutAcyclic`** (`example420_cutAcyclic`,
  `cutPair_cutAcyclic`), so Thm 4.19 holds for them with the normal form constructed rather
  than supplied (`example420_cutElimination`, `cutPair_cutElimination`). For Example 4.20,
  the constructed normal form's vehicle has the entries of the vehicle of the hand reduction
  `example420₃` (`example420_normalForm_entries`).
- **ES2022 Example 4.21 and `doubleCut` are not** (`example421_not_cutAcyclic`,
  `doubleCut_not_cutAcyclic`): both are well typed, and no reduct of either is cut-free
  (`example421_no_cutFree`, `doubleCut_no_cutFree`). Example 4.21's atom `1` is a fixed
  point; `doubleCut` (axioms `(0, 1)`, `(2, 3)`, cuts `(0, 2)`, `(1, 3)`: `⊢ X₀, X₀^⊥` cut
  against `⊢ X₀^⊥, X₀` along both atoms, thesis §70.5's shape for `|Γ| = 2`) has the cycle
  `0 ↦ 3 ↦ 0`. Neither is `CorrectMIX`.
- **The typing cannot be dropped** (`compoundAxiom_cutAcyclic_no_cutFree`): #250's
  `compoundAxiom` is well formed and `CutAcyclic`, has no labelling that makes it well typed,
  and has no cut-free reduct.
- **The hypothesis is not correctness** (`figure29_cutAcyclic`): Figure 29's structure is
  well typed and `CutAcyclic` (it has no cut) but not `CorrectMIX`.
- **The located vicious circle** (`vicious_not_finiteClasses`): at the stable sites, the
  axiom star `[+s₀(X), +s₁(X)]` beside the cut star `[−s₀(X), −s₁(X)]` on its own two ends,
  the located shape of Example 4.21's stuck reduct, has finitely many correct saturated
  classes for no reading: its dependency graph has the 2-cycle of the two stars (#292's
  characterisation under at most one partner, counting classes). This is a remark beside
  the syntactic results; no located statement about `CutAcyclic` is proved.

Not claimed here: `CorrectMIX ⇒ CutAcyclic`, proved in `ProofStructureCorrectReduction` and
calibrated in `CorrectNormalFormExamples`; confluence, Thm 4.19 counting classes, Figure 24
with cuts, Thms 6.7 and 6.12 with cut, thesis §70.5.
-/

namespace TranscendentalSyntax.MLL.CutNormalFormExamples

open SourceStellar ProofStructure ProofStructureExamples

/-! ## Example 4.20 -/

/-- A rank for Example 4.20: `4 ↦ 2 ↦ 6` and `5 ↦ 1 ↦ 3`. -/
def rank420 (v : Fin 9) : Nat :=
  match v.val with
  | 4 | 5 => 3
  | 1 | 2 => 2
  | 3 | 6 => 1
  | _ => 0

theorem example420_cutAcyclic : example420.CutAcyclic :=
  cutAcyclic_of_rank rank420 (by decide)

theorem example420_wellFormed : example420.WellFormed = true := by decide

section Execution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19 for Example 4.20, with no supplied reduction**, as sets of entries. -/
theorem example420_cutElimination :
    ∃ ΦR S V, example420.computationalContent? = some ΦR ∧ CutStep.Reduces example420 S ∧
      S.cuts = [] ∧ S.WellTyped label420 = true ∧ S.conclusions = example420.conclusions ∧
      S.vehicle? = some V ∧ rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_cutAcyclic hMGU example420_wellFormed example420_wellTyped
    example420_cutAcyclic

include hMGU in
/-- **The constructed normal form agrees with the hand reduction**, on sets of entries: its
vehicle has the entries of `example420₃`'s, the axiom `(3, 6)` of #214's calibration. -/
theorem example420_normalForm_entries :
    ∃ S V V₃, CutStep.Reduces example420 S ∧ S.cuts = [] ∧ S.vehicle? = some V ∧
      example420₃.vehicle? = some V₃ ∧ V.starEntries = V₃.starEntries := by
  obtain ⟨-, S, -, -, hRS, hS, -⟩ := example420_cutElimination hMGU
  have h₃ : CutStep.Reduces example420 example420₃ := by
    obtain ⟨s₁, s₂, s₃⟩ := example420_reduces
    exact .head s₁ (.head s₂ (.head s₃ (.refl _)))
  obtain ⟨V, V₃, hV, hV₃, e⟩ := normalForm_starEntries_unique hMGU example420_wellFormed
    example420_wellTyped hRS h₃ hS (by decide)
  exact ⟨S, V, V₃, hRS, hS, hV, hV₃, e⟩

end Execution

/-! ## `cutPair` -/

open LocatedCompositionExamples in
/-- **#312's `cutPair` is `CutAcyclic`**: `1 ↦ 3` and `2 ↦ 0`. -/
theorem cutPair_cutAcyclic : cutPair.CutAcyclic :=
  cutAcyclic_of_rank (fun v => if v.val = 1 ∨ v.val = 2 then 1 else 0) (by decide)

open LocatedCompositionExamples in
/-- **ES2022 Thm 4.19 for `cutPair`, with no supplied reduction**, as sets of entries. -/
theorem cutPair_cutElimination
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∃ ΦR S V, cutPair.computationalContent? = some ΦR ∧ CutStep.Reduces cutPair S ∧
      S.cuts = [] ∧ S.WellTyped cutPairLabel = true ∧ S.conclusions = cutPair.conclusions ∧
      S.vehicle? = some V ∧ rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries :=
  executionEntries_cutElimination_of_cutAcyclic hMGU (by decide) cutPair_typed.1
    cutPair_cutAcyclic

/-! ## Example 4.21 -/

/-- A typing of Example 4.21: `X₀` at `1`, `X₁` at `3`, `5 = X₀ ⅋ X₁`,
`6 = X₀^⊥ ⊗ X₁^⊥`. -/
def label421 (v : Fin 7) : Formula :=
  match v.val with
  | 1 => .atom 0
  | 2 => .negAtom 0
  | 3 => .atom 1
  | 4 => .negAtom 1
  | 5 => .par (.atom 0) (.atom 1)
  | 6 => .tensor (.negAtom 0) (.negAtom 1)
  | _ => .atom 0

theorem example421_wellTyped :
    example421.WellFormed = true ∧ example421.WellTyped label421 = true := by decide

/-- **Example 4.21 is not `CutAcyclic`**: the atom `1`, at `(5, [l])`, is cut-linked to `2`, at
`(6, [l])`, whose axiom partner is `1`. -/
theorem example421_not_cutAcyclic : ¬ example421.CutAcyclic :=
  fun h => h 1 (.single (by decide))

/-- **No reduct of Example 4.21 is cut-free**, by `cuts_ne_nil_of_not_cutAcyclic`; this agrees
with #214's `example421_irreducible`, by which its ⊗/⅋ reduct has no step. -/
theorem example421_no_cutFree (S : ProofStructure 7) (h : CutStep.Reduces example421 S) :
    S.cuts ≠ [] :=
  cuts_ne_nil_of_not_cutAcyclic example421_not_cutAcyclic h

/-! ## Two axioms cut along both atoms -/

/-- Axioms `(0, 1)` and `(2, 3)`, cuts `(0, 2)` and `(1, 3)`: `⊢ X₀, X₀^⊥` against
`⊢ X₀^⊥, X₀`, every conclusion cut. -/
def doubleCut : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := [(0, 2), (1, 3)]

def doubleCutLabel (v : Fin 4) : Formula :=
  if v.val = 0 ∨ v.val = 3 then .atom 0 else .negAtom 0

theorem doubleCut_wellTyped :
    doubleCut.WellFormed = true ∧ doubleCut.WellTyped doubleCutLabel = true := by decide

theorem doubleCut_not_correctMIX : doubleCut.CorrectMIX = false := by decide

/-- **`doubleCut` is not `CutAcyclic`**: `0 ↦ 3` (cut to `2`, axiom to `3`) and `3 ↦ 0` (cut
to `1`, axiom to `0`). -/
theorem doubleCut_not_cutAcyclic : ¬ doubleCut.CutAcyclic :=
  fun h => h 0 (.tail (b := 3) (.single (by decide)) (by decide))

/-- **No reduct of `doubleCut` is cut-free**, though it is well typed and its content is
constructed. -/
theorem doubleCut_no_cutFree (S : ProofStructure 4) (h : CutStep.Reduces doubleCut S) :
    S.cuts ≠ [] :=
  cuts_ne_nil_of_not_cutAcyclic doubleCut_not_cutAcyclic h

/-! ## The typing hypothesis -/

open CompoundAxiomExamples in
/-- **Without the typing, `CutAcyclic` does not give a normal form**: `compoundAxiom` is well
formed and `CutAcyclic` (`6 ↦ 11` and `10 ↦ 5`), no labelling makes it well typed, and no
reduct is cut-free (#250). -/
theorem compoundAxiom_cutAcyclic_no_cutFree :
    compoundAxiom.WellFormed = true ∧ compoundAxiom.CutAcyclic ∧
      (∀ label, compoundAxiom.WellTyped label = false) ∧
      ∀ S, CutStep.Reduces compoundAxiom S → S.cuts ≠ [] :=
  ⟨compoundAxiom_wellFormed,
    cutAcyclic_of_rank (fun v => if v.val = 6 ∨ v.val = 10 then 1 else 0) (by decide),
    compoundAxiom_not_wellTyped, compoundAxiom_no_cutFree⟩

/-! ## The hypothesis is not correctness -/

open ProofStructureTestExamples in
/-- **Figure 29's structure is well typed and `CutAcyclic` but not `CorrectMIX`**: it is its own
cut-free normal form. -/
theorem figure29_cutAcyclic :
    figure29.WellFormed = true ∧
      figure29.WellTyped (fun v => if v.val = 1 then .atom 0 else if v.val = 2 then .negAtom 0
        else .tensor (.atom 0) (.negAtom 0)) = true ∧
      figure29.CutAcyclic ∧ figure29.CorrectMIX = false :=
  ⟨by decide, by decide, cutAcyclic_of_cuts_nil rfl, figure29_not_correctMIX⟩

/-! ## The located vicious circle -/

section Located

open LocatedDenotationalCutExamples AxiomRealisationExamples

/-- The axiom star on `s₀, s₁` and the cut star on the same two sites. -/
def vicious : List (End × End) :=
  [((true, axiomSite 0), (true, axiomSite 1)), ((false, axiomSite 0), (false, axiomSite 1))]

theorem vicious_nodup : (ends vicious).Nodup := by decide

/-- **Cyclic**: the two stars are linked twice, at `s₀` and at `s₁`. -/
theorem vicious_not_acyclic : ¬ DependencyAcyclic (ofEnds vicious) selectStable := by
  refine not_dependencyAcyclic_of_parallel (i := 0) (j := 1) (p := 0) (q := 0) (q' := 1) (p' := 1)
    (by decide) (by rw [rayRef_ofEnds]; rfl) (by rw [rayRef_ofEnds]; rfl) ?_
    (by rw [rayRef_ofEnds]; rfl) (by rw [rayRef_ofEnds]; rfl) ?_
  · exact dual_endRay_iff.mpr rfl
  · exact dual_endRay_iff.mpr rfl

/-- **Not finitely many classes**, by #238/#292's characterisation under at most one partner. -/
theorem vicious_not_finiteClasses : ¬ (ofEnds vicious).FiniteClasses selectStable := by
  have hloc : stableLocations.LocatedAt (fun _ => True) selectStable (ofEnds vicious) :=
    locatedAt_ofEnds fun _ _ => trivial
  rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    (supportBelow_ofEnds _) (atMostOnePartner_ofEnds vicious_nodup) hloc.renamingLinked]
  exact vicious_not_acyclic

end Located

end TranscendentalSyntax.MLL.CutNormalFormExamples
