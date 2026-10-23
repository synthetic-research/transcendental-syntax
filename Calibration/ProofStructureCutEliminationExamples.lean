import Calibration.ProofStructurePerCutExamples
import TranscendentalSyntax.ProofStructureCutElimination

/-!
# Cut elimination of Example 4.20, simulated by execution

A calibration of `ProofStructureCutElimination` (#135, ES2022 Thm 4.19), with ES2022's
numbering of positions (position `0` is unused), as in `ProofStructureExamples`.

- **The reduction.** Example 4.20 (`ProofStructureExamples.example420`) has the axioms
  `(1, 2)`, `(3, 4)` and `(5, 6)`, the par `7 = 1 ⅋ 2`, the tensor `8 = 4 ⊗ 5` and the cut
  `(7, 8)`. A ⊗/⅋ step and two ax/cut steps reduce it to the single axiom `(3, 6)` with no
  cut (`example420_reduces₃`, `example420₃_cuts`), whose vehicle is
  `[+c.p₃(X), +c.p₆(X)]` (`example420₃_vehicle`, by `rfl`).
- **Thm 4.19 for it** (`example420_cutElimination`): the execution of Example 4.20's
  computational content `[+c.p₇(l·X), +c.p₇(r·X)] + [+c.p₃(X), +c.p₈(l·X)]
  + [+c.p₈(r·X), +c.p₆(X)] + [−c.p₇(X), −c.p₈(X)]`
  (`ProofStructurePerCutExamples.content420`) for `{±c}` has exactly one distinct entry,
  the star `[+c.p₃(X), +c.p₆(X)]` of the normal form's axiom, up to α and reindexing. As
  sets of entries: how many classes produce it is not computed. Nothing is
  computed by hand: the general theorem chains Lemma 4.18's ⊗/⅋ case
  (`ProofStructureTensorPar`) and ax/cut case (#212) along the three steps, and ends with
  the cut-free structure's execution.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, as sets of
entries.
-/

namespace TranscendentalSyntax.MLL.ProofStructureCutEliminationExamples

open SourceStellar ProofStructure ProofStructureExamples ProofStructurePerCutExamples

/-- A ray `±c.p_v(path · X)`. -/
private def ray {n : Nat} (positive : Bool) (v : Fin n) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-- **Example 4.20 reduces to the axiom `(3, 6)`**, in three cut steps. -/
theorem example420_reduces₃ : CutStep.Reduces example420 example420₃ :=
  let ⟨s₁, s₂, s₃⟩ := example420_reduces
  .head s₁ (.head s₂ (.head s₃ (.refl _)))

/-- Its normal form has no cut. -/
theorem example420₃_cuts : example420₃.cuts = [] := by decide

/-- **The vehicle of its normal form is `[+c.p₃(X), +c.p₆(X)]`.** -/
theorem example420₃_vehicle :
    example420₃.vehicle? = some (RawConstellation.ofList
      [binaryStar (ray true (3 : Fin 9) []) (ray true (6 : Fin 9) [])]) := rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19 for Example 4.20, as sets of entries**: the execution of its
computational content for `{±c}` has exactly one distinct entry, the star
`[+c.p₃(X), +c.p₆(X)]` of its normal form's axiom. How many classes produce it is not
computed. -/
theorem example420_cutElimination :
    rayInjectiveExecutionEntries hMGU content420 selectC = fun s =>
      s = Quotient.mk _ (binaryStar (ray true (3 : Fin 9) []) (ray true (6 : Fin 9) [])) := by
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU
    example420_computationalContent example420_reduces₃ example420₃_cuts
  rw [example420₃_vehicle] at hV
  obtain rfl := Option.some.inj hV
  rw [e]
  funext s
  apply propext
  rw [RawConstellation.starEntries_ofList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_singleton.mp ha]
  · rintro rfl
    exact ⟨_, List.mem_singleton_self _, rfl⟩

end TranscendentalSyntax.MLL.ProofStructureCutEliminationExamples
