import Calibration.StellarCorrectnessExamples
import TranscendentalSyntax.StellarCorrectnessMix

/-!
# Reattaching a detached cycle

Calibrations of `StellarCorrectnessMix` (#135: the MLL+MIX criterion read on sets of entries) on
#240's `detached`, the axioms `(0, 1)` and `(2, 3)`, the tensor `4 = 0 ⊗ 1` and the par
`5 = 2 ⅋ 4`, labelled `⊢ Y⊥, Y ⅋ (X ⊗ X⊥)`.

- **Switched to keep `2`**, the par detaches the cycle `0, 1, 4` from the conclusions, and the
  test beside its vehicle has finitely many entries (#240's
  `StellarCorrectnessExamples.detached_orthogonalFin`).
- **Switched to keep `4`**, the par reattaches it. The cycle is still a cycle
  (`attached_cycle`): the axiom from `0` to `1`, the tensor's edge from `1` to `4`, and its edge
  from `4` back to `0`. And `4` reaches the conclusion `5` by the par's edge (`attached_reach`).
  So that test has infinitely many entries (`attached_not_orthogonalFin`), by
  `ProofStructure.not_orthogonalFin_of_cycle_reach`. This is the switching that
  `ProofStructure.chainChoices` builds from the cycle's vertex `4`, whose label `X ⊗ X⊥` is the
  cycle's largest (`attached_chainChoices`).
- **So `detached` fails the criterion on sets** (`detached_not_mix_on_sets`), directly from the
  switching `[true]`, whose test and vehicle exist by #222, without the general criterion. It
  agrees with the criterion, since `detached` fails `CorrectMIX` (#240's
  `detached_not_correctMIX`, `detached_not_mix_on_sets_iff`).

Scope: as in `StellarCorrectnessMix`: the ray-injective reconstruction, with entries under `hMGU`.
-/

namespace TranscendentalSyntax.MLL.StellarCorrectnessMixExamples

open SourceStellar ProofStructure StellarCorrectnessExamples

/-- **The switching graph that keeps `4`**: the axioms' edges `(0, 1)` and `(2, 3)`, the tensor's
edges `(4, 0)` and `(4, 1)`, and the par's edge `(5, 4)`. -/
abbrev attached : SwitchingGraph 6 := detached.switching [true]

/-- **The cycle `0, 1, 4`**: the axiom's edge from `0` to `1`, the tensor's edge `(4, 1)` from
`1` to `4`, and its edge `(4, 0)` from `4` to `0`. -/
def attachedCycle : List attached.Dart :=
  [(⟨0, by decide⟩, false), (⟨3, by decide⟩, true), (⟨2, by decide⟩, false)]

/-- **It is a cycle of the switching graph that keeps `4`.** -/
theorem attached_cycle :
    DartCycle attached.tail attached.head attached.Backtracks attachedCycle := by
  refine ⟨by simp [attachedCycle], ?_, by decide,
    by simp [attachedCycle, SwitchingGraph.Backtracks, SwitchingGraph.reverse]⟩
  exact .cons (by decide) (by simp [SwitchingGraph.Backtracks, SwitchingGraph.reverse])
    (.cons (by decide) (by simp [SwitchingGraph.Backtracks, SwitchingGraph.reverse]) (.single _))

/-- **The switching that keeps the chain below `4`** keeps `4`: the par's right premise is `4`
itself. -/
theorem attached_chainChoices : detached.chainChoices 4 [false] = [true] := by
  simp [chainChoices, detached, OnChain.refl]

/-- **`4` reaches the conclusion `5`**, by the par's edge. -/
theorem attached_reach : attached.Reach 4 5 :=
  .step (g := attached) (⟨4, by decide⟩, true) (.refl 5)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The switching that keeps `4` has infinitely many entries**: its cycle reaches the
conclusion `5`, whose root is a free ray. -/
theorem attached_not_orthogonalFin {R V : RawConstellation signature}
    (hR : detached.test? [true] = some R) (hV : detached.testVehicle? = some V) :
    ¬ OrthogonalFin hMGU selectCT R V :=
  not_orthogonalFin_of_cycle_reach hMGU detached_wellFormed detached_cutFree hR hV attached_cycle
    (x := 4) (by decide) (by rw [detached_conclusions]; decide) attached_reach

/-- **`detached` fails the MLL+MIX criterion on sets of entries**: the switching `[true]`, whose
test and vehicle exist by #222, has infinitely many entries (`attached_not_orthogonalFin`).
This does not go through `correctMIX_iff_orthogonalFin`; that theorem agrees, since
`detached` is not MLL+MIX-correct (`detached_not_mix_on_sets_iff`). -/
theorem detached_not_mix_on_sets :
    ¬ ∀ (choices : List Bool) (R V : RawConstellation signature),
      detached.test? choices = some R → detached.testVehicle? = some V →
        OrthogonalFin hMGU selectCT R V := fun h => by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (test?_isSome detached_wellFormed detached_wellTyped (choices := [true]) rfl)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (testVehicle?_isSome detached_wellFormed detached_wellTyped)
  exact attached_not_orthogonalFin hMGU hR hV (h [true] R V hR hV)

/-- **The same through the general criterion**: `detached` is not MLL+MIX-correct, so
`correctMIX_iff_orthogonalFin` gives the failure too. -/
theorem detached_not_mix_on_sets_iff :
    ¬ ∀ (choices : List Bool) (R V : RawConstellation signature),
      detached.test? choices = some R → detached.testVehicle? = some V →
        OrthogonalFin hMGU selectCT R V := fun h => by
  have hmix := (correctMIX_iff_orthogonalFin hMGU detached_wellFormed detached_cutFree
    detached_wellTyped).mpr h
  rw [detached_not_correctMIX] at hmix
  exact Bool.false_ne_true hmix

end TranscendentalSyntax.MLL.StellarCorrectnessMixExamples
