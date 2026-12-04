import Calibration.CyclicCoversExamples
import TranscendentalSyntax.TrefoilMeasurement

/-!
# No class and infinitely many: one finite class count or zero

A calibration of `TrefoilMeasurement` (#58, D3), after the review of #583 (§2):
`RawConstellation.finiteClassCountOrZero` is `0` both for a constellation with no class and for
one with infinitely many. The predicate `RawConstellation.HasClassCount` tells the two apart; the
measurement does not.

- **A count is a finite indexing** (`finiteClasses_of_hasClassCount`): `Fin n` in bijection with
  the classes lists them all. With `RawConstellation.FiniteClasses.hasClassCount`, some count
  exists exactly when the classes are finitely many.
- **The empty constellation has `0` classes** (`empty_hasClassCount`), as it has none
  (`not_class_empty`), so its measurement is `0` (`empty_finiteClassCountOrZero`).
- **#207's loop has no count** (`loop_not_hasClassCount`): #202's `[+b(X), −b(X)]` with `{±b}`
  lies in infinitely many correct saturated classes, the covers of its loop
  (`CyclicCoversExamples.loop_not_finiteClasses`). Its measurement is `0` too
  (`loop_finiteClassCountOrZero`).
- **So the two differ at the predicate level and share the measurement**
  (`empty_loop_shareMeasurement`), and no property of the measurement's value holds exactly of
  the constellations with finitely many classes (`finiteClasses_not_recovered`): it cannot recover
  the finiteness observation.

Scope: the library's ray-injective correct saturated classes, in `PreExecutionCounterexample`'s
signature, with the selection `{±b}`. No execution is involved. A calibration for #58 (D3).
-/

namespace TranscendentalSyntax.SourceStellar.TrefoilMeasurementExamples

open PreExecutionCounterexample (σ)
open UniquePartnersExamples (Φloop Sb)

/-- **A count gives finitely many classes**: listing `Fin n` through the bijection lists every
class. -/
theorem finiteClasses_of_hasClassCount {τ : Signature} {Φ : RawConstellation τ}
    {A : Bool → Nat → Prop} {n : Nat} (h : Φ.HasClassCount A n) : Φ.FiniteClasses A :=
  let ⟨f⟩ := h
  ⟨(List.finRange n).map f.backward, fun d => by
    rw [← f.leftInv d]
    exact List.mem_map_of_mem (List.mem_finRange _)⟩

/-! ## No class -/

/-- **The empty constellation has `0` classes**, for every selection: it has none
(`not_class_empty`). -/
theorem empty_hasClassCount (A : Bool → Nat → Prop) :
    (emptyConstellation σ).HasClassCount A 0 :=
  ⟨{ forward := fun d => (not_class_empty A d).elim
     backward := Fin.elim0
     leftInv := fun d => (not_class_empty A d).elim
     rightInv := fun i => i.elim0 }⟩

/-- **So its finite class count or zero is `0`.** -/
theorem empty_finiteClassCountOrZero (A : Bool → Nat → Prop) :
    (emptyConstellation σ).finiteClassCountOrZero A = 0 :=
  RawConstellation.finiteClassCountOrZero_eq (empty_hasClassCount A)

/-! ## Infinitely many classes -/

/-- **#207's loop has no count**: a count would give finitely many classes, and it has
infinitely many (`CyclicCoversExamples.loop_not_finiteClasses`). -/
theorem loop_not_hasClassCount (n : Nat) : ¬ Φloop.HasClassCount Sb n :=
  fun h => CyclicCoversExamples.loop_not_finiteClasses (finiteClasses_of_hasClassCount h)

/-- **So its finite class count or zero is `0` too**, the value when there is no count. -/
theorem loop_finiteClassCountOrZero : Φloop.finiteClassCountOrZero Sb = 0 := by
  have hex : ¬ ∃ n, Φloop.HasClassCount Sb n := fun ⟨n, h⟩ => loop_not_hasClassCount n h
  unfold RawConstellation.finiteClassCountOrZero
  rw [dite_eq_right hex]

/-! ## The predicate tells them apart; the measurement does not -/

/-- **No class and infinitely many share the measurement**: the empty constellation has the
count `0`, #207's loop has none, and their finite class counts or zero are equal. -/
theorem empty_loop_shareMeasurement :
    (emptyConstellation σ).HasClassCount Sb 0 ∧ (∀ n, ¬ Φloop.HasClassCount Sb n) ∧
      (emptyConstellation σ).finiteClassCountOrZero Sb = Φloop.finiteClassCountOrZero Sb :=
  ⟨empty_hasClassCount Sb, loop_not_hasClassCount,
    (empty_finiteClassCountOrZero Sb).trans loop_finiteClassCountOrZero.symm⟩

/-- **The measurement cannot recover the finiteness observation**: no property of its value holds
exactly of the constellations with finitely many classes. -/
theorem finiteClasses_not_recovered :
    ¬ ∃ P : Nat → Prop, ∀ Φ : RawConstellation σ,
      Φ.FiniteClasses Sb ↔ P (Φ.finiteClassCountOrZero Sb) := by
  rintro ⟨P, hP⟩
  have h0 := (hP (emptyConstellation σ)).mp
    (finiteClasses_of_hasClassCount (empty_hasClassCount Sb))
  rw [empty_finiteClassCountOrZero, ← loop_finiteClassCountOrZero] at h0
  exact CyclicCoversExamples.loop_not_finiteClasses ((hP Φloop).mpr h0)

end TranscendentalSyntax.SourceStellar.TrefoilMeasurementExamples
