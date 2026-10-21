import Calibration.ContextualSharingCensus

/-!
# Portwise shape: forgetting which rays share a variable

An experiment, not a source notion. The *portwise shape* of a star renames
every variable of each ray to `0`, one ray at a time. It is not α-equivalence
(ES2022 Convention 2.5, thesis §48.12): it forgets which rays share a variable.

The two centres of `Calibration.ContextualSharingCensus`, `[+p(X), +q(X), c]`
and `[+p(X), +q(Y), c]`, have the same portwise shape (`portwiseShape_centre`),
but they are not α-equivalent (`centre_not_alphaEq`). Tested by
`[−p(a)] + [−q(b)]`, the first has an empty ray-injective execution and the
second has one class. So whether the execution has a class does not factor
through the portwise shape (`execution_not_portwise`).

`Experiments.ContextualSharingCounterexample` makes the same point for bare
equation systems, comparing the values at each port one at a time. This module
makes it for stars and their execution.

Adapted from #69 (Track D, issue #64), whose `ContextualPortSharing` stated the
interface's failure for the two links' equations.
-/

namespace TranscendentalSyntax.SourceStellar.PortwiseShape

open ContextualSharingCensus

/-- The **portwise shape** of a star: every variable of every ray renamed to
`0`. -/
def portwiseShape {σ : Signature} {n : Nat} (s : Star σ n) : Star σ n :=
  renameStar (fun _ => 0) s

/-- **The two centres have the same portwise shape.** -/
theorem portwiseShape_centre : portwiseShape (centre true) = portwiseShape (centre false) := by
  funext i
  obtain ⟨k, hk⟩ := i
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => exact absurd h (by omega)

/-- **They are not α-equivalent**: one renaming cannot send `X` to both `X`
and `Y`. -/
theorem centre_not_alphaEq : ¬ AlphaEq (centre true) (centre false) := by
  rintro ⟨ρ, h⟩
  have h0 := congrFun h (0 : Fin 3)
  have h1 := congrFun h (1 : Fin 3)
  have hx0 : ρ.forward 0 = 0 := by
    have := congrFun (eq_of_heq (Term.app.inj h0).2) ⟨0, by decide⟩
    injection this
  have hx1 : ρ.forward 0 = 1 := by
    have := congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, by decide⟩
    injection this
  rw [hx0] at hx1
  cases hx1

/-- **Whether the execution has a class does not factor through the portwise
shape**: no predicate of the centre's portwise shape says, for both centres,
whether the execution against `[−p(a)] + [−q(b)]` has a class. -/
theorem execution_not_portwise :
    ¬ ∃ F : Star σ 3 → Prop, ∀ share : Bool,
      (F (portwiseShape (centre share)) ↔
        Nonempty (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ share)) C)) := by
  rintro ⟨F, hF⟩
  have h := (hF false).mpr ⟨independentClass⟩
  rw [← portwiseShape_centre] at h
  obtain ⟨d⟩ := (hF true).mp h
  exact shared_no_class d

end TranscendentalSyntax.SourceStellar.PortwiseShape
