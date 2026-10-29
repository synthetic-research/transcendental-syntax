import Calibration.ContextualSharingCensus

/-!
# Portwise shape: forgetting which rays share a variable

An experiment, not a source notion. Two interfaces read a star one ray at a
time, and so forget which rays share a variable:
- **per-ray α-equivalence** (`PerRayAlphaEq`): the rays at each position are
  α-equivalent on their own, with an independent permutation of the variables
  for each position;
- the **portwise shape** (`portwiseShape`), which renames every variable of
  each ray to `0`. It respects per-ray α-equivalence
  (`portwiseShape_eq_of_perRayAlphaEq`), but it also forgets which arguments of
  one ray share a variable: `[p(X, X)]` and `[p(X, Y)]` have the same shape
  (`portwiseShape_aliased`) but are not per-ray α-equivalent
  (`aliased_not_perRayAlphaEq`).

Neither is α-equivalence (ES2022 Convention 2.5, thesis §48.12), which renames a
star with one permutation shared by all its rays (`AlphaEq`), so it keeps the
variables that rays share. Per-ray α-equivalence is coarser
(`perRayAlphaEq_of_alphaEq`).

The two centres of `Calibration.ContextualSharingCensus`, `[+p(X), +q(X), c]`
and `[+p(X), +q(Y), c]`, are per-ray α-equivalent (`centre_perRayAlphaEq`), so
they have the same portwise shape (`portwiseShape_centre`), but they are not
α-equivalent (`centre_not_alphaEq`). Tested by `[−p(a)] + [−q(b)]`, the first
has an empty ray-injective execution and the second has one class. So no
predicate that respects per-ray α-equivalence says whether the execution has a
class (`execution_not_perRayAlpha`); in particular none of the portwise shape
does (`execution_not_portwise`). Nor does any say whether the centre alone is
orthogonal to the tests for ES2022 Def 5.1's `⊥^1`, counting classes (thesis
§69.4) or on sets of entries (`orthogonalOneClasses_not_perRayAlpha`,
`orthogonalOne_not_perRayAlpha`), since `ContextualSharingCensus` decides it
differently for the two centres (`sharing_decides_orthogonalOne`).

What is not claimed: nothing here is about every constellation or every
context. The statements are about these two centres and this one context.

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

/-! ## Per-ray α-equivalence -/

/-- **Per-ray α-equivalence**: the rays at each position are α-equivalent on
their own, each with its own permutation of the variables. Not a source notion:
α-equivalence (`AlphaEq`) uses one permutation for the whole star. -/
def PerRayAlphaEq {σ : Signature} {n : Nat} (s t : Star σ n) : Prop :=
  ∀ i, ∃ ρ : VariablePermutation, Term.rename ρ.forward (s i) = t i

/-- α-equivalent stars are per-ray α-equivalent: the one permutation serves each
ray. -/
theorem perRayAlphaEq_of_alphaEq {σ : Signature} {n : Nat} {s t : Star σ n}
    (h : AlphaEq s t) : PerRayAlphaEq s t :=
  let ⟨ρ, hρ⟩ := h
  fun i => ⟨ρ, congrFun hρ i⟩

/-- The portwise shape respects per-ray α-equivalence: whatever permutation a
ray is renamed by, collapsing its variables to `0` gives the same ray. -/
theorem portwiseShape_eq_of_perRayAlphaEq {σ : Signature} {n : Nat} {s t : Star σ n}
    (h : PerRayAlphaEq s t) : portwiseShape s = portwiseShape t := by
  funext i
  obtain ⟨ρ, hρ⟩ := h i
  change Term.rename (fun _ => 0) (s i) = Term.rename (fun _ => 0) (t i)
  rw [← hρ, Term.rename_comp]
  rfl

/-- The transposition of the variables `0` and `1`. -/
private def swap01 : VariablePermutation where
  forward x := if x = 0 then 1 else if x = 1 then 0 else x
  backward x := if x = 0 then 1 else if x = 1 then 0 else x
  leftInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all
  rightInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all

/-! ## Sharing within one ray -/

/-- One binary symbol `p`. -/
private def τ : Signature where
  arity := fun _ => 2
  colourable := fun _ => False

/-- `[p(X, X)]`: one ray whose two arguments share a variable. -/
def aliased : Star τ 1 := fun _ => .app (.plain 0) (fun _ => .var 0)

/-- `[p(X, Y)]`: one ray whose two arguments do not. -/
def unaliased : Star τ 1 := fun _ => .app (.plain 0) (fun j => .var j.val)

/-- **The portwise shape forgets sharing within a ray too**: `[p(X, X)]` and
`[p(X, Y)]` both have the shape `[p(0, 0)]`. -/
theorem portwiseShape_aliased : portwiseShape aliased = portwiseShape unaliased := rfl

/-- **But they are not per-ray α-equivalent**: a permutation cannot send `X` to
both `X` and `Y`. So the portwise shape is strictly coarser than per-ray
α-equivalence. -/
theorem aliased_not_perRayAlphaEq : ¬ PerRayAlphaEq aliased unaliased := by
  intro h
  obtain ⟨ρ, hρ⟩ := h 0
  have hx0 : ρ.forward 0 = 0 := by
    have := congrFun (eq_of_heq (Term.app.inj hρ).2) ⟨0, by decide⟩
    injection this
  have hx1 : ρ.forward 0 = 1 := by
    have := congrFun (eq_of_heq (Term.app.inj hρ).2) ⟨1, by decide⟩
    injection this
  rw [hx0] at hx1
  cases hx1

/-! ## The two centres -/

/-- **The two centres are per-ray α-equivalent**: `+q(X)` and `+q(Y)` are
α-equivalent on their own, and the other rays are equal. -/
theorem centre_perRayAlphaEq : PerRayAlphaEq (centre true) (centre false) := by
  intro i
  obtain ⟨k, hk⟩ := i
  match k, hk with
  | 0, _ => exact ⟨VariablePermutation.identity, rfl⟩
  | 1, _ => exact ⟨swap01, rfl⟩
  | 2, _ => exact ⟨VariablePermutation.identity, Term.rename_id _⟩
  | n + 3, h => exact absurd h (by omega)

/-- **The two centres have the same portwise shape.** -/
theorem portwiseShape_centre : portwiseShape (centre true) = portwiseShape (centre false) :=
  portwiseShape_eq_of_perRayAlphaEq centre_perRayAlphaEq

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

/-- **Whether the execution has a class is not invariant under per-ray
α-equivalence**: no predicate of the centre that respects per-ray
α-equivalence says, for both centres, whether the execution against
`[−p(a)] + [−q(b)]` has a class. -/
theorem execution_not_perRayAlpha :
    ¬ ∃ F : Star σ 3 → Prop, (∀ s t, PerRayAlphaEq s t → (F s ↔ F t)) ∧
      ∀ share : Bool, (F (centre share) ↔
        Nonempty (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ share)) C)) := by
  rintro ⟨F, hinv, hF⟩
  have h := (hF false).mpr ⟨independentClass⟩
  have h' := (hinv _ _ centre_perRayAlphaEq).mpr h
  obtain ⟨d⟩ := (hF true).mp h'
  exact shared_no_class d

/-- **Whether the execution has a class does not factor through the portwise
shape**: no predicate of the centre's portwise shape says, for both centres,
whether the execution against `[−p(a)] + [−q(b)]` has a class. A predicate of
the portwise shape respects per-ray α-equivalence. -/
theorem execution_not_portwise :
    ¬ ∃ F : Star σ 3 → Prop, ∀ share : Bool,
      (F (portwiseShape (centre share)) ↔
        Nonempty (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ share)) C)) :=
  fun ⟨F, hF⟩ => execution_not_perRayAlpha ⟨fun s => F (portwiseShape s),
    fun _ _ h => Iff.of_eq (congrArg F (portwiseShape_eq_of_perRayAlphaEq h)), hF⟩

/-- **`⊥^1` against `[−p(a)] + [−q(b)]` is not invariant under per-ray α-equivalence**,
counting classes (ES2022 Def 5.1, thesis §69.4): no predicate of the centre that respects
per-ray α-equivalence says, for both centres, whether the centre alone is orthogonal to
the tests (`ContextualSharingCensus.not_orthogonalOneClasses_shared`,
`ContextualSharingCensus.orthogonalOneClasses_independent`). -/
theorem orthogonalOneClasses_not_perRayAlpha :
    ¬ ∃ F : Star σ 3 → Prop, (∀ s t, PerRayAlphaEq s t → (F s ↔ F t)) ∧
      ∀ share : Bool, (F (centre share) ↔ OrthogonalOneClasses C (centreOnly share) tests) := by
  rintro ⟨F, hinv, hF⟩
  exact not_orthogonalOneClasses_shared ((hF true).mp
    ((hinv _ _ centre_perRayAlphaEq).mpr ((hF false).mpr orthogonalOneClasses_independent)))

/-- **The same on sets of entries**, for every `hMGU` (ES2022 Def 5.1, with Def 2.27's
execution as a set): no predicate of the centre that respects per-ray α-equivalence says,
for both centres, whether the centre alone is orthogonal to the tests for `⊥^1`. -/
theorem orthogonalOne_not_perRayAlpha
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ ∃ F : Star σ 3 → Prop, (∀ s t, PerRayAlphaEq s t → (F s ↔ F t)) ∧
      ∀ share : Bool, (F (centre share) ↔ OrthogonalOne hMGU C (centreOnly share) tests) := by
  rintro ⟨F, hinv, hF⟩
  exact not_orthogonalOne_shared hMGU ((hF true).mp
    ((hinv _ _ centre_perRayAlphaEq).mpr ((hF false).mpr (orthogonalOne_independent hMGU))))

end TranscendentalSyntax.SourceStellar.PortwiseShape
