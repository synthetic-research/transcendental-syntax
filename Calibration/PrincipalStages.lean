import TranscendentalSyntax.EquationReduction

/-!
# Solving in stages

Calibrations of `ScopedEquation.PrincipalFamilySolution.compose` and
`ScopedEquation.PrincipalFamilySolution.solvable_sum_iff` (#135, gate 5), with
one unary symbol `f` and one constant `c`, in one scope with the variables `X`
(`0`) and `Y` (`1`):
- **Solutions compose.** Solving `X = f(Y)` first (`solveX`) and then `Y = c`
  with that solution substituted (`solveY`) solves both at once, sending `X` to
  `f(c)` and `Y` to `c` (`compose_X`, `compose_Y`).
- **Unsolvability is found in stages.** With `X = c` instead of `Y = c`, the
  second stage asks `f(Y) = c`, which has no solution, so neither has the whole
  family (`stages_unsolvable`).
-/

namespace TranscendentalSyntax.SourceStellar.PrincipalStages

/-- A unary symbol `f` (`0`) and a constant `c` (`1`), both plain. -/
def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun _ => False

/-- `f(t)`. -/
def f (t : ScopedTerm σ Unit) : ScopedTerm σ Unit := .app (.plain 0) (fun _ => t)

/-- `c`. -/
def c : ScopedTerm σ Unit := .app (.plain 1) Fin.elim0

/-- A substitution leaves `c` as it is. -/
private theorem subst_c (θ : Unit → Nat → ScopedTerm σ Unit) : ScopedTerm.subst θ c = c :=
  congrArg (ScopedTerm.app (.plain 1)) (funext fun i => Fin.elim0 i)

/-- `X`. -/
def X : ScopedTerm σ Unit := .var () 0

/-- `Y`. -/
def Y : ScopedTerm σ Unit := .var () 1

/-- `X = f(Y)`. -/
def firstStage : Unit → ScopedEquation σ Unit := fun _ => ⟨X, f Y⟩

/-- `Y = c`. -/
def secondStage : Unit → ScopedEquation σ Unit := fun _ => ⟨Y, c⟩

/-- `X = c`. -/
def clashStage : Unit → ScopedEquation σ Unit := fun _ => ⟨X, c⟩

/-- **The principal solution of `X = f(Y)`**: `X ↦ f(Y)`, every other variable
kept. Every solution is an instance of it, by itself. -/
def solveX : ScopedEquation.PrincipalFamilySolution firstStage where
  substitution := fun _ x => if x = 0 then f Y else .var () x
  solves := fun _ => rfl
  principal := by
    intro η hη
    refine ⟨η, fun v x => ?_⟩
    cases v
    by_cases hx : x = 0
    · subst hx
      exact hη ()
    · change η () x = ScopedTerm.subst η (if x = 0 then f Y else .var () x)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
      rfl

/-- **The principal solution of `Y = c`, after `X ↦ f(Y)`** (which leaves the
equation as it is): `Y ↦ c`, every other variable kept. -/
def solveY : ScopedEquation.PrincipalFamilySolution
    (fun e => (secondStage e).substitute solveX.substitution) where
  substitution := fun _ x => if x = 1 then c else .var () x
  solves := fun _ => by
    change ScopedTerm.subst _ (ScopedTerm.subst solveX.substitution Y) =
      ScopedTerm.subst _ (ScopedTerm.subst solveX.substitution c)
    rw [subst_c, subst_c]
    rfl
  principal := by
    intro η hη
    refine ⟨η, fun v x => ?_⟩
    cases v
    by_cases hx : x = 1
    · subst hx
      have h := hη ()
      change ScopedTerm.subst η (ScopedTerm.subst solveX.substitution Y) =
        ScopedTerm.subst η (ScopedTerm.subst solveX.substitution c) at h
      rw [subst_c, subst_c] at h
      exact h.trans (subst_c η).symm
    · change η () x = ScopedTerm.subst η (if x = 1 then c else .var () x)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
      rfl

/-- **Solving in stages sends `X` to `f(c)`.** -/
theorem compose_X : (solveX.compose solveY).substitution () 0 = f c := rfl

/-- **And `Y` to `c`.** -/
theorem compose_Y : (solveX.compose solveY).substitution () 1 = c := rfl

/-- **`X = f(Y)` with `X = c` has no solution, as the second stage shows**: after
`X ↦ f(Y)`, `X = c` becomes `f(Y) = c`, whose two sides have different heads. -/
theorem stages_unsolvable :
    ¬ ∃ η : Unit → Nat → ScopedTerm σ Unit,
      ∀ e, ScopedEquation.Satisfied η (Sum.elim firstStage clashStage e) := by
  rw [solveX.solvable_sum_iff]
  rintro ⟨μ, hμ⟩
  have h := hμ ()
  change ScopedTerm.app (.plain 0) _ = ScopedTerm.app (.plain 1) _ at h
  injection h with hhead
  injection hhead with hf
  exact absurd hf (by decide)

end TranscendentalSyntax.SourceStellar.PrincipalStages
