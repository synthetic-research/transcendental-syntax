import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.ScopedReification

/-!
# Concrete two-occurrence source-template specialisation fixture

Both diagram occurrences begin with the SAME source RawStar containing
the variable ray X. Two independent occurrence-scoped substitutions
turn that single original template ray into different fully coloured
source terms. An unchanged copy of the original template in Φ+φ
cannot realize both changed terms at the same old ray position.

This is an explicit source-syntax fixture. It is NOT an example
of a correct objective dependency diagram, nor a counterexample
to published Theorem 2.25. The substitution here is arbitrary,
not asserted to be a selected-edge principal unifier.
-/

namespace TranscendentalSyntax.SourceStellar.OccurrenceSpecialisationFixture

private def σ : Signature where
  arity := fun _ => 0
  colourable := fun _ => False

private def template : RawStar σ :=
  ⟨1, fun _ => Term.var 0⟩

private def Φ : RawConstellation σ
  | 0 => some template
  | _ + 1 => none

private def fused : RawStar σ :=
  ⟨0, Fin.elim0⟩

/-- Same original source star at two independent diagram occurrences,
both originally reading local position zero, value X. -/
private def occurrenceTemplate (_v : Fin 2) : RawStar σ := template

theorem repeated_template :
    occurrenceTemplate 0 = occurrenceTemplate 1 := rfl

/-- Instantiate the local source variable of the two occurrences
differently. This is an *arbitrary* mathematical substitution; no
claim of principality or original link correctness is made. -/
private def θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)
  | v, _ =>
      if v.val = 0 then
        .app (.plain 0) Fin.elim0
      else
        .app (.plain 1) Fin.elim0

private def substitutedRay (v : Fin 2) : Term σ :=
  (ScopedTerm.subst θ
    (ScopedTerm.fromTerm v
      ((occurrenceTemplate v).2 (0 : Fin 1)))).toSource
        (ScopeCode.forFin 2)

theorem first_substitutedRay :
    substitutedRay (0 : Fin 2) =
      Term.app (.plain 0) Fin.elim0 := by
  simp [substitutedRay, occurrenceTemplate, template, θ,
    ScopedTerm.subst, ScopedTerm.fromTerm, ScopedTerm.toSource]
  apply congrArg (Term.app (.plain 0))
  funext i
  exact Fin.elim0 i

theorem second_substitutedRay :
    substitutedRay (1 : Fin 2) =
      Term.app (.plain 1) Fin.elim0 := by
  simp [substitutedRay, occurrenceTemplate, template, θ,
    ScopedTerm.subst, ScopedTerm.fromTerm, ScopedTerm.toSource]
  apply congrArg (Term.app (.plain 1))
  funext i
  exact Fin.elim0 i

/-- Identical old source templates really CAN have distinct
source-coloured rays after per-occurrence substitution. -/
theorem two_occurrences_require_distinct_values :
    substitutedRay (0 : Fin 2) ≠
      substitutedRay (1 : Fin 2) := by
  rw [first_substitutedRay, second_substitutedRay]
  intro h
  cases h

/-- Original Φ+φ retains the *unsubstituted* old template at index 1.
It has the old variable ray X at position zero, not either
specialized ground constant at that position. -/
private def paper : RawConstellation σ :=
  sourceIndicesWithFusedStar Φ fused

private def paperRay : IndexedRay paper 1 where
  count := 1
  star := fun _ => Term.var 0
  found := rfl
  index := 0

theorem paper_ray_remains_variable :
    paperRay.value = Term.var 0 := rfl

theorem paper_cannot_host_first_value_at_old_position :
    ¬ ∃ r : IndexedRay paper 1,
      r.index.val = 0 ∧ r.value = substitutedRay (0 : Fin 2) := by
  rintro ⟨r, hpos, hvalue⟩
  have hold : r.value = Term.var 0 := by
    calc
      r.value = paperRay.value :=
        IndexedRay.value_eq_of_position r paperRay (by
          change r.index.val = 0
          exact hpos)
      _ = Term.var 0 := rfl
  have heq : (Term.var 0 : Term σ) =
      Term.app (.plain 0) Fin.elim0 := by
    calc
      Term.var 0 = r.value := hold.symm
      _ = substitutedRay (0 : Fin 2) := hvalue
      _ = Term.app (.plain 0) Fin.elim0 := first_substitutedRay
  cases heq

end TranscendentalSyntax.SourceStellar.OccurrenceSpecialisationFixture
