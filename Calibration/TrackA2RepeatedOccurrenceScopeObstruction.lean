import TranscendentalSyntax.Paper2022ReverseScopeObstruction
import Calibration.RepeatedOccurrenceFreeRays

namespace TranscendentalSyntax.SourceStellar

/-- The published three-occurrence, two-edge, connected and
ray-injective source fixture has a genuinely untouched vertex after
selecting edge 0. Thus ANY mathematically principal unifier of that
selected underlying source edge gives a noninjective back map.

The fixture has repeated source templates. This is NOT a claim about
non-equivalence of its two principal *output families*. -/
theorem RepeatedOccurrenceFreeRays.selectedFirst_scopeBack_not_injective
    (u : ScopedEquation.PrincipalUnifier
      (RepeatedOccurrenceFreeRays.δ.underlyingEquation (0 : Fin 2))) :
    ¬ Function.Injective
      (ScopedTerm.changeScopes
        (RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack (0 : Fin 2) u)) := by
  let old : {v : Fin RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.vertexCount //
      v ≠ RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.source (0 : Fin 2) ∧
      v ≠ RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.target (0 : Fin 2)} :=
    ⟨(2 : Fin 3), by
      change (2 : Fin 3) ≠ (0 : Fin 3) ∧
        (2 : Fin 3) ≠ (1 : Fin 3)
      decide⟩
  exact RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack_not_injective
    (0 : Fin 2) u old 0


/-- An explicitly principal selected-edge MGU of the connected
three-occurrence/two-edge fixture. Only its first edge is solved:
the OTHER old leaf occurrence remains independent at this stage. -/
noncomputable def RepeatedOccurrenceFreeRays.selectedFirstPrincipal :
    ScopedEquation.PrincipalUnifier
      (RepeatedOccurrenceFreeRays.δ.underlyingEquation (0 : Fin 2)) := by
  classical
  let μ (ρ : Signature) (v : Fin 3) (x : Nat) :
      ScopedTerm ρ (Fin 3) :=
    if v = (0 : Fin 3) ∧ x = 0 then
      ScopedTerm.var (1 : Fin 3) 0
    else ScopedTerm.var v x
  refine {
    substitution := μ _
    solves := ?_
    principal := ?_
  }
  · change ScopedTerm.app (.plain 0) (fun _ => μ _ (0 : Fin 3) 0) =
      ScopedTerm.app (.plain 0) (fun _ => μ _ (1 : Fin 3) 0)
    simp [μ]
  · intro η hη
    have h01 : η (0 : Fin 3) 0 = η (1 : Fin 3) 0 := by
      change ScopedTerm.app (.plain 0) (fun _ => η (0 : Fin 3) 0) =
        ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 3) 0) at hη
      simp only [ScopedTerm.app.injEq] at hη
      exact congrFun (eq_of_heq hη.2) (0 : Fin 1)
    refine ⟨η, ?_⟩
    intro v x
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · obtain ⟨hv, hx⟩ := h0
      subst v
      subst x
      change η (0 : Fin 3) 0 = ScopedTerm.subst η (μ _ (0 : Fin 3) 0)
      have hμ (ρ : Signature) : μ ρ (0 : Fin 3) 0 =
          (ScopedTerm.var (1 : Fin 3) 0 : ScopedTerm ρ (Fin 3)) := by
        unfold μ
        split
        · rfl
        · rename_i h
          exact False.elim (h ⟨rfl, rfl⟩)
      rw [hμ]
      exact h01
    · change η v x = ScopedTerm.subst η (μ _ v x)
      have hμ (ρ : Signature) : μ ρ v x = ScopedTerm.var v x := by
        unfold μ
        split
        · rename_i h
          exact False.elim (h0 h)
        · rfl
      rw [hμ]
      rfl

/-- An UNCONDITIONAL concrete instance: correct, connected, locally
ray-injective, repeated-template source δ, selected edge 0 with an
actual principal MGU, and untouched vertex 2. It is a checked no-go
for a global scope-renaming inverse, not for output-family equivalence. -/
theorem RepeatedOccurrenceFreeRays.concrete_scopeBack_not_injective :
    ¬ Function.Injective
      (ScopedTerm.changeScopes
        (RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack (0 : Fin 2)
          RepeatedOccurrenceFreeRays.selectedFirstPrincipal)) :=
  RepeatedOccurrenceFreeRays.selectedFirst_scopeBack_not_injective
    RepeatedOccurrenceFreeRays.selectedFirstPrincipal

end TranscendentalSyntax.SourceStellar
