import TranscendentalSyntax.ContractionTwoStep
import Calibration.RepeatedOccurrenceFreeRays

/-!
# Concrete two-edge regression: equal source templates, distinct outputs

The previously checked source diagram has two leaves using the SAME
source-star template and two separately FREE ray occurrences whose
template-indexed images collide. We check objective prefix admissibility
on its two actual links, and verify that both two-step contraction
orders preserve the distinct original free occurrences. The second
step's principal MGU remains a typed witness: no solver hypothesis
is silently introduced in this fixture.
-/

namespace TranscendentalSyntax.SourceStellar.TwoStepRepeatedFixture

private abbrev δ := RepeatedOccurrenceFreeRays.δ

/-- The real two-edge repeated-template source diagram satisfies the
objective-prefix restriction, with plain variable arguments. -/
theorem objective_prefix : δ.ObjectiveLinks := by
  intro e
  have he : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    have hb : e.val < 2 := e.isLt
    have hs : e.val = 0 ∨ e.val = 1 := by omega
    rcases hs with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases he with h | h
  · subst e
    refine ⟨true, 0, (by rfl),
      (fun _ => .var 0), (fun _ => .var 0),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro i
      exact PlainTerm.var 0
    · intro i
      exact PlainTerm.var 0
    · trivial
    · trivial
  · subst e
    refine ⟨true, 0, (by rfl),
      (fun _ => .var 0), (fun _ => .var 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro i
      exact PlainTerm.var 0
    · intro i
      exact PlainTerm.var 1
    · trivial
    · trivial

/-- The base repeated-template diagram is a certified valid input to
the genuine two-step objective source contraction construction. -/
theorem source_inDomain : δ.ContractionDomain :=
  ⟨RepeatedOccurrenceFreeRays.correct2022,
    RepeatedOccurrenceFreeRays.rayInjective,
    objective_prefix⟩

/-- The two free occurrences from identical source templates do not
collapse after ANY proof-carrying two-step fusion path. The indices
are real occurrence ports, not values or original source labels. -/
theorem distinct_free_after_two_steps
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction source_inDomain e₀ e₁ hne) :
    w.freePortBijection.forward
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩ ≠
    w.freePortBijection.forward
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ := by
  intro h
  have hi := congrArg w.freePortBijection.backward h
  have he :
      (⟨RepeatedOccurrenceFreeRays.pLeft,
          RepeatedOccurrenceFreeRays.left_free⟩ :
        {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) =
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ := by
    simpa only [w.freePortBijection.leftInv] using hi
  exact RepeatedOccurrenceFreeRays.distinct_free_occurrences
    (congrArg Subtype.val he)

/-- The two explicit opposite orders preserve these TWO free
occurrences separately, even though they share a source template
identity and old displayed (template,ray-position) coordinate. -/
theorem both_orders_preserve_distinct_free
    (w₀₁ : δ.TwoStepContraction source_inDomain
      (0 : Fin 2) (1 : Fin 2) (by intro he; have hh := congrArg Fin.val he; omega))
    (w₁₀ : δ.TwoStepContraction source_inDomain
      (1 : Fin 2) (0 : Fin 2) (by intro he; have hh := congrArg Fin.val he; omega)) :
    (w₀₁.freePortBijection.forward
        ⟨RepeatedOccurrenceFreeRays.pLeft,
          RepeatedOccurrenceFreeRays.left_free⟩ ≠
      w₀₁.freePortBijection.forward
        ⟨RepeatedOccurrenceFreeRays.pRight,
          RepeatedOccurrenceFreeRays.right_free⟩) ∧
    (w₁₀.freePortBijection.forward
        ⟨RepeatedOccurrenceFreeRays.pLeft,
          RepeatedOccurrenceFreeRays.left_free⟩ ≠
      w₁₀.freePortBijection.forward
        ⟨RepeatedOccurrenceFreeRays.pRight,
          RepeatedOccurrenceFreeRays.right_free⟩) :=
  ⟨distinct_free_after_two_steps w₀₁,
    distinct_free_after_two_steps w₁₀⟩

end TranscendentalSyntax.SourceStellar.TwoStepRepeatedFixture
