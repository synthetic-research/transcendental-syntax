import TranscendentalSyntax.RayInjectivity
import TranscendentalSyntax.FusionPositions

/-!
# Port survival under candidate graph-level fusion

Eng–Seiller 2022 Definition 2.16 permits a simple ray-link graph
in which distinct edges use the same *ray occurrence*. Definition 2.22
then removes both ray ports selected by the fused edge and reconnects
remaining diagram edges after merging the incident star occurrences.

Before specifying a contracted diagram, we check whether the
unfused edge identities can retain their actual indexed ray endpoints
after the two fused ports have been removed.

The construction is deliberately *not* a fusion algorithm. It proves
the precise precondition for a "literal residual" which retains every
other link and its exact old ray port, as well as a failure theorem
when a remaining edge refers to a consumed port.

This does not rule out a genuinely different source interpretation
that explicitly rewires, duplicates or eliminates residual links.
Such a rule must be sourced and stated before being formalised.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual source ray ports remaining after consuming both ports
selected by the fused edge. No term-value equality is used here. -/
def SurvivingPort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : RayPort δ.diagram.presentation.graph //
    ¬ PortUsedBy δ p e₀}

/-- Every other edge uses only surviving ray occurrences. This is
a condition on *individual edges and indexed ports*, not a
restriction on duplicate star templates or on equation solvability. -/
def FusionPortSafe (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  ∀ (e : Fin δ.diagram.presentation.graph.edgeCount),
    e ≠ e₀ →
    ∀ (p : RayPort δ.diagram.presentation.graph),
      PortUsedBy δ p e → ¬ PortUsedBy δ p e₀

/-- A witness that every remaining edge can retain its exact ray-port
endpoints as members of the surviving-port set. The two equalities
prevent remapping an invalid endpoint to a convenient different ray. -/
structure LiteralFusionPortTrace (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) where
  left : (e : {e : Fin δ.diagram.presentation.graph.edgeCount // e ≠ e₀}) →
    SurvivingPort δ e₀
  right : (e : {e : Fin δ.diagram.presentation.graph.edgeCount // e ≠ e₀}) →
    SurvivingPort δ e₀
  left_eq : ∀ e, (left e).val = δ.diagram.presentation.leftPort e.val
  right_eq : ∀ e, (right e).val = δ.diagram.presentation.rightPort e.val

/-- A literal residual endpoint assignment is possible exactly when
no remaining edge uses either of the two consumed ray occurrences.
This is independent of the source unification problem. -/
theorem literalFusionPortTrace_iff_safe
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    Nonempty (LiteralFusionPortTrace δ e₀) ↔ FusionPortSafe δ e₀ := by
  constructor
  · rintro ⟨t⟩
    intro e hne p hp
    rcases hp with hleft | hright
    · intro hused
      have h := (t.left ⟨e, hne⟩).property
      rw [t.left_eq ⟨e, hne⟩] at h
      exact h (hleft.symm ▸ hused)
    · intro hused
      have h := (t.right ⟨e, hne⟩).property
      rw [t.right_eq ⟨e, hne⟩] at h
      exact h (hright.symm ▸ hused)
  · intro hs
    exact ⟨{
      left := fun e =>
        ⟨δ.diagram.presentation.leftPort e.val,
          hs e.val e.property _ (Or.inl rfl)⟩
      right := fun e =>
        ⟨δ.diagram.presentation.rightPort e.val,
          hs e.val e.property _ (Or.inr rfl)⟩
      left_eq := by intro e; rfl
      right_eq := by intro e; rfl
    }⟩

/-- 2020 ray-injectivity guarantees literal port survival for every
edge chosen for fusion. The permissive 2022 simple-link condition
does not imply this property. -/
theorem fusionPortSafe_of_rayInjective
    (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    FusionPortSafe δ e₀ := by
  intro e hne p he hselected
  exact hne (hi p e e₀ he hselected)

/-- Exact equivalence of admissibility and **uniform port safety**
for the literal contraction reading. Every link may be chosen as
the consumed edge while retaining the remaining link-port
assignments exactly if and only if no ray occurrence is linked by
two distinct edges.

This theorem is solely about residual *port survival*, not the
existence of a valid fused graph with propagated substitutions. -/
theorem all_fusionPortSafe_iff_rayInjective
    (δ : DiagramOver Ψ A) :
    (∀ e₀ : Fin δ.diagram.presentation.graph.edgeCount,
      FusionPortSafe δ e₀) ↔ DiagramRayInjective δ := by
  constructor
  · intro hs p e f he hf
    by_cases hne : e = f
    · exact hne
    · exact False.elim ((hs f e hne p he) hf)
  · intro hi e₀
    exact fusionPortSafe_of_rayInjective δ hi e₀

/-- Contrapositive obstruction: a distinct link sharing a consumed
ray makes *any* literal port-preserving residual impossible. -/
theorem no_literalFusionPortTrace_of_shared
    (δ : DiagramOver Ψ A)
    (e₀ e : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e ≠ e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hother : PortUsedBy δ p e)
    (hconsumed : PortUsedBy δ p e₀) :
    ¬ Nonempty (LiteralFusionPortTrace δ e₀) := by
  intro ht
  exact ((literalFusionPortTrace_iff_safe δ e₀).mp ht
    e hne p hother) hconsumed

end TranscendentalSyntax.SourceStellar
