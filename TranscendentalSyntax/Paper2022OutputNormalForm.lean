import TranscendentalSyntax.Paper2022RetainedEdgeScopeTransport
import TranscendentalSyntax.Paper2022ReverseScopeObstruction

/-!
# Track A2 — canonical normalization of principal free-ray instances

The concrete new-to-old map τ has a section S through the fused 2022
vertex, but is not generally injective. Thus the right comparison
object is a canonical *representative* of each τ-equivalence class,
NOT an alleged invertible global alpha-renaming.

The main theorem here strengthens the previous source common-instance
result. It proves that a SINGLE instance of a principal new-diagram
output family is literally the S-image of the old principal output
family in the genuinely contracted scope, for EVERY genuine free port.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Fused-vertex normal form P = S ∘ τ for a NEW-scoped term.
The operation does not assume any chosen principal global solution. -/
noncomputable def DiagramOver.paper2022ScopeProject
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :=
  δ.paper2022OldReembed e₀
    (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t)

/-- Projection is invisible after evaluating via the exact source
scope-back; this is NOT invertibility of τ. -/
theorem DiagramOver.paper2022ScopeProject_back
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (δ.paper2022ScopeProject e₀ u t) =
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t :=
  δ.paper2022OldReembed_scopeBack e₀ u _

/-- Every old-scoped term is fixed after embedding then projecting. -/
theorem DiagramOver.paper2022ScopeProject_reembed
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.paper2022ScopeProject e₀ u (δ.paper2022OldReembed e₀ t) =
      δ.paper2022OldReembed e₀ t := by
  unfold DiagramOver.paper2022ScopeProject
  rw [δ.paper2022OldReembed_scopeBack e₀ u t]

/-- The normalization operation is idempotent on ALL coloured terms. -/
theorem DiagramOver.paper2022ScopeProject_idempotent
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    δ.paper2022ScopeProject e₀ u
      (δ.paper2022ScopeProject e₀ u t) =
    δ.paper2022ScopeProject e₀ u t := by
  apply δ.paper2022ScopeProject_reembed e₀ u

/-- Exact kernel description. Two new terms are indistinguishable
to τ IF AND ONLY IF their canonical fused normal forms are equal.
This kernel quotient is mathematically specified, not a discretionary
collapse of actual free-ray occurrences. -/
theorem DiagramOver.paper2022ScopeProject_kernel
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (a b : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) a =
      ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) b
    ↔ δ.paper2022ScopeProject e₀ u a =
        δ.paper2022ScopeProject e₀ u b := by
  constructor
  · intro h
    exact congrArg (δ.paper2022OldReembed e₀) h
  · intro h
    have hh := congrArg
      (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)) h
    rwa [δ.paper2022ScopeProject_back e₀ u a,
      δ.paper2022ScopeProject_back e₀ u b] at hh

/-- Fused normal forms are exactly the terms reembedded from the old
scope: this is an intrinsic support restriction on the new term algebra. -/
theorem DiagramOver.paper2022ScopeProject_fixed_iff_reembedded
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    δ.paper2022ScopeProject e₀ u t = t ↔
      ∃ old : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
        δ.paper2022OldReembed e₀ old = t := by
  constructor
  · intro h
    exact ⟨ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t, h⟩
  · rintro ⟨old, rfl⟩
    exact δ.paper2022ScopeProject_reembed e₀ u old

/-- On fixed points of the fused normal-form projector the otherwise
noninjective τ is injective. This is the precise algebraic scope on
which τ and S are mutual inverse maps. -/
theorem DiagramOver.paper2022ScopeBack_injective_on_fixed
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (a b : ScopedTerm σ
      (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (ha : δ.paper2022ScopeProject e₀ u a = a)
    (hb : δ.paper2022ScopeProject e₀ u b = b)
    (heq : ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) a =
      ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) b) :
    a = b := by
  have h := (δ.paper2022ScopeProject_kernel e₀ u a b).mp heq
  calc
    a = δ.paper2022ScopeProject e₀ u a := ha.symm
    _ = δ.paper2022ScopeProject e₀ u b := h
    _ = b := hb

/-- Source-strengthened A2 theorem: there is ONE NEW-scoped μ
simultaneously specialising all actual principal residual outputs
to the LITERAL fused-variable encoding of their old principal values.

In contrast with the earlier common-instance theorem, the result
takes place entirely in the new term algebra, *before* applying τ.
The equivalence of the output family with its old one remains
one-way: μ need not be invertible or principal. -/
theorem DiagramOver.paper2022Principal_actualisation_fusedNormalForm
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.subst μ (ν.actualisation q) =
          δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p) := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let lifted := δ.paper2022LiftRemainder e₀ u r.substitution
  have hlift : ∀ e, ScopedEquation.Satisfied lifted (Δ.underlyingEquation e) :=
    δ.paper2022LiftRemainder_solves hi ho hc e₀ u
      r.substitution (δ.paper2022Remainder_edgeAdequacy hi ho hc e₀ u r)
  obtain ⟨μ, hfactor⟩ := ν.principal lifted hlift
  refine ⟨μ, ?_⟩
  intro p
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  have hcomp (t : ScopedTerm σ (Fin Δ.diagram.presentation.graph.vertexCount)) :
      ScopedTerm.subst μ (ScopedTerm.subst ν.substitution t) =
        ScopedTerm.subst lifted t := by
    rw [ScopedTerm.subst_comp]
    have hf : (fun w x => ScopedTerm.subst μ (ν.substitution w x)) =
        lifted := by
      funext w x
      exact (hfactor w x).symm
    rw [hf]
    rfl
  change ScopedTerm.subst μ
      (ScopedTerm.subst ν.substitution (Δ.freeRayTerm q)) =
    δ.paper2022OldReembed e₀
      ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p)
  calc
    _ = ScopedTerm.subst lifted (Δ.freeRayTerm q) :=
          hcomp _
    _ = δ.paper2022OldReembed e₀
          (ScopedTerm.subst r.substitution
            (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
              (Δ.freeRayTerm q))) :=
          δ.paper2022LiftRemainder_term e₀ u r.substitution _
    _ = δ.paper2022OldReembed e₀
          (ScopedTerm.subst r.substitution
            (ScopedTerm.subst u.substitution (δ.freeRayTerm p))) :=
          congrArg (fun t => δ.paper2022OldReembed e₀
            (ScopedTerm.subst r.substitution t))
            (δ.paper2022ScopeBack_actualFreeRay hi ho hc e₀ u p)
    _ = _ := congrArg (δ.paper2022OldReembed e₀)
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
        δ e₀ u r p).symm

end TranscendentalSyntax.SourceStellar
