import TranscendentalSyntax.Paper2022ResidualIncidence
import TranscendentalSyntax.ObjectiveFusionSolvability

/-!
# A *single* residual solution for the occurrence-expanded objective source

Eng–Seiller's 2022 correctness requires a common solution of ALL
residual edge equations; independent residual Dual witnesses do not
imply correctness. The canonical occurrence-expanded source from
#42 reifies every residual ray into one common old-scope variable
namespace. We use the common continuation unifier obtained from the
principal source equation fusion, and then inject its Nat terms into
one residual graph scope. No extra graph/source solution is assumed.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Lifting the same source Nat substitution at every scope maps the
reification of ANY original source term to its substituted image at
one fixed output scope. This retains the sharing of variables that
occurs across different residual vertices. -/
theorem ScopedTerm.subst_fromTerm_constant
    {σ : Signature} {ι : Type}
    (η : Nat → Term σ) (root v : ι) (t : Term σ) :
    ScopedTerm.subst (fun _ x => ScopedTerm.fromTerm root (η x))
      (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm root (Term.subst η t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun _ x => ScopedTerm.fromTerm root (η x))
            (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.fromTerm root (Term.subst η (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Genuine correctness, not merely per-edge Dual: ALL equations of
the #42 occurrence-expanded canonical objective residual are solved
by a single substitution, constructed from the one shared remainder
unifier of the original problem after the selected MGU. -/
theorem DiagramOver.objectiveCanonicalResidual_correct2022
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectiveCanonicalResidualDiagramOver hi ho hc e₀ u).correct2022 := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let c := δ.objectiveCanonicalResidualCarrier hi ho e₀ indices u
  obtain ⟨η, hη⟩ :=
    δ.principalContraction_reifiedRemainder_solvable hc e₀ u indices
  let root : Fin indices.vertexCount := indices.vertex.backward (.inr ())
  let θ : Fin indices.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount) :=
    fun _ x => ScopedTerm.fromTerm root (η x)
  change ∃ τ : Fin indices.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount),
    ∀ e : Fin indices.edgeCount,
      ScopedEquation.Satisfied τ
        ((δ.objectiveCanonicalResidualDiagramOver hi ho hc e₀ u).underlyingEquation e)
  refine ⟨θ, ?_⟩
  intro e
  change
    ScopedTerm.subst (fun _ x => ScopedTerm.fromTerm root (η x))
      (ScopedTerm.fromTerm (indices.vertex.backward
        (δ.diagram.presentation.graph.contractedSource e₀ (indices.edge.forward e)))
        (Term.underlying (c.selectedRay e false).value)) =
    ScopedTerm.subst (fun _ x => ScopedTerm.fromTerm root (η x))
      (ScopedTerm.fromTerm (indices.vertex.backward
        (δ.diagram.presentation.graph.contractedTarget e₀ (indices.edge.forward e)))
        (Term.underlying (c.selectedRay e true).value))
  rw [ScopedTerm.subst_fromTerm_constant η root,
      ScopedTerm.subst_fromTerm_constant η root]
  apply congrArg (ScopedTerm.fromTerm root)
  rw [c.erasedProvenance e false, c.erasedProvenance e true]
  exact hη e

end TranscendentalSyntax.SourceStellar
