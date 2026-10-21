import TranscendentalSyntax.ContractionScopes
import TranscendentalSyntax.Execution

/-!
# A contraction step preserves the actualisation

Thesis §49.37: if a diagram contracts to another along an edge, the two have
the same actualisation. ES2022 uses the same fact in the proof of Theorem 2.25,
through Lemma 2.24.

**Statement.** Take a ray-injective diagram that is correct, with only
objective prefixes, so that the step `contractEdge` applies at an edge with a
principal unifier `u`. For *any* principal solution `θ` of the diagram and
*any* principal solution `ν` of the contracted diagram, the two outputs are
mutual instances along `contractEdgeFreePortIso`. One substitution carries the
old output to the new, and one the new to the old
(`contractEdge_actualisation_instances`). So they are equivalent
(`contractEdge_actualisation_outputEquivalent`) and variants
(`contractEdge_actualisation_outputVariant`).

**Source scope.**
- **Step.** The step is ES2022's nondeleting Φ+φ (Def 2.22). The thesis
  states the lemma for its own update (§49.33), which agrees with this step on
  the contracted diagram under `ContractedTemplatesUnshared`
  (`thesisContractEdge`). The transfer to that update is not proved here.
- **Equality.** The thesis writes `⇓δ = ⇓δ′`. Here the outputs are scoped
  families compared as variants (`OutputVariant`). Equality in `AlphaStar`
  waits for the reification of outputs (#135).
- **Evidence.** Both principal solutions are inputs, so the result is
  conditional on them. It does not claim that they exist.
- **Proof.** The thesis appeals to the confluence of unification
  (Theorem B.2.4). This proof uses only the universal property of principal
  solutions, through `ContractionScopes`'s maps and
  `ScopedEquation.PrincipalFamilySolution.factor_substAcross`. The route is
  #68's.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **A contraction step preserves the actualisation**, as mutual instances:
thesis §49.37's lemma, for ES2022's nondeleting step. For any principal
solutions `θ` before the step and `ν` after it, one substitution carries each
old output ray to the new one at its port, and one carries each new ray back. -/
theorem DiagramOver.contractEdge_actualisation_instances
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (θ : δ.PrincipalProblemSolution)
    (ν : (δ.contractEdge hi ho hc e₀ u).PrincipalProblemSolution) :
    (∃ μ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ
          (Fin (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross μ (θ.actualisation p) =
        ν.actualisation ((δ.contractEdgeFreePortIso hi ho hc e₀ u).forward p)) ∧
    (∃ η : Fin (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross η
          (ν.actualisation ((δ.contractEdgeFreePortIso hi ho hc e₀ u).forward p)) =
        θ.actualisation p) := by
  let g := δ.diagram.presentation.graph
  let indices := g.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  let ports := δ.contractEdgeFreePortIso hi ho hc e₀ u
  let F : Fin g.vertexCount → Nat →
      ScopedTerm σ (Fin Δ.diagram.presentation.graph.vertexCount) :=
    δ.contractEdgeForward e₀ u
  have hfree : ∀ p, ScopedTerm.substAcross F (δ.freeRayTerm p) =
      Δ.freeRayTerm (ports.forward p) :=
    δ.contractEdgeForward_freeRayTerm hi ho hc e₀ u
  have hedge : ∀ e : Fin Δ.diagram.presentation.graph.edgeCount,
      ScopedTerm.substAcross F
          (δ.underlyingEquation (indices.edge.forward e).val).lhs =
        (Δ.underlyingEquation e).lhs ∧
      ScopedTerm.substAcross F
          (δ.underlyingEquation (indices.edge.forward e).val).rhs =
        (Δ.underlyingEquation e).rhs :=
    δ.contractEdgeForward_underlyingEquation hi ho hc e₀ u
  have hselected : ScopedTerm.substAcross F (δ.underlyingEquation e₀).lhs =
      ScopedTerm.substAcross F (δ.underlyingEquation e₀).rhs :=
    δ.contractEdgeForward_solves_selected e₀ u
  constructor
  · -- `ν` after the forward map solves the old equations, so it factors
    -- through `θ`.
    let ζ : Fin g.vertexCount → Nat →
        ScopedTerm σ (Fin Δ.diagram.presentation.graph.vertexCount) :=
      fun v x => ScopedTerm.subst ν.substitution (F v x)
    have hζ : ∀ t, ScopedTerm.substAcross ζ t =
        ScopedTerm.subst ν.substitution (ScopedTerm.substAcross F t) := by
      intro t
      rw [← ScopedTerm.substAcross_sameScope, ScopedTerm.substAcross_substAcross]
      congr 1
      funext v x
      exact (ScopedTerm.substAcross_sameScope _ _).symm
    obtain ⟨ρ, hρ⟩ := θ.factor_substAcross (g.source e₀) ζ (by
      intro e
      rw [hζ, hζ]
      by_cases he : e = e₀
      · rw [he, hselected]
      · have he' : (indices.edge.forward (indices.edge.backward ⟨e, he⟩)).val = e :=
          congrArg Subtype.val (indices.edge.rightInv ⟨e, he⟩)
        obtain ⟨hl, hr⟩ := hedge (indices.edge.backward ⟨e, he⟩)
        rw [he'] at hl hr
        rw [hl, hr]
        exact ν.solves _)
    refine ⟨ρ, fun p => ?_⟩
    calc ScopedTerm.substAcross ρ (θ.actualisation p)
        = ScopedTerm.substAcross ρ
            (ScopedTerm.substAcross θ.substitution (δ.freeRayTerm p)) := by
          rw [ScopedTerm.substAcross_sameScope]
          rfl
      _ = ScopedTerm.substAcross ζ (δ.freeRayTerm p) := by
          rw [ScopedTerm.substAcross_substAcross]
          congr 1
          funext v x
          exact (hρ v x).symm
      _ = ScopedTerm.subst ν.substitution
            (ScopedTerm.substAcross F (δ.freeRayTerm p)) := hζ _
      _ = ν.actualisation (ports.forward p) := by
          rw [hfree p]
          rfl
  · -- `θ` is the selected unifier followed by some `ρ₀`. Then `ρ₀` after the
    -- back map solves the new equations, so it factors through `ν`.
    obtain ⟨ρ₀, hρ₀⟩ := u.principal θ.substitution (θ.solves e₀)
    let τ : Fin Δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin g.vertexCount) :=
      δ.contractEdgeBack e₀ u
    have hτ : ∀ v x, ScopedTerm.substAcross τ (F v x) = u.substitution v x :=
      δ.contractEdgeBack_forward e₀ u
    let G : Fin Δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin g.vertexCount) :=
      fun w x => ScopedTerm.substAcross ρ₀ (τ w x)
    have hGF : ∀ t, ScopedTerm.substAcross G (ScopedTerm.substAcross F t) =
        ScopedTerm.subst θ.substitution t := by
      intro t
      rw [ScopedTerm.substAcross_substAcross, ← ScopedTerm.substAcross_sameScope]
      congr 1
      funext v x
      change ScopedTerm.substAcross (fun w x => ScopedTerm.substAcross ρ₀ (τ w x))
          (F v x) = θ.substitution v x
      rw [← ScopedTerm.substAcross_substAcross, hτ, hρ₀ v x,
        ScopedTerm.substAcross_sameScope]
    obtain ⟨η, hη⟩ := ν.factor_substAcross (indices.vertex.backward (.inr ())) G (by
      intro e
      obtain ⟨hl, hr⟩ := hedge e
      rw [← hl, ← hr, hGF, hGF]
      exact θ.solves _)
    refine ⟨η, fun p => ?_⟩
    calc ScopedTerm.substAcross η (ν.actualisation (ports.forward p))
        = ScopedTerm.substAcross η (ScopedTerm.substAcross ν.substitution
            (Δ.freeRayTerm (ports.forward p))) := by
          rw [ScopedTerm.substAcross_sameScope]
          rfl
      _ = ScopedTerm.substAcross G (Δ.freeRayTerm (ports.forward p)) := by
          rw [ScopedTerm.substAcross_substAcross]
          congr 1
          funext w x
          exact (hη w x).symm
      _ = θ.actualisation p := by
          rw [← hfree p, hGF]
          rfl

/-- **A contraction step preserves the actualisation**, as equivalent outputs
(`OutputEquivalent`), with the free-port bijection `contractEdgeFreePortIso`. -/
theorem DiagramOver.contractEdge_actualisation_outputEquivalent
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (θ : δ.PrincipalProblemSolution)
    (ν : (δ.contractEdge hi ho hc e₀ u).PrincipalProblemSolution) :
    OutputEquivalent θ.actualisation ν.actualisation := by
  obtain ⟨⟨μ, hμ⟩, ⟨η, hη⟩⟩ := δ.contractEdge_actualisation_instances hi ho hc e₀ u θ ν
  refine ⟨δ.contractEdgeFreePortIso hi ho hc e₀ u, ⟨μ, hμ⟩, ⟨η, fun q => ?_⟩⟩
  have h := hη ((δ.contractEdgeFreePortIso hi ho hc e₀ u).backward q)
  rwa [(δ.contractEdgeFreePortIso hi ho hc e₀ u).rightInv] at h

/-- **A contraction step preserves the actualisation**, as variant outputs
(`OutputVariant`): the scoped form of the thesis's `⇓δ = ⇓δ′`. -/
theorem DiagramOver.contractEdge_actualisation_outputVariant
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (θ : δ.PrincipalProblemSolution)
    (ν : (δ.contractEdge hi ho hc e₀ u).PrincipalProblemSolution) :
    OutputVariant θ.actualisation ν.actualisation :=
  (δ.contractEdge_actualisation_outputEquivalent hi ho hc e₀ u θ ν).variant

end TranscendentalSyntax.SourceStellar
