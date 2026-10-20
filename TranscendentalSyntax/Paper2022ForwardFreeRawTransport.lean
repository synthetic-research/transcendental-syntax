import TranscendentalSyntax.Paper2022ReverseRawTransportReduction

/-!
# Track A2 — exact forward source transport for genuine FREE ports

The 2022 Phi+phi contraction is nondeleting. This module checks
both halves of its raw free-ray inventory against the one global
old-variable forward policy:
 - fused selected-edge source stars: selected MGU, reified with the
   original occurrence/name code and scoped at the fused vertex;
 - untouched stars: the literal old raw ray, now scoped at the
   retained new vertex, WITHOUT first applying the selected MGU.

All equalities concern the real occurrence-indexed source ports
certified by paper2022RealFreePortIso.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Literal form of S for fully coloured terms, preserving every
constructor and encoding every old occurrence/local name in one
fused new source vertex. -/
theorem DiagramOver.paper2022OldReembed_fromTerm
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.paper2022OldReembed e₀ t =
      ScopedTerm.fromTerm
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()))
        (t.toSource (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => δ.paper2022OldReembed e₀ (args i)) =
        ScopedTerm.app head
        (fun i => ScopedTerm.fromTerm
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
            (.inr ()))
          ((args i).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- At EVERY actual free old ray incident to the selected edge,
the old-variable forward policy yields the new residual's EXACT
raw source ray at the forward port (not merely the same τ-image). -/
theorem DiagramOver.paper2022ForwardScope_fused_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.freeRayTerm p) = Δ.freeRayTerm q := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  obtain ⟨j, hdecode, _⟩ := δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
  have hqdecode : δ.canonicalPortDecode e₀ indices q.val = some p.val := by
    exact Classical.choose_spec
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  have hport : q.val =
      (⟨indices.vertex.backward (.inr ()), j.val⟩ : RayPort Δ.diagram.presentation.graph) :=
    δ.canonicalPortDecode_injective_on_some
      e₀ indices q.val _ p.val hqdecode hdecode
  have hvnew : q.val.vertex = indices.vertex.backward (.inr ()) :=
    congrArg RayPort.vertex hport
  have hsource := δ.paper2022FusedForward_freeRayTerm hi ho hc e₀ u p hv
  change Δ.freeRayTerm q =
    ScopedTerm.fromTerm q.val.vertex
      ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) at hsource
  let raw := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  have hendpoint :
      ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.freeRayTerm p) =
      δ.paper2022OldReembed e₀
        (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) := by
    change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (ScopedTerm.fromTerm p.val.vertex raw.value) =
      δ.paper2022OldReembed e₀
        (ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm p.val.vertex raw.value))
    exact δ.paper2022ForwardScope_endpoint_term e₀ u p.val.vertex hv raw.value
  calc
    _ = δ.paper2022OldReembed e₀
          (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) := hendpoint
    _ = ScopedTerm.fromTerm (indices.vertex.backward (.inr ()))
          ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) :=
          δ.paper2022OldReembed_fromTerm e₀ _
    _ = Δ.freeRayTerm q := by
          rw [hvnew] at hsource
          exact hsource.symm

/-- At EVERY free port on an untouched old vertex, the raw template
survives with exactly its old coloured value and old finite position;
only its genuine new graph vertex scope changes. -/
theorem DiagramOver.paper2022ForwardScope_untouched_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.freeRayTerm p) = Δ.freeRayTerm q := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
    v ≠ δ.diagram.presentation.graph.source e₀ ∧
    v ≠ δ.diagram.presentation.graph.target e₀} := ⟨p.val.vertex, hv⟩
  have hqdecode : δ.canonicalPortDecode e₀ indices q.val = some p.val := by
    exact Classical.choose_spec
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  have hlocal : δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inl old), p.val.position⟩ =
      some p.val := δ.canonicalPortDecode_untouched e₀ indices old p.val.position
  have hport : q.val =
      (⟨indices.vertex.backward (.inl old), p.val.position⟩ :
        RayPort Δ.diagram.presentation.graph) :=
    δ.canonicalPortDecode_injective_on_some
      e₀ indices q.val _ p.val hqdecode hlocal
  have hvnew : q.val.vertex = indices.vertex.backward (.inl old) :=
    congrArg RayPort.vertex hport
  have hsource := δ.paper2022UntouchedForward_freeRayTerm hi ho hc e₀ u p hv
  change Δ.freeRayTerm q =
    ScopedTerm.fromTerm q.val.vertex
      (Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)).value
    at hsource
  let raw := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  have htemplate :
      ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.freeRayTerm p) =
      ScopedTerm.fromTerm (indices.vertex.backward (.inl old)) raw.value := by
    change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (ScopedTerm.fromTerm old.val raw.value) =
      ScopedTerm.fromTerm (indices.vertex.backward (.inl old)) raw.value
    exact δ.paper2022ForwardScope_untouched_term e₀ u old raw.value
  calc
    _ = ScopedTerm.fromTerm (indices.vertex.backward (.inl old)) raw.value := htemplate
    _ = Δ.freeRayTerm q := by
          rw [hvnew] at hsource
          exact hsource.symm

/-- NO EXTRA FREE-OUTPUT TRANSPORT HYPOTHESIS: all genuine free ports
in the paper-style nondeleting 2022 residual have the exact value
of the single forward old-variable policy, including repeated
source-star templates and original graph self-loops. -/
theorem DiagramOver.paper2022FreeRawTransport_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    δ.Paper2022FreeRawTransport hi ho hc e₀ u := by
  intro p
  by_cases hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀
  · exact δ.paper2022ForwardScope_fused_free hi ho hc e₀ u p hv
  · have hne :
      p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      constructor
      · intro h; exact hv (Or.inl h)
      · intro h; exact hv (Or.inr h)
    exact δ.paper2022ForwardScope_untouched_free hi ho hc e₀ u p hne

/-- Only the retained LINKED raw-equation correspondence is now
required for full reverse principal actualisation instance.
The selected old equation and ALL genuine free raw-ray occurrences
are already discharged by the source construction itself. -/
theorem DiagramOver.paper2022Principal_reverseInstance_of_retained_source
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
      hi ho hc e₀ u).PrincipalProblemSolution)
    (hlinked : δ.Paper2022RetainedRawTransport hi ho hc e₀ u) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.subst μ
          (δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p)) =
          ν.actualisation q :=
  δ.paper2022Principal_reverseInstance_of_raw_source_transport
    hi ho hc e₀ u r ν hlinked
    (δ.paper2022FreeRawTransport_source hi ho hc e₀ u)

end TranscendentalSyntax.SourceStellar
