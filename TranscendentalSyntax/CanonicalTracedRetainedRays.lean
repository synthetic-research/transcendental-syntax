import TranscendentalSyntax.TracedRetainedSourceRays

/-!
# The complete contracted graph has source rays with an OLD-PORT TRACE

This theorem applies the two local source-ray constructions to the
exact surviving Fin graph edge/vertex reindexing. It carries BOTH
the full original coloured value after substitution and a proof
that the actual new indexed ray position reconstructs the exact old
diagram-occurrence port under the canonical decoder.

This replaces the value-only arbitrary choice of PR #41:
equal term values at distinct ray positions are never identified.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Transport a proof-carrying IndexedRay existential across equality
of its SOURCE label. The predicate records only the ray's full
coloured value and natural finite position, both invariant under
the proof-irrelevant equality transport. -/
theorem IndexedRay.exists_sourceIndex_transport
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j)
    (P : Term σ → Nat → Prop)
    (hex : ∃ r : IndexedRay Φ j, P r.value r.index.val) :
    ∃ r : IndexedRay Φ i, P r.value r.index.val := by
  cases h
  exact hex

/-- An IndexedRay exists for each retained edge end on the actual
new finite multigraph. The ray has full coloured original-value
provenance and its index decodes to that ORIGINAL endpoint port.
No external source membership or positional oracle is provided. -/
theorem DiagramOver.canonicalRetainedRay_exists_traced
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    ∃ r : IndexedRay
        (δ.canonicalResidualConstellation e₀ θ)
        (δ.canonicalResidualVertexLabel e₀ indices
          (if side then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e)),
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm
            (indices.edge.forward e).val side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      δ.canonicalPortDecode e₀ indices
        ⟨if side then indices.toFiniteMultigraph.target e
           else indices.toFiniteMultigraph.source e,
          r.index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val side) := by
  classical
  let p := δ.portAtEdgeSide (indices.edge.forward e).val side
  let newV : Fin indices.vertexCount :=
    if side then indices.toFiniteMultigraph.target e
      else indices.toFiniteMultigraph.source e
  have hv : indices.vertex.forward newV =
      δ.diagram.presentation.graph.contractVertex e₀ p.vertex :=
    δ.retainedEdge_newVertex_eq e₀ indices e side
  have hvb : newV = indices.vertex.backward
      (δ.diagram.presentation.graph.contractVertex e₀ p.vertex) := by
    calc
      newV = indices.vertex.backward
          (indices.vertex.forward newV) :=
        (indices.vertex.leftInv _).symm
      _ = indices.vertex.backward
          (δ.diagram.presentation.graph.contractVertex e₀ p.vertex) :=
        congrArg indices.vertex.backward hv
  have hlabel :
      δ.canonicalResidualVertexLabel e₀ indices newV =
        δ.occurrenceContractedVertexLabel e₀
          (δ.diagram.presentation.graph.contractVertex e₀ p.vertex) := by
    exact congrArg (δ.occurrenceContractedVertexLabel e₀) hv
  have hlocal :
      ∃ r : IndexedRay
          (δ.canonicalResidualConstellation e₀ θ)
          (δ.occurrenceContractedVertexLabel e₀
            (δ.diagram.presentation.graph.contractVertex e₀ p.vertex)),
        r.value =
          (ScopedTerm.subst θ
            (δ.oldEdgeSideScopedTerm
              (indices.edge.forward e).val side)).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
        δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward
            (δ.diagram.presentation.graph.contractVertex e₀ p.vertex),
            r.index.val⟩ =
          some (δ.portAtEdgeSide (indices.edge.forward e).val side) := by
    unfold DiagramOver.canonicalResidualConstellation
      DiagramOver.canonicalResidualRawStar
    by_cases hloop : δ.diagram.presentation.graph.source e₀ =
        δ.diagram.presentation.graph.target e₀
    · have hF :
          (if h : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀ then
            δ.loopCanonicalRawStar e₀ h θ
           else δ.nonloopCanonicalRawStar e₀ θ) =
              δ.loopCanonicalRawStar e₀ hloop θ := by
        simp [hloop]
      rw [hF]
      exact δ.loopRetainedRay_exists_traced hi e₀ indices hloop θ
        (indices.edge.forward e) side
    · have hF :
          (if h : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀ then
            δ.loopCanonicalRawStar e₀ h θ
           else δ.nonloopCanonicalRawStar e₀ θ) =
              δ.nonloopCanonicalRawStar e₀ θ := by
        simp [hloop]
      rw [hF]
      exact δ.nonloopRetainedRay_exists_traced hi e₀ indices hloop θ
        (indices.edge.forward e) side
  let P : Term σ → Nat → Prop := fun value position =>
    value = (ScopedTerm.subst θ
      (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
    δ.canonicalPortDecode e₀ indices ⟨newV, position⟩ =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side)
  have htraced :
      ∃ r : IndexedRay (δ.canonicalResidualConstellation e₀ θ)
          (δ.occurrenceContractedVertexLabel e₀
            (δ.diagram.presentation.graph.contractVertex e₀ p.vertex)),
        P r.value r.index.val := by
    obtain ⟨ray, hvalue, htrace⟩ := hlocal
    refine ⟨ray, hvalue, ?_⟩
    change δ.canonicalPortDecode e₀ indices
      ⟨newV, ray.index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val side)
    rw [hvb]
    exact htrace
  exact IndexedRay.exists_sourceIndex_transport hlabel P htraced

/-- The actual selected new source ray is chosen from a certificate
that includes the canonical old-port trace, not just from a ray
whose coloured value happens to match the old source term. -/
noncomputable def DiagramOver.canonicalTracedRetainedRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    IndexedRay (δ.canonicalResidualConstellation e₀ θ)
      (δ.canonicalResidualVertexLabel e₀ indices
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e)) :=
  Classical.choose
    (δ.canonicalRetainedRay_exists_traced hi e₀ indices θ e side)

/-- Every position-certified ray retains the original entire
coloured edge-end term after substitution and source reification. -/
theorem DiagramOver.canonicalTracedRetainedRay_value
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    (δ.canonicalTracedRetainedRay hi e₀ indices θ e side).value =
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm
          (indices.edge.forward e).val side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  (Classical.choose_spec
    (δ.canonicalRetainedRay_exists_traced hi e₀ indices θ e side)).1

/-- Proof-carrying original diagram port of each new graph endpoint,
obtained from the exact NEW vertex and finite ray position. -/
theorem DiagramOver.canonicalTracedRetainedRay_port
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    δ.canonicalPortDecode e₀ indices
      ⟨if side then indices.toFiniteMultigraph.target e
         else indices.toFiniteMultigraph.source e,
        (δ.canonicalTracedRetainedRay hi e₀ indices θ e side).index.val⟩ =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side) :=
  (Classical.choose_spec
    (δ.canonicalRetainedRay_exists_traced hi e₀ indices θ e side)).2

/-- **The last port-reflection gate is discharged** for the canonical
traced source selection. Equal new link-end ports have the same
old graph-occurrence index and old local ray index, even if distinct
rays carry exactly the same *mathematical term*. -/
theorem DiagramOver.canonicalTracedRetainedRay_reflectsOldPort
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e f : Fin indices.edgeCount) (s t : Bool)
    (heq :
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (δ.canonicalTracedRetainedRay hi e₀ indices θ e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (δ.canonicalTracedRetainedRay hi e₀ indices θ f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph)) :
    δ.portAtEdgeSide (indices.edge.forward e).val s =
      δ.portAtEdgeSide (indices.edge.forward f).val t := by
  exact δ.canonicalPortDecode_reflects e₀ indices _ _ _ _
    (δ.canonicalTracedRetainedRay_port hi e₀ indices θ e s)
    (δ.canonicalTracedRetainedRay_port hi e₀ indices θ f t) heq

/-- Traced and merely value-certified rays have the same coloured
source term. They need not be equal as IndexedRay structures, since
the latter may choose an arbitrary duplicate position. -/
theorem DiagramOver.canonicalTracedRetainedRay_value_eq_certified
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    (δ.canonicalTracedRetainedRay hi e₀ indices θ e side).value =
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices θ e side).value := by
  rw [δ.canonicalTracedRetainedRay_value,
    δ.canonicalValueCertifiedRetainedRay_value]

end TranscendentalSyntax.SourceStellar
