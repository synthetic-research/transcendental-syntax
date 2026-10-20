import TranscendentalSyntax.SourceInstancePortBridge
import TranscendentalSyntax.Paper2022StrictDescent
import TranscendentalSyntax.ContractionFinIndexTotal
import TranscendentalSyntax.ObjectiveCanonicalResidualDiagram
import TranscendentalSyntax.ObjectiveFragment

/-!
# Exact 2022 source rays at every canonical residual edge end

We transport the objective canonical contracted graph to the paper's
NONDELETING Φ+φ, not to an occurrence-expanded constellation.
At fused vertices the source ray is from the new fused template.
At untouched vertices the source ray is from the ORIGINAL unchanged
template, at exactly the same finite ray position.

Every source ray is a real IndexedRay, even when old templates repeat,
old edges turn into loops, or edge endpoint values coincide.
The old, substituted canonical ray is an instance of the selected
new ray. The selection does not assume untouched-star equality,
coherent alpha renaming, or even that the scoped substitution is
principal (except to obtain the original objective residual diagram).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Transport of the source label never alters a source ray's value
or its finite ray position. -/
theorem IndexedRay.transportSource_value
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

theorem IndexedRay.transportSource_position
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- Every OLD linked edge-end ray contains a selected colour, by the
actual source dependency-edge Dual witness. -/
theorem DiagramOver.oldEdgeSide_selectedColour
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    HasSelectedColour A (δ.oldEdgeSideIndexedRay e side).value := by
  cases side with
  | false => exact (δ.diagram.presentation.map.edge e).dual.1
  | true => exact (δ.diagram.presentation.map.edge e).dual.2.1

/-- A genuine old-template/fused ray in the literal source Φ+φ can
represent each canonical residual linked endpoint as a substitution
instance, at exactly the same position in the contracted graph. -/
theorem DiagramOver.paper2022_endpoint_instance_exists
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let fused := δ.canonicalResidualRawStar e₀ u.substitution
    let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
    let newV := if side then indices.toFiniteMultigraph.target e
                else indices.toFiniteMultigraph.source e
    let label := δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward newV)
    ∃ (r : IndexedRay (δ.withFusedStar fused) label)
      (μ : Nat → Term σ),
      (if side then (d.presentation.map.edge e).right.value
       else (d.presentation.map.edge e).left.value) =
          Term.subst μ r.value ∧
      r.index.val =
        (if side then (d.presentation.map.edge e).right.index.val
         else (d.presentation.map.edge e).left.index.val) ∧
      HasSelectedColour A r.value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let newV := if side then indices.toFiniteMultigraph.target e
              else indices.toFiniteMultigraph.source e
  let label := δ.shiftedContractionVertexLabel e₀
    (indices.vertex.forward newV)
  let ray := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution e side
  let p := δ.portAtEdgeSide (indices.edge.forward e).val side
  have hval : (if side then (d.presentation.map.edge e).right.value
      else (d.presentation.map.edge e).left.value) = ray.value := by
    cases side <;> rfl
  have hpos : (if side then (d.presentation.map.edge e).right.index.val
      else (d.presentation.map.edge e).left.index.val) = ray.index.val := by
    cases side <;> rfl
  have hcolour : HasSelectedColour A ray.value := by
    have hd := (d.presentation.map.edge e).dual
    cases side with
    | false => exact hd.1
    | true => exact hd.2.1
  have htrace := δ.canonicalTracedRetainedRay_port hi e₀
    indices u.substitution e side
  change δ.canonicalPortDecode e₀ indices
    ⟨newV, ray.index.val⟩ = some p at htrace
  cases hv : indices.vertex.forward newV with
  | inr unitVal =>
      cases unitVal
      have hs : label = 0 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward newV) = 0
        rw [hv]
        rfl
      have hx : δ.canonicalResidualVertexLabel e₀ indices newV = 0 := by
        change δ.occurrenceContractedVertexLabel e₀
          (indices.vertex.forward newV) = 0
        rw [hv]
        rfl
      have hstar : (δ.withFusedStar fused) label =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.canonicalResidualVertexLabel e₀ indices newV) := by
        rw [hs, hx]
        rfl
      let newRay := ray.relocateByRawStar hstar
      have idSubst : Term.subst (fun x => Term.var x) ray.value = ray.value := by
        induction ray.value with
        | var x => rfl
        | app head args ih =>
            change Term.app head
              (fun i => Term.subst (fun x => Term.var x) (args i)) =
                Term.app head args
            apply congrArg (Term.app head)
            funext i
            exact ih i
      refine ⟨newRay, (fun x => Term.var x), ?_, ?_, ?_⟩
      · change (if side then (d.presentation.map.edge e).right.value
          else (d.presentation.map.edge e).left.value) =
          Term.subst (fun x => Term.var x) ray.value
        rw [hval]
        exact idSubst.symm
      · change ray.index.val =
          (if side then (d.presentation.map.edge e).right.index.val
           else (d.presentation.map.edge e).left.index.val)
        exact hpos.symm
      · change HasSelectedColour A ray.value
        exact hcolour
  | inl old =>
      have hvNew : indices.vertex.backward (.inl old) = newV := by
        rw [← hv]
        exact indices.vertex.leftInv newV
      have hdecode : δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward (.inl old), ray.index.val⟩ = some p := by
        rw [hvNew]
        exact htrace
      rw [δ.canonicalPortDecode_untouched e₀
        indices old ray.index.val] at hdecode
      have hp := Option.some.inj hdecode
      have hOldVertex : old.val = p.vertex :=
        congrArg RayPort.vertex hp
      have hOldPosition : ray.index.val = p.position :=
        congrArg RayPort.position hp
      have hlabel : label = δ.diagram.presentation.map.vertex p.vertex + 1 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward newV) =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hv]
        change δ.diagram.presentation.map.vertex old.val + 1 =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hOldVertex]
      let rawOld := δ.paper2022OldEdgeSideRay
        fused (indices.edge.forward e).val side
      let oldRay : IndexedRay (δ.withFusedStar fused) label :=
        hlabel.symm ▸ rawOld
      have hOldValue : oldRay.value = rawOld.value :=
        IndexedRay.transportSource_value hlabel.symm rawOld
      have hOldIndex : oldRay.index.val = rawOld.index.val :=
        IndexedRay.transportSource_position hlabel.symm rawOld
      let μ : Nat → Term σ := fun x =>
        (u.substitution p.vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
      refine ⟨oldRay, μ, ?_, ?_, ?_⟩
      · change (if side then (d.presentation.map.edge e).right.value
          else (d.presentation.map.edge e).left.value) =
            Term.subst μ oldRay.value
        rw [hval, hOldValue]
        have hsub := δ.canonicalTracedRetainedRay_oldTemplate_instance
          hi e₀ indices u.substitution e side
        change ray.value = Term.subst μ rawOld.value at hsub
        exact hsub
      · change oldRay.index.val =
          (if side then (d.presentation.map.edge e).right.index.val
           else (d.presentation.map.edge e).left.index.val)
        rw [hpos, hOldIndex, hOldPosition]
        exact δ.paper2022OldEdgeSideRay_position fused
          (indices.edge.forward e).val side
      · change HasSelectedColour A oldRay.value
        rw [hOldValue]
        exact δ.oldEdgeSide_selectedColour
          (indices.edge.forward e).val side

end TranscendentalSyntax.SourceStellar
