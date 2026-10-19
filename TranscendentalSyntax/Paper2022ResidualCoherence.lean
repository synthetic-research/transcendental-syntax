import TranscendentalSyntax.CoherentInstanceCorrectness
import TranscendentalSyntax.Paper2022DirectInstanceDescent
import TranscendentalSyntax.CanonicalResidualCorrectness

/-!
# The exact 2022 direct residual has vertex-coherent instance VALUES

The #48 instance-relabelling proves one independently chosen instance
witness for every linked edge end, enough to reflect Dual. Correctness
needs a stronger fact: every chosen source ray term at each contracted
vertex has the SAME substitution instance policy, regardless of edge.
We recover it by the UNIQUE source-ray value at a fixed source star
label and finite ray position. Thus no equality of the existentially
chosen per-edge substitution functions is required.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

private theorem source_subst_id (t : Term σ) :
    Term.subst (fun x => Term.var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst (fun x => Term.var x) (args i)) =
        Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- ONE substitution policy per contracted vertex. At the new fused
vertex it is identity, since that star already contains the selected
unifier's substituted rays. At an untouched vertex it is the selected
principal unifier instantiated in that original diagram occurrence's
variables and reified in the original collision-free source Nat code. -/
noncomputable def DiagramOver.paper2022VertexInstance
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :
    Nat → Term σ :=
  match (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w with
  | .inr _ => fun x => Term.var x
  | .inl old => fun x =>
      (u.substitution old.val x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

/-- The full coloured endpoint value chosen in #48 is exactly the
vertexwise instance of its actual 2022 Phi+phi source ray.
Proof uses source ray INDEX and PORT, never a fabricated equality of
old and substituted source star inventories. -/
theorem DiagramOver.paper2022InstanceRelabelling_coherentValue
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
    let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
    let w := if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e
    (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
      Term.subst (δ.paper2022VertexInstance e₀ u w)
        (c.selectedRay e side).value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let w := if side then indices.toFiniteMultigraph.target e
    else indices.toFiniteMultigraph.source e
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let ray := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution e side
  let r := c.selectedRay e side
  have hval : (if side then (d.presentation.map.edge e).right.value
      else (d.presentation.map.edge e).left.value) = ray.value := by
    cases side <;> rfl
  have hpos : r.index.val = ray.index.val := by
    have hp := c.samePosition e side
    change r.index.val =
      (if side then (d.presentation.map.edge e).right.index.val
       else (d.presentation.map.edge e).left.index.val) at hp
    cases side <;> exact hp
  let p := δ.portAtEdgeSide (indices.edge.forward e).val side
  have htrace : δ.canonicalPortDecode e₀ indices
      ⟨w, ray.index.val⟩ = some p :=
    δ.canonicalTracedRetainedRay_port hi e₀ indices u.substitution e side
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      have hstar :
          (δ.paper2022FusionRaw fused) (c.label w) =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.canonicalResidualVertexLabel e₀ indices w) := by
        change
          (δ.paper2022FusionRaw fused)
            (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward w)) =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.occurrenceContractedVertexLabel e₀ (indices.vertex.forward w))
        rw [hv]
        rfl
      let fusedRay := ray.relocateByRawStar hstar
      have hr : r.value = ray.value := by
        calc
          r.value = fusedRay.value :=
            IndexedRay.value_eq_of_position r fusedRay
              (hpos.trans (IndexedRay.relocateByRawStar_position ray hstar).symm)
          _ = ray.value := IndexedRay.relocateByRawStar_value ray hstar
      have hμ : δ.paper2022VertexInstance e₀ u w =
          (fun x => Term.var x) := by
        funext x
        change
          (match indices.vertex.forward w with
           | .inr _ => (fun x => Term.var x)
           | .inl j => (fun x => (u.substitution j.val x).toSource
                (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) x =
            Term.var x
        rw [hv]
      change (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
          Term.subst (δ.paper2022VertexInstance e₀ u w) r.value
      calc
        _ = ray.value := hval
        _ = Term.subst (δ.paper2022VertexInstance e₀ u w) r.value := by
          rw [hμ, hr, source_subst_id]
  | inl old =>
      have hvNew : indices.vertex.backward (.inl old) = w := by
        rw [← hv]
        exact indices.vertex.leftInv w
      have hdecode : δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward (.inl old), ray.index.val⟩ = some p := by
        rw [hvNew]
        exact htrace
      rw [δ.canonicalPortDecode_untouched e₀ indices old ray.index.val] at hdecode
      have hOldPair := Option.some.inj hdecode
      have hOldVertex : old.val = p.vertex := congrArg RayPort.vertex hOldPair
      have hOldPosition : ray.index.val = p.position :=
        congrArg RayPort.position hOldPair
      have hlabel : c.label w = δ.diagram.presentation.map.vertex p.vertex + 1 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward w) =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hv]
        change δ.diagram.presentation.map.vertex old.val + 1 =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hOldVertex]
      let oldRay := δ.paper2022OldEdgeSideRay fused
        (indices.edge.forward e).val side
      let atLabel : IndexedRay (δ.paper2022FusionRaw fused) (c.label w) :=
        hlabel.symm ▸ oldRay
      have hr : r.value = oldRay.value := by
        calc
          r.value = atLabel.value :=
            IndexedRay.value_eq_of_position r atLabel (by
              rw [hpos, IndexedRay.transportSource_position hlabel.symm oldRay,
                δ.paper2022OldEdgeSideRay_position]
              exact hOldPosition)
          _ = oldRay.value := IndexedRay.transportSource_value hlabel.symm oldRay
      have hμ : δ.paper2022VertexInstance e₀ u w =
          (fun x => (u.substitution p.vertex x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
        funext x
        change
          (match indices.vertex.forward w with
           | .inr _ => (fun x => Term.var x)
           | .inl j => (fun x => (u.substitution j.val x).toSource
                (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) x =
            (u.substitution p.vertex x).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
        rw [hv]
        change (u.substitution old.val x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
          (u.substitution p.vertex x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
        rw [hOldVertex]
      have hinstance := δ.canonicalTracedRetainedRay_oldTemplate_instance
        hi e₀ indices u.substitution e side
      change ray.value =
        Term.subst (fun x => (u.substitution p.vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
          oldRay.value at hinstance
      change (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
          Term.subst (δ.paper2022VertexInstance e₀ u w) r.value
      calc
        _ = ray.value := hval
        _ = Term.subst (δ.paper2022VertexInstance e₀ u w) r.value := by
          rw [hμ, hr]
          exact hinstance

/-- The exact #48 2022 diagram inherits a single common solution from
the correct canonical occurrence-expanded residual. No additional
correctness hypothesis or per-edge unifier is supplied. -/
theorem DiagramOver.objectivePaper2022InstanceResidual_correct2022
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).correct2022 := by
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  apply c.correct2022_of_coherent
    (δ.objectiveCanonicalResidual_correct2022 hi ho hc e₀ u)
    (δ.paper2022VertexInstance e₀ u)
  exact δ.paper2022InstanceRelabelling_coherentValue hi ho hc e₀ u

end TranscendentalSyntax.SourceStellar
