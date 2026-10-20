import TranscendentalSyntax.Paper2022ForwardFreeRawTransport

/-!
# Track A2 — retained link endpoint values in the exact 2022 source

For every surviving edge identity and both of its actual linked ray
ports, the forward map of original occurrence variables yields the
literal new source ray selected by the nondeleting 2022 construction.

The main proof explicitly separates fused and untouched source
vertices. It NEVER infers equality merely from the noninjective
scope-back τ or assumes a principal-output equivalence.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Identity substitution for the unscoped, fully coloured source term algebra. -/
private theorem trackA2_source_subst_id {σ : Signature} (t : Term σ) :
    Term.subst (fun x => Term.var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst
        (fun x => Term.var x) (args i)) = Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- For every source term, collision-free fused reembedding commutes
with full recursive colour erasure. -/
theorem DiagramOver.paper2022OldReembed_underlying
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (δ.paper2022OldReembed e₀ t).underlying =
      δ.paper2022OldReembed e₀ (t.underlying) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => (δ.paper2022OldReembed e₀ (args i)).underlying) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => δ.paper2022OldReembed e₀ ((args i).underlying))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- Heterogeneous substitution commutes with recursive colour erasure
whenever its variable images are plain. This handles arbitrary old
and new variable scope types, with all nested signature constructors. -/
theorem ScopedTerm.underlying_substAcross_plain
    {ι κ : Type}
    (θ : ι → Nat → ScopedTerm σ κ)
    (hθ : ∀ v x, (θ v x).underlying = θ v x)
    (t : ScopedTerm σ ι) :
    (ScopedTerm.substAcross θ t).underlying =
      ScopedTerm.substAcross θ (t.underlying) := by
  induction t with
  | var v x => exact hθ v x
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => (ScopedTerm.substAcross θ (args i)).underlying) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.substAcross θ ((args i).underlying))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- The concrete forward source-policy map is plain: the selected
MGU's variable images are mathematically plain, and untouched
vertices remain variables. -/
theorem DiagramOver.paper2022ForwardScope_plain
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (x : Nat) :
    (δ.paper2022ForwardScope e₀ u v x).underlying =
      δ.paper2022ForwardScope e₀ u v x := by
  by_cases hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀
  · rw [δ.paper2022ForwardScope_fused e₀ u v hv x]
    rw [δ.paper2022OldReembed_underlying]
    have hp := δ.selectedEdgePrincipal_plain e₀ u v x
    have hu : (u.substitution v x).underlying = u.substitution v x := by
      rw [← ScopedTerm.eraseColours_eq_underlying]
      exact hp.eraseColours_eq
    rw [hu]
  · let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀} :=
      ⟨v, ⟨fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩⟩
    rw [show δ.paper2022ForwardScope e₀ u v x =
        ScopedTerm.var
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
            (.inl old)) x from δ.paper2022ForwardScope_untouched e₀ u old x]
    rfl

/-- The EXACT SOURCE selected ray at either end of a genuine retained
link is the forward image of the ACTUAL old linked ray.

The new source selection and new graph endpoint are not invented:
the proof uses the corresponding Fin-indexed original edge, the
actual nondeleting Phi+phi selected ray, and the verified source-port
decoder. This assertion preserves full signed, coloured constructors,
not just the underlying erased equation. -/
theorem DiagramOver.paper2022ForwardScope_retainedSide_raw
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    let oldEdge := (indices.edge.forward e).val
    let w := if side then Δ.diagram.presentation.graph.target e
      else Δ.diagram.presentation.graph.source e
    let ray := if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.oldEdgeSideScopedTerm oldEdge side) =
        ScopedTerm.fromTerm w ray := by
  classical
  let g := δ.diagram.presentation.graph
  let indices := g.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  let oldEdge := (indices.edge.forward e).val
  let p := δ.portAtEdgeSide oldEdge side
  let w := if side then Δ.diagram.presentation.graph.target e
    else Δ.diagram.presentation.graph.source e
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let r := c.selectedRay e side
  let traced := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution e side
  let oldRay := δ.oldEdgeSideIndexedRay oldEdge side
  have hnew : w = indices.vertex.backward (g.contractVertex e₀ p.vertex) := by
    cases side <;> rfl
  have hraw : (if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value) = r.value := by
    cases side <;> rfl
  change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.oldEdgeSideScopedTerm oldEdge side) =
    ScopedTerm.fromTerm w
      (if side then (Δ.diagram.presentation.map.edge e).right.value
        else (Δ.diagram.presentation.map.edge e).left.value)
  rw [hraw]
  by_cases hv : p.vertex = g.source e₀ ∨ p.vertex = g.target e₀
  · have hwFused : w = indices.vertex.backward (.inr ()) := by
      rw [hnew]
      rcases hv with hs | ht
      · rw [hs, g.contractVertex_source]
      · rw [ht, g.contractVertex_target]
    have hcoh := δ.paper2022InstanceRelabelling_coherentValue
      hi ho hc e₀ u e side
    change (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
        Term.subst (δ.paper2022VertexInstance e₀ u w) r.value at hcoh
    have hcanonical : (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) = traced.value := by
      cases side <;> rfl
    have hid : δ.paper2022VertexInstance e₀ u w =
        (fun x => Term.var x) := by
      funext x
      unfold DiagramOver.paper2022VertexInstance
      rw [hwFused, indices.vertex.rightInv]
    rw [hid, trackA2_source_subst_id] at hcoh
    have hr : r.value =
        (ScopedTerm.subst u.substitution
          (δ.oldEdgeSideScopedTerm oldEdge side)).toSource
            (ScopeCode.forFin g.vertexCount) := by
      calc
        r.value = traced.value := hcoh.symm.trans hcanonical
        _ = _ := δ.canonicalTracedRetainedRay_value
          hi e₀ indices u.substitution e side
    have hforward : ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.oldEdgeSideScopedTerm oldEdge side) =
        δ.paper2022OldReembed e₀
          (ScopedTerm.subst u.substitution
            (δ.oldEdgeSideScopedTerm oldEdge side)) := by
      change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
          (ScopedTerm.fromTerm p.vertex oldRay.value) =
        δ.paper2022OldReembed e₀
          (ScopedTerm.subst u.substitution
            (ScopedTerm.fromTerm p.vertex oldRay.value))
      exact δ.paper2022ForwardScope_endpoint_term e₀ u p.vertex hv oldRay.value
    calc
      _ = δ.paper2022OldReembed e₀
          (ScopedTerm.subst u.substitution
            (δ.oldEdgeSideScopedTerm oldEdge side)) := hforward
      _ = ScopedTerm.fromTerm (indices.vertex.backward (.inr ()))
          ((ScopedTerm.subst u.substitution
            (δ.oldEdgeSideScopedTerm oldEdge side)).toSource
              (ScopeCode.forFin g.vertexCount)) :=
          δ.paper2022OldReembed_fromTerm e₀ _
      _ = ScopedTerm.fromTerm w r.value := by
          rw [hwFused, hr]
  · let old : {v : Fin g.vertexCount //
        v ≠ g.source e₀ ∧ v ≠ g.target e₀} :=
      ⟨p.vertex, ⟨fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩⟩
    have hcontract : g.contractVertex e₀ p.vertex = .inl old := by
      unfold FiniteMultigraph.contractVertex
      split_ifs with hs ht
      · exact (old.property.1 hs).elim
      · exact (old.property.2 ht).elim
      · rfl
    have hwOld : w = indices.vertex.backward (.inl old) := by
      rw [hnew, hcontract]
    have htrace := δ.canonicalTracedRetainedRay_port
      hi e₀ indices u.substitution e side
    change δ.canonicalPortDecode e₀ indices
      ⟨w, traced.index.val⟩ = some p at htrace
    have hdecode : δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward (.inl old), traced.index.val⟩ =
        some p := by
      rw [← hwOld]
      exact htrace
    rw [δ.canonicalPortDecode_untouched e₀ indices old traced.index.val]
      at hdecode
    have hposition : traced.index.val = p.position :=
      congrArg RayPort.position (Option.some.inj hdecode)
    have hsame := c.samePosition e side
    have hpos : r.index.val = traced.index.val := by
      change r.index.val =
        (if side then (d.presentation.map.edge e).right.index.val
        else (d.presentation.map.edge e).left.index.val) at hsame
      cases side <;> exact hsame
    have hlabel : c.label w = δ.diagram.presentation.map.vertex p.vertex + 1 := by
      change δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward w) =
        δ.diagram.presentation.map.vertex p.vertex + 1
      rw [hwOld, indices.vertex.rightInv]
      rfl
    let rawOld := δ.paper2022OldEdgeSideRay fused oldEdge side
    let atLabel : IndexedRay (δ.withFusedStar fused) (c.label w) :=
      hlabel.symm ▸ rawOld
    have hchosen : r.value = rawOld.value := by
      calc
        r.value = atLabel.value := IndexedRay.value_eq_of_position r atLabel (by
          rw [hpos, IndexedRay.transportSource_position hlabel.symm rawOld,
            δ.paper2022OldEdgeSideRay_position]
          exact hposition)
        _ = rawOld.value := IndexedRay.transportSource_value hlabel.symm rawOld
    have hforward : ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.oldEdgeSideScopedTerm oldEdge side) =
        ScopedTerm.fromTerm (indices.vertex.backward (.inl old)) rawOld.value := by
      change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (ScopedTerm.fromTerm old.val oldRay.value) =
        ScopedTerm.fromTerm (indices.vertex.backward (.inl old)) rawOld.value
      have h := δ.paper2022ForwardScope_untouched_term e₀ u old oldRay.value
      exact h
    have hmatch : ScopedTerm.fromTerm (indices.vertex.backward (.inl old))
        rawOld.value = ScopedTerm.fromTerm w r.value := by
      rw [hwOld, hchosen]
      rfl
    exact hforward.trans hmatch

/-- Literal transport of the ENTIRE underlying equation on every
surviving graph edge, not just its image under the noninjective τ.

Each side follows by erasing the genuine colour-preserving linked
source ray equality, using automatic plainness of the selected MGU.
Both side equations remain indexed by the real contracted Fin edge. -/
theorem DiagramOver.paper2022RetainedRawTransport_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    δ.Paper2022RetainedRawTransport hi ho hc e₀ u := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  intro e
  let e' := indices.edge.backward e
  have hside (side : Bool) :
      ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (if side then (δ.underlyingEquation e.val).rhs
          else (δ.underlyingEquation e.val).lhs) =
      (if side then (Δ.underlyingEquation e').rhs
        else (Δ.underlyingEquation e').lhs) := by
    let w := if side then Δ.diagram.presentation.graph.target e'
      else Δ.diagram.presentation.graph.source e'
    let ray := if side then (Δ.diagram.presentation.map.edge e').right.value
      else (Δ.diagram.presentation.map.edge e').left.value
    have hraw := δ.paper2022ForwardScope_retainedSide_raw
      hi ho hc e₀ u e' side
    have hOldEdge : (indices.edge.forward e').val = e.val :=
      congrArg Subtype.val (indices.edge.rightInv e)
    change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.oldEdgeSideScopedTerm (indices.edge.forward e').val side) =
      ScopedTerm.fromTerm w ray at hraw
    rw [hOldEdge] at hraw
    have hplain := δ.paper2022ForwardScope_plain e₀ u
    have heq := δ.oldEdgeSideScopedTerm_underlying e.val side
    have hcommute := ScopedTerm.underlying_substAcross_plain
      (δ.paper2022ForwardScope e₀ u) hplain
      (δ.oldEdgeSideScopedTerm e.val side)
    have hnewEq :
        (if side then (Δ.underlyingEquation e').rhs
          else (Δ.underlyingEquation e').lhs) =
        ScopedTerm.fromTerm w (Term.underlying ray) := by
      cases side <;> rfl
    rw [hnewEq]
    calc
      _ = ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
          ((δ.oldEdgeSideScopedTerm e.val side).underlying) :=
        congrArg (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)) heq.symm
      _ = (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
          (δ.oldEdgeSideScopedTerm e.val side)).underlying := hcommute.symm
      _ = (ScopedTerm.fromTerm w ray).underlying :=
        congrArg ScopedTerm.underlying hraw
      _ = ScopedTerm.fromTerm w (Term.underlying ray) :=
        (ScopedTerm.fromTerm_underlying w ray).symm
  exact ⟨hside false, hside true⟩

/-- The completed reverse principal-output instance follows from
the ACTUAL source, without additional linked/free transport axioms.
The only principal substitutions are the explicit chosen mathematical
selected-edge MGU, old remainder principal and new residual principal.
The conclusion is a single COMMON reverse instance at every genuine
free-ray occurrence. -/
theorem DiagramOver.paper2022Principal_reverseInstance_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.contractEdge
      hi ho hc e₀ u).PrincipalProblemSolution) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.contractEdgeFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.subst μ
          (δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p)) =
          ν.actualisation q :=
  δ.paper2022Principal_reverseInstance_of_retained_source hi ho hc e₀ u r ν
    (δ.paper2022RetainedRawTransport_source hi ho hc e₀ u)

end TranscendentalSyntax.SourceStellar
