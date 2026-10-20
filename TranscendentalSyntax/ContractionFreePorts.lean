import TranscendentalSyntax.Paper2022FusedFreeActualisation
import TranscendentalSyntax.ContractionRayInjectivity
import TranscendentalSyntax.ContractionPortDecoder

/-!
# Free ports of the residual

Free ray occurrences of the residual over Φ+φ correspond exactly to those of
the old diagram (`contractEdgeFreePortIso`). Fused-endpoint and untouched
free rays survive, and no new free ray appears.

This module merges `Paper2022FusedFreePort`, `Paper2022UntouchedFreePorts`, `ContractionFreePorts` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Distinguishing a source free ray from a free contracted port

Originally Study 51.

The proof about full coloured fused star values has to establish
that the new ray is *actually free* in the new diagram, not merely
a valid indexed ray of the source. The old-to-new ray PORT decoder
prevents a surviving link from accidentally consuming that ray.

The statements here are about the real quotient-level nondeleting
2022 Φ+φ diagram constructed in #48 (correct in #49 and fusion-ready
in #50), not the intermediate occurrence-expanded diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Every new source graph edge-end port decodes to EXACTLY the
corresponding original source occurrence port. This strengthens
the position-only relabelling theorem by composing the old-port trace.
No equality of raw ray terms or stars is used. -/
theorem DiagramOver.paper2022Residual_endPort_decodes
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
    δ.canonicalPortDecode e₀ indices (Δ.portAtEdgeSide e side) =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  change δ.canonicalPortDecode e₀ indices
    ((c.toDiagramOver).portAtEdgeSide e side) =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side)
  rw [c.portAtEdgeSide_eq e side]
  have ht := δ.canonicalTracedRetainedRay_port
    hi e₀ indices u.substitution e side
  cases side with
  | false =>
      change δ.canonicalPortDecode e₀ indices
        ⟨indices.toFiniteMultigraph.source e,
          (δ.canonicalTracedRetainedRay hi e₀ indices
            u.substitution e false).index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val false)
      exact ht
  | true =>
      change δ.canonicalPortDecode e₀ indices
        ⟨indices.toFiniteMultigraph.target e,
          (δ.canonicalTracedRetainedRay hi e₀ indices
            u.substitution e true).index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val true)
      exact ht

/-- A genuinely available ray position in the #48 diagram whose
canonical port decoder identifies an originally FREE occurrence is
itself free. Otherwise the new edge would decode to an old link
incident at that old free occurrence, a contradiction. -/
theorem DiagramOver.paper2022Residual_free_of_decodes
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (q : RayPort
      (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph)
    (hq : PortAvailable
      (δ.contractEdge hi ho hc e₀ u) q)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hdecode : δ.canonicalPortDecode e₀
      (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀) q =
        some p.val) :
    FreePort
      (δ.contractEdge hi ho hc e₀ u) q := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  refine ⟨hq, ?_⟩
  rintro ⟨e, he⟩
  have hends := δ.paper2022Residual_endPort_decodes hi ho hc e₀ u
  rcases he with hl | hr
  · have hq' : δ.canonicalPortDecode e₀ indices
        (Δ.portAtEdgeSide e false) = some p.val := by
      change δ.canonicalPortDecode e₀ indices
        (Δ.diagram.presentation.leftPort e) = some p.val
      rw [hl]
      exact hdecode
    have hport : δ.portAtEdgeSide (indices.edge.forward e).val false =
        p.val := Option.some.inj ((hends e false).symm.trans hq')
    exact p.property.2 ⟨(indices.edge.forward e).val, Or.inl hport⟩
  · have hq' : δ.canonicalPortDecode e₀ indices
        (Δ.portAtEdgeSide e true) = some p.val := by
      change δ.canonicalPortDecode e₀ indices
        (Δ.diagram.presentation.rightPort e) = some p.val
      rw [hr]
      exact hdecode
    have hport : δ.portAtEdgeSide (indices.edge.forward e).val true =
        p.val := Option.some.inj ((hends e true).symm.trans hq')
    exact p.property.2 ⟨(indices.edge.forward e).val, Or.inr hport⟩

/-- The fused vertex of the genuine paper-source diagram has the
actual added star at index zero, even when the ambient original
constellation has infinitely many old templates. -/
theorem DiagramOver.paper2022Residual_fusedVertexLabel
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    Δ.diagram.presentation.map.vertex (indices.vertex.backward (.inr ())) = 0 := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  change δ.shiftedContractionVertexLabel e₀
    (indices.vertex.forward (indices.vertex.backward (.inr ()))) = 0
  rw [indices.vertex.rightInv]
  rfl

/-- Genuine free-ray existence in the literal 2022 new source:
for each old FREE selected-endpoint ray, one new residual FREE port
is backed by an actual coloured IndexedRay of the freshly fused star.
The port decodes to exactly that old occurrence and its value
implements the selected MGU's first actualisation stage.

This does not assert a global principal solution of the new diagram,
or free-ray coverage at untouched vertices: those are separate steps
before the full published actualisation Lemma 2.24. -/
theorem DiagramOver.paper2022FusedFreeRay_is_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val ∧
      ∃ r : IndexedRay (δ.withFusedStar
          (δ.canonicalResidualRawStar e₀ u.substitution)) 0,
        r.index.val = q.val.position ∧
        r.value = (ScopedTerm.subst u.substitution
          (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  obtain ⟨j, hdecode, hvalue⟩ :=
    δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
  let q : RayPort Δ.diagram.presentation.graph :=
    ⟨indices.vertex.backward (.inr ()), j.val⟩
  have hlabel : Δ.diagram.presentation.map.vertex q.vertex = 0 :=
    δ.paper2022Residual_fusedVertexLabel hi ho hc e₀ u
  have havailable : PortAvailable Δ q := by
    refine ⟨alphaClassOfRaw fused, ?_, ?_⟩
    · change (quotientOfRaw (δ.withFusedStar fused))
        (Δ.diagram.presentation.map.vertex q.vertex) =
          some (alphaClassOfRaw fused)
      rw [hlabel]
      rfl
    · exact j.isLt
  have hfree : FreePort Δ q :=
    δ.paper2022Residual_free_of_decodes hi ho hc e₀ u
      q havailable p hdecode
  refine ⟨⟨q, hfree⟩, hdecode,
    δ.paper2022FusedIndexedRay fused j, ?_, ?_⟩
  · rfl
  · exact hvalue

end TranscendentalSyntax.SourceStellar


/-!
## Untouched free occurrences in the literal 2022 Φ+φ

Originally Study 52.

PR #51 proved that every originally free selected-endpoint ray has an
actual FREE occurrence in the new source diagram, with full coloured
substitution value. Here we add every originally FREE occurrence at
an UNTOUCHED graph vertex. The old source star remains literally
unchanged at its shifted source template label; but proof of free
status still uses the exact residual edge-port decoder.

Repeated templates, self-loops and original graph multiplicities are
not quotiented away.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- For every originally FREE untouched-vertex ray, the actual
nondeleting Φ+φ residual has that exact same source ray (no selected
substitution applied at the retained raw template), at the SAME
finite position. It is genuinely FREE in the new diagram.

This is not an equality of original and new *scoped* actualisations:
the new vertex has a different scope, and the principal global
residual unifier is not yet constructed. -/
theorem DiagramOver.paper2022UntouchedFreeRay_is_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val ∧
      ∃ r : IndexedRay (δ.withFusedStar
          (δ.canonicalResidualRawStar e₀ u.substitution))
          (Δ.diagram.presentation.map.vertex q.val.vertex),
        r.index.val = q.val.position ∧
        r.value =
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀} :=
    ⟨p.val.vertex, hv⟩
  let v := indices.vertex.backward (.inl old)
  let q : RayPort Δ.diagram.presentation.graph := ⟨v, p.val.position⟩
  have hlabel :
      Δ.diagram.presentation.map.vertex v =
        δ.diagram.presentation.map.vertex p.val.vertex + 1 := by
    change δ.shiftedContractionVertexLabel e₀
        (indices.vertex.forward (indices.vertex.backward (.inl old))) =
          δ.diagram.presentation.map.vertex p.val.vertex + 1
    rw [indices.vertex.rightInv]
    rfl
  have havailable : PortAvailable Δ q := by
    obtain ⟨s, hs, hb⟩ := p.property.1
    refine ⟨s, ?_, hb⟩
    change (quotientOfRaw (δ.withFusedStar fused))
      (Δ.diagram.presentation.map.vertex v) = some s
    rw [hlabel]
    change (quotientOfRaw δ.raw)
      (δ.diagram.presentation.map.vertex p.val.vertex) = some s
    rw [δ.identifies]
    exact hs
  have hdecode : δ.canonicalPortDecode e₀ indices q = some p.val := by
    change δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inl old), p.val.position⟩ = some p.val
    exact δ.canonicalPortDecode_untouched e₀ indices old p.val.position
  have hfree : FreePort Δ q :=
    δ.paper2022Residual_free_of_decodes hi ho hc e₀ u
      q havailable p hdecode
  let rOld := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  have hrOld :
      δ.raw (δ.diagram.presentation.map.vertex p.val.vertex) =
        some (⟨rOld.count, rOld.star⟩ : RawStar σ) := rOld.found
  let rNew : IndexedRay (δ.withFusedStar fused)
      (Δ.diagram.presentation.map.vertex q.vertex) := {
    count := rOld.count
    star := rOld.star
    found := by
      rw [hlabel]
      change δ.raw (δ.diagram.presentation.map.vertex p.val.vertex) =
        some (⟨rOld.count, rOld.star⟩ : RawStar σ)
      exact hrOld
    index := rOld.index
  }
  refine ⟨⟨q, hfree⟩, hdecode, rNew, ?_, ?_⟩
  · exact (Classical.choose_spec
      (δ.rawRayAtAvailablePort p.val p.property.1))
  · rfl

/-- Every ORIGINAL free occurrence, whether at a fusion endpoint or
at a distinct untouched vertex, survives as a genuine FREE occurrence
of the exact #48 2022 Φ+φ source diagram.

The decoder preserves original OCCURRENCE identity, not merely
(source-template-label,position), so this does not collapse repeated
templates. This is a surjective-in-the-reverse-direction relation:
new free occurrences are not yet proven to have no extras. -/
theorem DiagramOver.paper2022_all_original_free_rays_survive
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
  by_cases h : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀
  · obtain ⟨q, hp, _⟩ :=
      δ.paper2022FusedFreeRay_is_free hi ho hc e₀ u p h
    exact ⟨q, hp⟩
  · have hv :
        p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
        p.val.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      constructor
      · intro hs
        exact h (Or.inl hs)
      · intro ht
        exact h (Or.inr ht)
    obtain ⟨q, hp, _⟩ :=
      δ.paper2022UntouchedFreeRay_is_free hi ho hc e₀ u p hv
    exact ⟨q, hp⟩

end TranscendentalSyntax.SourceStellar


/-!
## No extra free occurrences in the real 2022 Φ+φ diagram

Originally Study 52.

The exact nondeleting source diagram is already constructed (#48),
jointly correct (#49), and closed under objective fusion (#50).
The source-port proofs now establish:
* every original free ray survives (#51 and Study 52 forward);
* every actual new AVAILABLE ray decodes to an old available ray;
* no decoded ray was consumed by the selected edge;
* the decoder is injective wherever it returns a genuine old port;
* all surviving new edges decode to their own old edge ends (#51).

Consequently a newly free ray cannot hide a used original ray.
This converse is about source ray OCCURRENCES, not source template
indices, and works with self-loops and repeated source templates.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Every genuinely FREE occurrence of #48's exact paper-style
nondeleting Φ+φ residual decodes to an originally FREE occurrence.
This is the converse of all_original_free_rays_survive.

No extra post-fusion solvability or principal-equation solution
hypothesis occurs; only the original objective fragment's premises
used to construct the genuine residual diagram. -/
theorem DiagramOver.paper2022Residual_newFree_decodes_oldFree
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (q : {q : RayPort
        (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph //
      FreePort (δ.contractEdge hi ho hc e₀ u) q}) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    ∃ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
  obtain ⟨p, hpAvailable, hpDecode⟩ :=
    δ.paper2022Residual_available_decodes hi ho hc e₀ u
      q.val q.property.1
  have hpSafe := δ.canonicalPortDecode_not_selected e₀ indices
    q.val p hpDecode
  have hpFree : FreePort δ p := by
    refine ⟨hpAvailable, ?_⟩
    rintro ⟨e, hused⟩
    have hne : e ≠ e₀ := by
      intro heq
      subst e
      exact hpSafe hused
    let oldEdge : δ.diagram.presentation.graph.ContractedEdges e₀ :=
      ⟨e, hne⟩
    let newEdge := indices.edge.backward oldEdge
    have hforward : indices.edge.forward newEdge = oldEdge :=
      indices.edge.rightInv oldEdge
    have hval : (indices.edge.forward newEdge).val = e :=
      congrArg Subtype.val hforward
    rcases hused with hl | hr
    · have hport :
          δ.portAtEdgeSide (indices.edge.forward newEdge).val false = p := by
        change δ.diagram.presentation.leftPort
          (indices.edge.forward newEdge).val = p
        rw [hval]
        exact hl
      have hdecoder := δ.paper2022Residual_endPort_decodes
        hi ho hc e₀ u newEdge false
      have hnewDecode : δ.canonicalPortDecode e₀ indices
          (Δ.portAtEdgeSide newEdge false) = some p := by
        exact hdecoder.trans (congrArg Option.some hport)
      have hnewPort :
          Δ.portAtEdgeSide newEdge false = q.val :=
        δ.canonicalPortDecode_injective_on_some
          e₀ indices _ _ p hnewDecode hpDecode
      exact q.property.2 ⟨newEdge, Or.inl hnewPort⟩
    · have hport :
          δ.portAtEdgeSide (indices.edge.forward newEdge).val true = p := by
        change δ.diagram.presentation.rightPort
          (indices.edge.forward newEdge).val = p
        rw [hval]
        exact hr
      have hdecoder := δ.paper2022Residual_endPort_decodes
        hi ho hc e₀ u newEdge true
      have hnewDecode : δ.canonicalPortDecode e₀ indices
          (Δ.portAtEdgeSide newEdge true) = some p := by
        exact hdecoder.trans (congrArg Option.some hport)
      have hnewPort :
          Δ.portAtEdgeSide newEdge true = q.val :=
        δ.canonicalPortDecode_injective_on_some
          e₀ indices _ _ p hnewDecode hpDecode
      exact q.property.2 ⟨newEdge, Or.inr hnewPort⟩
  exact ⟨⟨p, hpFree⟩, hpDecode⟩

/-- The exact 2022 source diagram's free rays are in BIJECTION with
the original diagram's FREE ray OCCURRENCES, via the actual canonical
port decoder. This is an isomorphism of occurrence-index families,
not an assertion of equality between α-quotiented actualised stars.

It handles self-loop fusion, new graph self-loops from parallel
surviving edges, repeated old source templates, and duplicated
ray VALUES by preserving each distinct finite port identity. -/
noncomputable def DiagramOver.contractEdgeFreePortIso
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort
         (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph //
       FreePort (δ.contractEdge hi ho hc e₀ u) q} := by
  classical
  let Δ := δ.contractEdge hi ho hc e₀ u
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let forward : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q} :=
    fun p => Classical.choose
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  let backward : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q} →
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
    fun q => Classical.choose
      (δ.paper2022Residual_newFree_decodes_oldFree hi ho hc e₀ u q)
  exact {
    forward := forward
    backward := backward
    leftInv := by
      intro p
      have hf := Classical.choose_spec
        (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
      have hb := Classical.choose_spec
        (δ.paper2022Residual_newFree_decodes_oldFree
          hi ho hc e₀ u (forward p))
      apply Subtype.ext
      exact Option.some.inj (hb.symm.trans hf)
    rightInv := by
      intro q
      have hb := Classical.choose_spec
        (δ.paper2022Residual_newFree_decodes_oldFree hi ho hc e₀ u q)
      have hf := Classical.choose_spec
        (δ.paper2022_all_original_free_rays_survive
          hi ho hc e₀ u (backward q))
      apply Subtype.ext
      exact δ.canonicalPortDecode_injective_on_some
        e₀ indices _ _ (backward q).val hf hb
  }

end TranscendentalSyntax.SourceStellar
