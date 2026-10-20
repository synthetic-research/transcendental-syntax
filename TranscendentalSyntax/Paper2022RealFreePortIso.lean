import TranscendentalSyntax.Paper2022DecoderPortSafety
import TranscendentalSyntax.Paper2022AvailablePortDecode
import TranscendentalSyntax.Paper2022PortDecoderUnique
import TranscendentalSyntax.Paper2022UntouchedFreePorts

/-!
# No extra free occurrences in the real 2022 Φ+φ diagram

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
        (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).diagram.presentation.graph //
      FreePort (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) q}) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    ∃ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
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
noncomputable def DiagramOver.paper2022RealFreePortIso
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort
         (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).diagram.presentation.graph //
       FreePort (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) q} := by
  classical
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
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
