import TranscendentalSyntax.TrackBWitnessMultiplicity
import TranscendentalSyntax.RayInjectiveSaturation

/-!
# Track B1.0 — ray-injective maximality of the two repeated-output diagrams

The source diagram variants must not be silently conflated: this file
is specifically about \`RayInjectiveSaturated\`, the explicitly
restricted ES2020/thesis-inspired source-diagram extension domain.

The only free ray of each one-edge candidate is the ground neutral
\`a\`, which has no selected colour. Any source dependency edge must
have selected colour at both ends. We prove this contradiction for
*every* alpha-equivalent raw constellation presentation, not only the
fixture's chosen \`Φ\` representative.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- In any alpha-equivalent source representation, the ray at source
    index 0, position 0 is neutral and hence unselectable. -/
theorem unselectable_zero
    (ε : DiagramOver (quotientOfRaw Φ) C)
    (r : IndexedRay ε.raw 0)
    (hr : r.index.val = 0) :
    ¬ HasSelectedColour C r.value := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram true) ε
  have hraw : renameRawConstellation ρ Φ = ε.raw := by
    simpa only [diagram, presentedDiagramOver] using hρ
  have hs : ε.raw 0 =
      some ⟨2, renameStar (ρ 0).forward centre⟩ := by
    rw [← hraw]
    simp [renameRawConstellation, renameRawStar, Φ]
  let s : IndexedRay ε.raw 0 :=
    { count := 2
      star := renameStar (ρ 0).forward centre
      found := hs
      index := 0 }
  have hv : r.value = s.value :=
    IndexedRay.value_eq_of_position r s (by simpa [s] using hr)
  have hn : ¬ HasSelectedColour C (centre (0 : Fin 2)) := by
    intro hc
    change (∃ i : Fin 0,
      HasSelectedColour C (Fin.elim0 i : Term σ)) at hc
    exact Fin.elim0 hc.choose
  intro hc
  apply hn
  rw [hv] at hc
  have hren :
      HasSelectedColour C
        (Term.rename (ρ 0).forward (centre (0 : Fin 2))) := by
    simpa only [s, IndexedRay.value, renameStar] using hc
  exact (hasSelectedColour_rename C (ρ 0).forward
    (centre (0 : Fin 2))).mp hren

/-- Changing a source-template index by a proved equality does not
    change the actual ray position or value. The equality of indices
    is not an equality of source-star values. -/
private theorem ray_index_cast_value
    {raw : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay raw i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

private theorem ray_index_cast_position
    {raw : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay raw i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

private theorem left_new_impossible
    (first : Bool)
    (ε : DiagramOver (quotientOfRaw Φ) C)
    (f : DiagramEmbedding (diagram first) ε)
    (hi : DiagramRayInjective ε)
    (v : Fin (diagram first).diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  by_cases hnew : ∃ t, f.edge.forward t = e
  · exact hnew
  · exfalso
    have hp := new_left_edge_forces_free_port f hi v e hsrc
      (fun t h => hnew ⟨t, h⟩)
    have hfree := onlyFree first
      ⟨v, (ε.diagram.presentation.leftPort e).position⟩ hp
    have hv : v = (0 : Fin 2) := congrArg RayPort.vertex hfree
    have hpos : (ε.diagram.presentation.leftPort e).position = 0 :=
      congrArg RayPort.position hfree
    let r := (ε.diagram.presentation.map.edge e).left
    have hr : r.index.val = 0 := hpos
    have hlabel : (ε.diagram.presentation.map.edge e).source = 0 := by
      calc
        (ε.diagram.presentation.map.edge e).source =
            ε.diagram.presentation.map.vertex
              (ε.diagram.presentation.graph.source e) :=
          ε.diagram.presentation.map.preservesSource e
        _ = ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hsrc
        _ = (diagram first).diagram.presentation.map.vertex v :=
          (f.starLabel v).symm
        _ = 0 := by rw [hv]; rfl
    let r0 : IndexedRay ε.raw 0 := hlabel ▸ r
    have hr0 : r0.index.val = 0 := by
      exact (ray_index_cast_position hlabel r).trans hr
    have hc0 : HasSelectedColour C r0.value := by
      rw [ray_index_cast_value hlabel r]
      exact (ε.diagram.presentation.map.edge e).dual.1
    exact unselectable_zero ε r0 hr0 hc0

private theorem right_new_impossible
    (first : Bool)
    (ε : DiagramOver (quotientOfRaw Φ) C)
    (f : DiagramEmbedding (diagram first) ε)
    (hi : DiagramRayInjective ε)
    (v : Fin (diagram first).diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  by_cases hnew : ∃ t, f.edge.forward t = e
  · exact hnew
  · exfalso
    have hp := new_right_edge_forces_free_port f hi v e hdst
      (fun t h => hnew ⟨t, h⟩)
    have hfree := onlyFree first
      ⟨v, (ε.diagram.presentation.rightPort e).position⟩ hp
    have hv : v = (0 : Fin 2) := congrArg RayPort.vertex hfree
    have hpos : (ε.diagram.presentation.rightPort e).position = 0 :=
      congrArg RayPort.position hfree
    let r := (ε.diagram.presentation.map.edge e).right
    have hr : r.index.val = 0 := hpos
    have hlabel : (ε.diagram.presentation.map.edge e).target = 0 := by
      calc
        (ε.diagram.presentation.map.edge e).target =
            ε.diagram.presentation.map.vertex
              (ε.diagram.presentation.graph.target e) :=
          ε.diagram.presentation.map.preservesTarget e
        _ = ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hdst
        _ = (diagram first).diagram.presentation.map.vertex v :=
          (f.starLabel v).symm
        _ = 0 := by rw [hv]; rfl
    let r0 : IndexedRay ε.raw 0 := hlabel ▸ r
    have hr0 : r0.index.val = 0 := by
      exact (ray_index_cast_position hlabel r).trans hr
    have hc0 : HasSelectedColour C r0.value := by
      rw [ray_index_cast_value hlabel r]
      exact (ε.diagram.presentation.map.edge e).dual.2.1
    exact unselectable_zero ε r0 hr0 hc0

/-- The previously verified one-edge diagram is maximal among ALL
    ray-injective source-diagram extensions over this fixed
    alpha-quotient constellation. No fixed-raw or finite-search
    exhaustiveness assumption is used. -/
theorem candidate_ray_injective_saturated (first : Bool) :
    RayInjectiveSaturated
      (⟨chosenDiagram first, rayInjective first⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) C) := by
  intro e hext
  have hextCopy := hext
  obtain ⟨δ', ε, hd, he, ⟨g⟩⟩ := hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hextCopy
    (diagram first) ε rfl he
  have hi : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [he]
      exact e.property
    exact h
  have hl := left_new_impossible first ε f hi
  have hr := right_new_impossible first ε f hi
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f hl hr
  have heq : sourceDiagramOf ε = chosenDiagram first := by
    exact (sourceDiagram_eq_of_iso iso).symm
  change SourceExtension e.val (chosenDiagram first)
  rw [← he]
  rw [heq]
  exact sourceExtension_refl (chosenDiagram first)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
