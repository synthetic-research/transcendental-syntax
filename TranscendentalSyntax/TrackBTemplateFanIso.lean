import TranscendentalSyntax.TrackBTemplateFanSaturation
import TranscendentalSyntax.TrackBPairIso

/-!
# Track B — reconstruct the canonical fan from source-labelled ports

This is the certificate-to-isomorphism bridge. It does not posit that
arbitrary two-edge source diagrams satisfy the certificate. That is a
separate theorem about connectedness and the two source-template links.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem finThreeCases (v : Fin 3) :
    v = (0 : Fin 3) ∨ v = (1 : Fin 3) ∨ v = (2 : Fin 3) := by
  have hv := v.isLt
  change v.val < 3 at hv
  by_cases h0 : v.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : v.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · right
      right
      have h2 : v.val = 2 := by omega
      exact Fin.ext h2

/-- Two distinct edges realizing the canonical ground template links
    on three appropriately labelled vertices give a genuine embedding
    of the canonical two-edge fan. No graph-size or enumeration limit
    on the target is required. -/
theorem templateFan_embedding_of_ports
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (pos neg1 neg2 : Fin δ.diagram.presentation.graph.vertexCount)
    (edge1 edge2 : Fin δ.diagram.presentation.graph.edgeCount)
    (hpos : δ.diagram.presentation.map.vertex pos = 0)
    (hneg1 : δ.diagram.presentation.map.vertex neg1 = 1)
    (hneg2 : δ.diagram.presentation.map.vertex neg2 = 2)
    (hedges : edge1 ≠ edge2)
    (hport1 : SameUndirectedLink
      (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨neg1, 0⟩
      (δ.diagram.presentation.leftPort edge1)
      (δ.diagram.presentation.rightPort edge1))
    (hport2 : SameUndirectedLink
      (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨neg2, 0⟩
      (δ.diagram.presentation.leftPort edge2)
      (δ.diagram.presentation.rightPort edge2)) :
    Nonempty (DiagramEmbedding templateFan δ) := by
  let vertexMap : Fin 3 → Fin δ.diagram.presentation.graph.vertexCount :=
    fun v => if v.val = 0 then pos else if v.val = 1 then neg1 else neg2
  have labels (v : Fin 3) :
      δ.diagram.presentation.map.vertex (vertexMap v) = v.val := by
    rcases finThreeCases v with hv | hv | hv
    · subst v
      exact hpos
    · subst v
      exact hneg1
    · subst v
      exact hneg2
  have vinj : Function.Injective vertexMap := by
    intro u v h
    apply Fin.ext
    calc
      u.val = δ.diagram.presentation.map.vertex (vertexMap u) :=
        (labels u).symm
      _ = δ.diagram.presentation.map.vertex (vertexMap v) :=
        congrArg δ.diagram.presentation.map.vertex h
      _ = v.val := labels v
  let edgeMap : Fin 2 → Fin δ.diagram.presentation.graph.edgeCount :=
    fun e => if e.val = 0 then edge1 else edge2
  have einj : Function.Injective edgeMap := by
    intro u v h
    rcases splitFinTwo u with hu | hu <;>
      rcases splitFinTwo v with hv | hv
    · exact hu.trans hv.symm
    · subst u
      subst v
      have impossible : edge1 = edge2 := by
        simpa [edgeMap] using h
      exact False.elim (hedges impossible)
    · subst u
      subst v
      have impossible : edge2 = edge1 := by
        simpa [edgeMap] using h
      exact False.elim (hedges impossible.symm)
    · exact hu.trans hv.symm
  refine ⟨{
    vertex := ⟨vertexMap, vinj⟩
    edge := ⟨edgeMap, einj⟩
    starLabel := ?_
    rayLink := ?_
  }⟩
  · intro v
    change v.val = δ.diagram.presentation.map.vertex (vertexMap v)
    exact (labels v).symm
  · intro e
    rcases splitFinTwo e with he | he
    · subst e
      change SameUndirectedLink
        (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨neg1, 0⟩
        (δ.diagram.presentation.leftPort edge1)
        (δ.diagram.presentation.rightPort edge1)
      exact hport1
    · subst e
      change SameUndirectedLink
        (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨neg2, 0⟩
        (δ.diagram.presentation.leftPort edge2)
        (δ.diagram.presentation.rightPort edge2)
      exact hport2

/-- A source-verified certificate upgrades to full labelled undirected
    diagram isomorphism in the selected template-simple domain. -/
theorem templateFan_iso_of_ports
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (ht : TemplateSimpleRayLinks δ.diagram.presentation)
    (pos neg1 neg2 : Fin δ.diagram.presentation.graph.vertexCount)
    (edge1 edge2 : Fin δ.diagram.presentation.graph.edgeCount)
    (hpos : δ.diagram.presentation.map.vertex pos = 0)
    (hneg1 : δ.diagram.presentation.map.vertex neg1 = 1)
    (hneg2 : δ.diagram.presentation.map.vertex neg2 = 2)
    (hedges : edge1 ≠ edge2)
    (hport1 : SameUndirectedLink
      (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨neg1, 0⟩
      (δ.diagram.presentation.leftPort edge1)
      (δ.diagram.presentation.rightPort edge1))
    (hport2 : SameUndirectedLink
      (⟨pos, 1⟩ : RayPort δ.diagram.presentation.graph)
      ⟨neg2, 0⟩
      (δ.diagram.presentation.leftPort edge2)
      (δ.diagram.presentation.rightPort edge2)) :
    Nonempty (DiagramOverIsomorphism templateFan δ) := by
  obtain ⟨emb⟩ := templateFan_embedding_of_ports δ pos neg1 neg2
    edge1 edge2 hpos hneg1 hneg2 hedges hport1 hport2
  exact templateSimple_fan_embedding_is_iso δ emb ht

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
