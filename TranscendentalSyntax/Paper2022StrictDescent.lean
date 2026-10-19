import TranscendentalSyntax.Paper2022FusionEmbedding
import TranscendentalSyntax.ObjectiveCanonicalResidualDiagram

/-!
# Exact source-star agreement criterion for descending a diagram

The 2022 paper's fusion target is D[Φ + φ; A], not the larger
occurrence-expanded raw constellation constructed in PR #42.

This file isolates a *sufficient* and, for this specific unchanged
old-template vertex-labelling policy, *necessary* source-star
agreement condition. A source diagram over the expanded family
descends through the prescribed labels if those labels address
LITERALLY the same raw stars as the expanded diagram uses.

This is a local-source-star condition: arbitrary raw constellations
need not be isomorphic or have equal dependency graphs. Consequently,
we transport the actual IndexedRays and their Dual witnesses on
each graph edge, not an assumed global constellation equivalence.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Move an actual indexed ray to another source family and label
provided the complete raw star at the two labels is equal. The
numerical source ray position and fully coloured value stay put.
No α-equivalence, substitution or quotient reasoning is hidden. -/
def IndexedRay.relocateByRawStar
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    IndexedRay Φ' j where
  count := r.count
  star := r.star
  found := hstar.trans r.found
  index := r.index

@[simp] theorem IndexedRay.relocateByRawStar_value
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    (r.relocateByRawStar hstar).value = r.value := rfl

@[simp] theorem IndexedRay.relocateByRawStar_position
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    (r.relocateByRawStar hstar).index.val = r.index.val := rfl

/-- Local source-family change for a genuine graph homomorphism.

The source and target families need only agree at the actual source
star labels of the finite graph, not at any unrelated ambient star.
The target vertex labels may identify different graph occurrences
when the raw stars genuinely agree. -/
def GraphHomomorphism.relabelByRawStars
    {Φ Φ' : RawConstellation σ} {g : FiniteMultigraph}
    (h : GraphHomomorphism Φ A g)
    (label : Fin g.vertexCount → Nat)
    (hstar : ∀ v, Φ' (label v) = Φ (h.vertex v)) :
    GraphHomomorphism Φ' A g where
  vertex := label
  vertexDefined := by
    intro v
    change (Φ' (label v)).isSome = true
    rw [hstar v]
    exact h.vertexDefined v
  edge := fun e =>
    let hleft : Φ' (label (g.source e)) = Φ ((h.edge e).source) := by
      calc
        Φ' (label (g.source e)) = Φ (h.vertex (g.source e)) :=
          hstar (g.source e)
        _ = Φ ((h.edge e).source) :=
          congrArg Φ (h.preservesSource e).symm
    let hright : Φ' (label (g.target e)) = Φ ((h.edge e).target) := by
      calc
        Φ' (label (g.target e)) = Φ (h.vertex (g.target e)) :=
          hstar (g.target e)
        _ = Φ ((h.edge e).target) :=
          congrArg Φ (h.preservesTarget e).symm
    {
      source := label (g.source e)
      target := label (g.target e)
      left := (h.edge e).left.relocateByRawStar hleft
      right := (h.edge e).right.relocateByRawStar hright
      dual := by
        simpa only [IndexedRay.relocateByRawStar_value] using (h.edge e).dual
    }
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

/-- Local star agreement is enough to descend an entire connected
simple-link diagram into a smaller source family, with no new Dual,
edge-injectivity, or source-template index distinctness hypothesis. -/
def PresentedDiagram.relabelByRawStars
    {Φ Φ' : RawConstellation σ}
    (d : PresentedDiagram Φ A)
    (label : Fin d.presentation.graph.vertexCount → Nat)
    (hstar : ∀ v, Φ' (label v) =
      Φ (d.presentation.map.vertex v)) :
    PresentedDiagram Φ' A where
  presentation := {
    graph := d.presentation.graph
    map := d.presentation.map.relabelByRawStars label hstar
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- For each untouched original graph vertex, its entire coloured
source star, after scoped substitution and Nat reification, agrees
LITERALLY with the original template. This condition is not claimed
to follow from correctness or principal unification. -/
def DiagramOver.Paper2022UntouchedStable
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Prop :=
  ∀ (v : Fin δ.diagram.presentation.graph.vertexCount),
    v ≠ δ.diagram.presentation.graph.source e₀ →
    v ≠ δ.diagram.presentation.graph.target e₀ →
    δ.substitutedOccurrenceRawStar v θ = δ.occurrenceRawStar v

/-- On the *canonical old-template label policy*, full literal
source-star agreement is equivalent to pointwise stability of all
untouched diagram occurrences. The fused star at label zero already
agrees by construction.

This equivalence is about specified indexed RAW STARS, not about all
possible (potentially different) graph labellings or α-quotients. -/
theorem DiagramOver.paper2022_rawStarAgreement_iff
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (∀ w : δ.diagram.presentation.graph.ContractedVertices e₀,
      δ.paper2022FusionRaw (δ.canonicalResidualRawStar e₀ θ)
        (δ.shiftedContractionVertexLabel e₀ w) =
      δ.canonicalResidualConstellation e₀ θ
        (δ.occurrenceContractedVertexLabel e₀ w)) ↔
      δ.Paper2022UntouchedStable e₀ θ := by
  constructor
  · intro hagree v hs ht
    have h := hagree (Sum.inl ⟨v, hs, ht⟩)
    have hL :
        δ.raw (δ.diagram.presentation.map.vertex v) =
        some (δ.substitutedOccurrenceRawStar v θ) := by
      simpa [DiagramOver.paper2022FusionRaw,
        DiagramOver.canonicalResidualConstellation,
        DiagramOver.shiftedContractionVertexLabel,
        DiagramOver.occurrenceContractedVertexLabel,
        sourceIndicesWithFusedStar,
        δ.occurrenceExpanded_oldVertex θ
          (δ.canonicalResidualRawStar e₀ θ) v] using h
    rw [δ.occurrenceRawStar_found v] at hL
    exact (Option.some.inj hL).symm
  · intro hstable w
    cases w with
    | inr u =>
        cases u
        rfl
    | inl old =>
        change δ.raw (δ.diagram.presentation.map.vertex old.val) =
          δ.occurrenceExpandedConstellation θ
            (δ.canonicalResidualRawStar e₀ θ) (old.val.val + 1)
        rw [δ.occurrenceExpanded_oldVertex θ
          (δ.canonicalResidualRawStar e₀ θ) old.val]
        rw [hstable old.val old.property.1 old.property.2]
        exact δ.occurrenceRawStar_found old.val

/-- A correctly reindexed residual diagram, whose untouched original
source stars are literally stable under the selected substitution,
DESCENDS to a genuine 2022-style Φ+φ diagram. Its finite graph,
linked ray *positions*, Dual witnesses, and connectedness are
unchanged; only source labels switch to the old preserved template
indices. This is a conditional theorem for a strong explicit source
agreement class, not full published Theorem 2.25. -/
noncomputable def DiagramOver.objectivePaper2022ResidualPresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hstable : δ.Paper2022UntouchedStable e₀ u.substitution) :
    PresentedDiagram
      (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution)) A := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let label : Fin indices.vertexCount → Nat :=
    fun v => δ.shiftedContractionVertexLabel e₀
      (indices.vertex.forward v)
  have hdlabel :
      ∀ v : Fin indices.vertexCount,
        d.presentation.map.vertex v =
        δ.occurrenceContractedVertexLabel e₀ (indices.vertex.forward v) := by
    intro v
    rfl
  have hstar : ∀ v : Fin indices.vertexCount,
      (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution)) (label v) =
      (δ.canonicalResidualConstellation e₀ u.substitution)
        (d.presentation.map.vertex v) := by
    intro v
    rw [hdlabel v]
    exact (δ.paper2022_rawStarAgreement_iff e₀ u.substitution).2
      hstable (indices.vertex.forward v)
  exact d.relabelByRawStars label hstar

/-- Quotient-level diagram constructed over the 2022 paper-style
NONDELETING source inventory, conditional on literal stability of
every untouched original raw star. -/
noncomputable def DiagramOver.objectivePaper2022ResidualDiagramOver
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hstable : δ.Paper2022UntouchedStable e₀ u.substitution) :
    DiagramOver
      (quotientOfRaw (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution))) A :=
  presentedDiagramOver
    (δ.objectivePaper2022ResidualPresentedDiagram hi ho hc e₀ u hstable)

end TranscendentalSyntax.SourceStellar
