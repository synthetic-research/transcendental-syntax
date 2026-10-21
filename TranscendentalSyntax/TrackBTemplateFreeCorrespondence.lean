import TranscendentalSyntax.TrackBTemplateExactCensus
import TranscendentalSyntax.TrackBTemplateFanIso
import TranscendentalSyntax.FreeRays
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Track B — literal ES2022 template-indexed free-ray correspondence

ES2022 Definition 2.16 uses source-template ray identifiers (δ(x),j)
in its ray-link graph. Notation 2.18 defines free rays as isolated
vertices of that graph. The existing FreePort predicate instead
uses occurrence-indexed ray ports (x,j). These differ when the
source-template projection is not injective.

Here we prove their correspondence for every representative of the
fixed ground template-simple saturated fan class whose displayed
diagram obeys the template-simple predicate. Injectivity of source
vertex labels is *derived* from its exact fan isomorphism.

This does not establish equality with published Ex, witness histories,
or the global output-occurrence quotient.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A template-indexed ray-graph vertex is incident when it is selected
by at least one source-labelled edge. Definition 2.16/Notation 2.18
count the pair (source template, ray index), not the diagram occurrence. -/
def LiteralTemplateIncident {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (t : TemplateRayPort) : Prop :=
  ∃ e : Fin δ.diagram.presentation.graph.edgeCount,
    δ.diagram.presentation.leftTemplatePort e = t ∨
    δ.diagram.presentation.rightTemplatePort e = t

/-- A literal template ray is an available indexed ray from some
diagram vertex and is isolated in the source-template ray-link graph. -/
def LiteralTemplateFree {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (t : TemplateRayPort) : Prop :=
  (∃ p : RayPort δ.diagram.presentation.graph,
    PortAvailable δ p ∧
      δ.diagram.presentation.mapTemplatePort p = t) ∧
  ¬ LiteralTemplateIncident δ t

/-- The source-template ray projection is injective if source-star
labels are injective on the diagram's occurrence vertices. -/
theorem templatePortProjection_injective
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hl : Function.Injective δ.diagram.presentation.map.vertex) :
    Function.Injective δ.diagram.presentation.mapTemplatePort := by
  intro p q heq
  rcases p with ⟨vp, kp⟩
  rcases q with ⟨vq, kq⟩
  have hv : δ.diagram.presentation.map.vertex vp =
      δ.diagram.presentation.map.vertex vq :=
    congrArg TemplateRayPort.starIndex heq
  have hk : kp = kq :=
    congrArg TemplateRayPort.position heq
  have hvertex := hl hv
  cases hvertex
  cases hk
  rfl

/-- Literal incidence coincides exactly with occurrence incidence
whenever the template-port projection is injective. -/
theorem literalTemplateIncident_iff_occurrence
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hl : Function.Injective δ.diagram.presentation.map.vertex)
    (p : RayPort δ.diagram.presentation.graph) :
    LiteralTemplateIncident δ
      (δ.diagram.presentation.mapTemplatePort p) ↔
      PortIncident δ p := by
  have hi := templatePortProjection_injective δ hl
  constructor
  · rintro ⟨e, h⟩
    rcases h with h | h
    · exact ⟨e, Or.inl
        (hi (show δ.diagram.presentation.mapTemplatePort
          (δ.diagram.presentation.leftPort e) =
          δ.diagram.presentation.mapTemplatePort p from h))⟩
    · exact ⟨e, Or.inr
        (hi (show δ.diagram.presentation.mapTemplatePort
          (δ.diagram.presentation.rightPort e) =
          δ.diagram.presentation.mapTemplatePort p from h))⟩
  · rintro ⟨e, h⟩
    rcases h with h | h
    · exact ⟨e, Or.inl (congrArg
        δ.diagram.presentation.mapTemplatePort h)⟩
    · exact ⟨e, Or.inr (congrArg
        δ.diagram.presentation.mapTemplatePort h)⟩

/-- Without any fixed diagram, this is the exact boundary needed to
identify the two free-ray index types. It fails to follow simply from
the source's use of indexed families when template labels repeat. -/
theorem freePort_iff_literalTemplateFree
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hl : Function.Injective δ.diagram.presentation.map.vertex)
    (p : RayPort δ.diagram.presentation.graph) :
    FreePort δ p ↔
      LiteralTemplateFree δ
        (δ.diagram.presentation.mapTemplatePort p) := by
  have hinc := literalTemplateIncident_iff_occurrence δ hl p
  constructor
  · intro hf
    refine ⟨⟨p, hf.1, rfl⟩, ?_⟩
    intro h
    exact hf.2 (hinc.mp h)
  · intro hf
    obtain ⟨⟨p', hp', heq⟩, hnot⟩ := hf
    have hsame : p' = p :=
      templatePortProjection_injective δ hl heq
    have havail : PortAvailable δ p := by
      rw [← hsame]
      exact hp'
    exact ⟨havail, fun h => hnot (hinc.mpr h)⟩

/-- An isomorphism transfers source-label injectivity to any
isomorphic diagram by conjugating with the inverse vertex bijection. -/
theorem vertexLabels_injective_of_iso
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (iso : DiagramOverIsomorphism δ ε)
    (hδ : Function.Injective δ.diagram.presentation.map.vertex) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  intro u v h
  have hu : δ.diagram.presentation.map.vertex (iso.vertex.backward u) =
      ε.diagram.presentation.map.vertex u := by
    have h' := iso.starLabel (iso.vertex.backward u)
    rw [iso.vertex.rightInv] at h'
    exact h'
  have hv : δ.diagram.presentation.map.vertex (iso.vertex.backward v) =
      ε.diagram.presentation.map.vertex v := by
    have h' := iso.starLabel (iso.vertex.backward v)
    rw [iso.vertex.rightInv] at h'
    exact h'
  have hb : iso.vertex.backward u = iso.vertex.backward v :=
    hδ (hu.trans (h.trans hv.symm))
  have hf := congrArg iso.vertex.forward hb
  simpa only [iso.vertex.rightInv] using hf

/-- Any template-simple representative of the saturated ground class
has distinct source-template labels on all its graph vertices. This
is *proved*, not imposed as an extra assumption on the fixture. -/
theorem saturatedGround_vertexLabels_injective
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (ht : TemplateSimpleRayLinks δ.diagram.presentation)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    Function.Injective δ.diagram.presentation.map.vertex := by
  have hn := ground_templateSimple_saturated_edgeCount_two δ ht hs
  obtain ⟨pos, neg1, neg2, edge1, edge2, hpos, hneg1, hneg2,
      hne, hp1, hp2⟩ := ground_two_edge_fan_certificate δ ht hn
  obtain ⟨iso⟩ := templateFan_iso_of_ports δ ht pos neg1 neg2
    edge1 edge2 hpos hneg1 hneg2 hne hp1 hp2
  have hf : Function.Injective templateFan.diagram.presentation.map.vertex := by
    intro u v h
    change u.val = v.val at h
    exact Fin.ext h
  exact vertexLabels_injective_of_iso iso hf

/-- The literal template-indexed free ray agrees with the existing
occurrence free ray for *every* template-simple representative of a
saturated class in this fixed ground source. -/
theorem saturatedGround_freePort_iff_literal
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (ht : TemplateSimpleRayLinks δ.diagram.presentation)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ))
    (p : RayPort δ.diagram.presentation.graph) :
    FreePort δ p ↔
      LiteralTemplateFree δ
        (δ.diagram.presentation.mapTemplatePort p) :=
  freePort_iff_literalTemplateFree δ
    (saturatedGround_vertexLabels_injective δ ht hs) p

/-- Both free-ray indexing systems are actual subtypes of indexed
port identifiers, rather than their extensional ray values. -/
abbrev OccurrenceFreeIndex {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) :=
  {p : RayPort δ.diagram.presentation.graph // FreePort δ p}

abbrev TemplateFreeIndex {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) :=
  {t : TemplateRayPort // LiteralTemplateFree δ t}

/-- Under the explicitly proved injectivity condition, projection
is a bijection of actual free-ray occurrence indices. -/
theorem freeIndexProjection_bijective
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hl : Function.Injective δ.diagram.presentation.map.vertex) :
    ∃ f : OccurrenceFreeIndex δ → TemplateFreeIndex δ,
      Function.Injective f ∧ Function.Surjective f := by
  have hport := templatePortProjection_injective δ hl
  let f : OccurrenceFreeIndex δ → TemplateFreeIndex δ :=
    fun p => ⟨δ.diagram.presentation.mapTemplatePort p.val,
      (freePort_iff_literalTemplateFree δ hl p.val).mp p.property⟩
  refine ⟨f, ?_, ?_⟩
  · intro p q hp
    apply Subtype.ext
    apply hport
    exact congrArg Subtype.val hp
  · intro t
    obtain ⟨⟨p, hp, heq⟩, hfree⟩ := t.property
    have hf : FreePort δ p :=
      (freePort_iff_literalTemplateFree δ hl p).mpr
        ⟨⟨p, hp, rfl⟩, by
          intro hi
          exact hfree (by simpa only [heq] using hi)⟩
    refine ⟨⟨p, hf⟩, ?_⟩
    apply Subtype.ext
    exact heq

/-- A genuine family equivalence for the source-calibrated ground
fixture, not a claim that abstract Ex equals a sequential reduction. -/
theorem saturatedGround_freeIndex_bijective
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (ht : TemplateSimpleRayLinks δ.diagram.presentation)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    ∃ f : OccurrenceFreeIndex δ → TemplateFreeIndex δ,
      Function.Injective f ∧ Function.Surjective f :=
  freeIndexProjection_bijective δ
    (saturatedGround_vertexLabels_injective δ ht hs)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
