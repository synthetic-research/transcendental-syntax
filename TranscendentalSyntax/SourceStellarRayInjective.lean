import TranscendentalSyntax.SourceStellarExtension

/-!
# Ray-injective subtheory of source diagrams

Eng–Seiller, *Stellar Resolution: Multiplicatives* (2020),
Definition 18, explicitly requires injectivity of the assignment from
edges incident at a star occurrence to the ray used by that edge.

The permissive simple-ray-link condition of Eng–Seiller (2022),
Definition 2.16, is already represented by \`PresentedDiagram\`.
We do NOT silently replace it.  We define a restricted subtheory
on the existing canonical quotient and prove its independence from
graph enumerations, edge orientation, and bijective alpha presentations.

Comparison with the thesis's exact later convention (including loops,
repeated occurrences, and choice of colours) remains a source-audit
obligation, rather than being smuggled in as a definition.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- An indexed edge uses a ray port if that port is one of its endpoints.
    Unlike \`PortIncident\`, we retain the particular edge identity. -/
def PortUsedBy (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (e : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  δ.diagram.presentation.leftPort e = p ∨
  δ.diagram.presentation.rightPort e = p

/-- The occurrence-wise injectivity condition of the 2020 diagram
    definition. At any one diagram *vertex* and ray *position*, at most
    one edge uses that ray. Parallel edges with distinct positions are
    not disallowed by this predicate. -/
def DiagramRayInjective (δ : DiagramOver Ψ A) : Prop :=
  ∀ (p : RayPort δ.diagram.presentation.graph)
    (e f : Fin δ.diagram.presentation.graph.edgeCount),
    PortUsedBy δ p e → PortUsedBy δ p f → e = f

/-- Transport usage of a specific edge along a labelled, undirected
    graph isomorphism, including possible reversal of that edge. -/
private theorem portUsedBy_iso_forward
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIso δ ε)
    (p : RayPort δ.diagram.presentation.graph)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hp : PortUsedBy δ p e) :
    PortUsedBy ε (mapRayPort h.vertex p) (h.edge.forward e) := by
  obtain ⟨hl, hr⟩ | ⟨hl, hr⟩ := h.rayLink e
  · rcases hp with hp | hp
    · exact Or.inl (hl.symm.trans (congrArg (mapRayPort h.vertex) hp))
    · exact Or.inr (hr.symm.trans (congrArg (mapRayPort h.vertex) hp))
  · rcases hp with hp | hp
    · exact Or.inr (hl.symm.trans (congrArg (mapRayPort h.vertex) hp))
    · exact Or.inl (hr.symm.trans (congrArg (mapRayPort h.vertex) hp))

/-- Injectivity depends on ray-occurrence incidence, not on graph
    presentation or edge orientation. -/
private theorem rayInjective_iso_forward
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIso δ ε)
    (hi : DiagramRayInjective δ) :
    DiagramRayInjective ε := by
  intro p e f he hf
  have he' := portUsedBy_iso_forward h.symm p e he
  have hf' := portUsedBy_iso_forward h.symm p f hf
  have hsame := hi (mapRayPort h.vertex.symm p)
    (h.edge.backward e) (h.edge.backward f) he' hf'
  have hforward := congrArg h.edge.forward hsame
  simpa only [h.edge.rightInv] using hforward

theorem rayInjective_iso_iff
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIso δ ε) :
    DiagramRayInjective δ ↔ DiagramRayInjective ε := by
  constructor
  · exact rayInjective_iso_forward h
  · exact rayInjective_iso_forward h.symm

/-- The 2020 ray-injectivity restriction, *on the combined 2022
    source-diagram identity quotient*. No selected raw representative
    or accidental edge orientation is part of the proposition. -/
def SourceDiagram.rayInjective (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramRayInjective
    (by
      intro δ ε h
      obtain ⟨i⟩ := h
      exact propext (rayInjective_iso_iff i))

theorem sourceDiagram_rayInjective_of (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).rayInjective = DiagramRayInjective δ := rfl

/-- A separately named ray-injective subtheory. This is a *restriction*
    of the existing source-diagram classes, not a claim that the two
    published definitions agree. -/
abbrev RayInjectiveDiagram (Ψ : Constellation σ)
    (A : Bool → Nat → Prop) :=
  { d : SourceDiagram Ψ A // d.rayInjective }

/-- Ray-injective extension means ordinary labelled source extension
    **between members of the restricted diagram domain**. -/
def RayInjectiveExtension (d e : RayInjectiveDiagram Ψ A) : Prop :=
  SourceExtension d.val e.val

theorem rayInjectiveExtension_refl (d : RayInjectiveDiagram Ψ A) :
    RayInjectiveExtension d d :=
  sourceExtension_refl d.val

theorem rayInjectiveExtension_trans
    {d e f : RayInjectiveDiagram Ψ A}
    (hde : RayInjectiveExtension d e)
    (hef : RayInjectiveExtension e f) :
    RayInjectiveExtension d f :=
  sourceExtension_trans hde hef

/-- Saturation is relative to the domain of *admissible* diagrams.
    It must not be defined by maximizing in the permissive 2022
    superclass, which would silently change the restricted theory. -/
def RayInjectiveSaturated (d : RayInjectiveDiagram Ψ A) : Prop :=
  ∀ e : RayInjectiveDiagram Ψ A,
    RayInjectiveExtension d e → RayInjectiveExtension e d

end TranscendentalSyntax.SourceStellar
