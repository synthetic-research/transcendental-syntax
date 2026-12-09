import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.DiagramExtension

/-!
# Diagram admissibility

The readings of which ray links a diagram may have (ownership blueprint §3):
occurrence-simple links (`SimpleRayLinks`, the library's own reading, which no
source defines), template-simple links (the multigraph reading of ES2022
Def 2.16), and ray-injectivity (ES2020 Def 18; thesis §49.16) with its
per-incidence form.

This module merges `RayLinkInterpretations`, `RayInjectivity`, `DiagramIncidence` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged. An isomorphism carries the use of a port by an
edge (`DiagramOverIsomorphism.portUsedBy_forward`, moved here from `WireFusion`
by #58 record 7552934197); the private `portUsedBy_iso_forward` repeats it.
-/

/-!
## Two precise readings of 2022's ray-link graph

Eng–Seiller 2022 Definition 2.16 writes
  IdRays(δ) = {(δ(x), j) | x ∈ V(Gδ), j ∈ I(δ(x))}
while its surrounding examples allow multiple occurrences of a star.
Here δ(x) is a *source-constellation star index* as a graph
homomorphism value, whereas a diagram vertex x is an occurrence.

Consequently the printed ports identify (x, j) and (y, j) whenever
δ(x) = δ(y), whereas `SimpleRayLinks` in `Diagrams` distinguishes the two
occurrences; that occurrence-simple condition is the library's own reading,
which no source defines. ES2022's Figure 11(c) (Example 2.17), which repeats one
star with links reusing a port pair of the star, admits only links between
occurrences, so neither reading transcribes all of the paper.

Def 2.16 then takes the ray linking graph's edges as a set, (j, j′) ∈ E
when some edge of Gδ has label (j, j′), and asks that this graph be simple.
Read fully literally, that condition constrains nothing: a set has no
repeated pairs, and a loop would link a ray to itself, which no duality
allows (`not_dual_self`). `TemplateSimpleRayLinks` is the multigraph
reading, with one link per edge of Gδ.

This module states the two different constraints explicitly.
It does not declare either to be the author's final intention,
nor assume the 2022 and 2020 diagram domains coincide.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A port indexed by the **source star template** rather than by
its occurrence in the diagram graph. -/
structure TemplateRayPort where
  starIndex : Nat
  position : Nat
  deriving DecidableEq

def DiagramPresentation.mapTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (p : RayPort δ.graph) : TemplateRayPort :=
  ⟨δ.map.vertex p.vertex, p.position⟩

def DiagramPresentation.leftTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : TemplateRayPort :=
  δ.mapTemplatePort (δ.leftPort e)

def DiagramPresentation.rightTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : TemplateRayPort :=
  δ.mapTemplatePort (δ.rightPort e)

/-- **Template-simple ray links**: no loop and no repeated unordered pair
of (source star, ray) ports. This is the multigraph reading of ES2022
Def 2.16, with ray ports indexed by star template and one link per edge of
the diagram's graph; read fully literally, Def 2.16's E is a set, so its
simplicity condition constrains nothing. Template-simplicity implies the
occurrence-indexed `SimpleRayLinks` (`templateSimple_implies_occurrenceSimple`)
and can be strictly stronger
(`SaturationExamples.extended_not_template_simple`, in `Calibration`). -/
def TemplateSimpleRayLinks
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A) : Prop :=
  (∀ e, δ.leftTemplatePort e ≠ δ.rightTemplatePort e) ∧
    ∀ e f, e ≠ f →
      ¬ ((δ.leftTemplatePort e = δ.leftTemplatePort f ∧
           δ.rightTemplatePort e = δ.rightTemplatePort f) ∨
         (δ.leftTemplatePort e = δ.rightTemplatePort f ∧
           δ.rightTemplatePort e = δ.leftTemplatePort f))

/-- The literal template-level graph condition implies
occurrence-level simplicity, since port equality at occurrences
always induces port equality after forgetting the occurrence. -/
theorem templateSimple_implies_occurrenceSimple
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (h : TemplateSimpleRayLinks δ) :
    SimpleRayLinks δ := by
  rcases h with ⟨hloop, hparallel⟩
  constructor
  · intro e he
    exact hloop e (congrArg δ.mapTemplatePort he)
  · intro e f hne hsame
    apply hparallel e f hne
    rcases hsame with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨congrArg δ.mapTemplatePort hl,
        congrArg δ.mapTemplatePort hr⟩
    · exact Or.inr ⟨congrArg δ.mapTemplatePort hl,
        congrArg δ.mapTemplatePort hr⟩

end TranscendentalSyntax.SourceStellar


/-!
## Ray-injective subtheory of source diagrams

Eng–Seiller, *Stellar Resolution: Multiplicatives* (2020),
Definition 18, explicitly requires injectivity of the assignment from
edges incident at a star occurrence to the ray used by that edge.

`PresentedDiagram` has the permissive occurrence-simple condition
(`SimpleRayLinks`), the library's own reading of Eng–Seiller (2022),
Definition 2.16. We do NOT silently replace it.  We define a restricted
subtheory on the existing canonical quotient and prove its independence
from graph enumerations, edge orientation, and bijective alpha
presentations.

Thesis §49.16 asks for the same injectivity at each vertex of the
diagram, that is at each occurrence. Read literally, its distinctness
condition is contradictory for a self-loop; the last section counts the two
ends of an edge separately
(`DiagramOver.rayInjective_iff_incidencePortInjective`). Its colour
condition (§49.10) differs from `Dual` on rays with internal colours (see
`Dual`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- An indexed edge uses a ray port if that port is one of its endpoints.
    Unlike `PortIncident`, we retain the particular edge identity. -/
def PortUsedBy (δ : DiagramOver Ψ A)
    (p : RayPort δ.graph)
    (e : Fin δ.graph.edgeCount) : Prop :=
  δ.diagram.presentation.leftPort e = p ∨
  δ.diagram.presentation.rightPort e = p

/-- The occurrence-wise injectivity condition of the 2020 diagram
    definition. At any one diagram *vertex* and ray *position*, at most
    one edge uses that ray. Parallel edges with distinct positions are
    not disallowed by this predicate. -/
def DiagramRayInjective (δ : DiagramOver Ψ A) : Prop :=
  ∀ (p : RayPort δ.graph)
    (e f : Fin δ.graph.edgeCount),
    PortUsedBy δ p e → PortUsedBy δ p f → e = f

/-- **An isomorphism carries the use of a port by an edge.** -/
theorem DiagramOverIsomorphism.portUsedBy_forward {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A} (f : DiagramOverIsomorphism δ ε) {p : RayPort δ.graph}
    {e : Fin δ.graph.edgeCount} (hp : PortUsedBy δ p e) :
    PortUsedBy ε (mapRayPort f.vertex p) (f.edge.forward e) := by
  obtain ⟨hl, hr⟩ | ⟨hl, hr⟩ := f.rayLink e
  · rcases hp with hp | hp
    · exact Or.inl (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inr (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))
  · rcases hp with hp | hp
    · exact Or.inr (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inl (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))

/-- Transport usage of a specific edge along a labelled, undirected
    graph isomorphism, including possible reversal of that edge. -/
private theorem portUsedBy_iso_forward
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (p : RayPort δ.graph)
    (e : Fin δ.graph.edgeCount)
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
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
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
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) :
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

/-- An isomorphism keeps each vertex's template and each ray's position, so it
carries each link to a link with the same pair of template ports. -/
private theorem templatePorts_iso {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (e : Fin δ.graph.edgeCount) :
    SameUndirectedLink (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e)
      (ε.diagram.presentation.leftTemplatePort (h.edge.forward e))
      (ε.diagram.presentation.rightTemplatePort (h.edge.forward e)) := by
  have hport : ∀ p : RayPort δ.graph,
      ε.diagram.presentation.mapTemplatePort (mapRayPort h.vertex p) =
        δ.diagram.presentation.mapTemplatePort p := by
    intro p
    change (⟨ε.diagram.presentation.map.vertex (h.vertex.forward p.vertex), p.position⟩ :
        TemplateRayPort) = ⟨δ.diagram.presentation.map.vertex p.vertex, p.position⟩
    rw [h.starLabel]
  rcases h.rayLink e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine Or.inl ⟨?_, ?_⟩
    · change δ.diagram.presentation.mapTemplatePort _ =
        ε.diagram.presentation.mapTemplatePort _
      rw [← hl, hport]
    · change δ.diagram.presentation.mapTemplatePort _ =
        ε.diagram.presentation.mapTemplatePort _
      rw [← hr, hport]
  · refine Or.inr ⟨?_, ?_⟩
    · change δ.diagram.presentation.mapTemplatePort _ =
        ε.diagram.presentation.mapTemplatePort _
      rw [← hl, hport]
    · change δ.diagram.presentation.mapTemplatePort _ =
        ε.diagram.presentation.mapTemplatePort _
      rw [← hr, hport]

private theorem templateSimple_iso_forward {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) (hδ : TemplateSimpleRayLinks δ.diagram.presentation) :
    TemplateSimpleRayLinks ε.diagram.presentation := by
  have hpair : ∀ e', SameUndirectedLink
      (δ.diagram.presentation.leftTemplatePort (h.edge.backward e'))
      (δ.diagram.presentation.rightTemplatePort (h.edge.backward e'))
      (ε.diagram.presentation.leftTemplatePort e')
      (ε.diagram.presentation.rightTemplatePort e') := by
    intro e'
    have k := templatePorts_iso h (h.edge.backward e')
    rwa [h.edge.rightInv] at k
  refine ⟨fun e' heq => ?_, fun e' f' hne hsame => ?_⟩
  · rcases hpair e' with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact hδ.1 _ (hl.trans (heq.trans hr.symm))
    · exact hδ.1 _ (hl.trans (heq.symm.trans hr.symm))
  · have hne' : h.edge.backward e' ≠ h.edge.backward f' := fun k => hne (by
      rw [← h.edge.rightInv e', ← h.edge.rightInv f', k])
    exact hδ.2 _ _ hne' (((hpair e').trans hsame).trans (hpair f').symm)

/-- **Template-simplicity is invariant under diagram isomorphism.** -/
theorem templateSimple_iso_iff {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) :
    TemplateSimpleRayLinks δ.diagram.presentation ↔
      TemplateSimpleRayLinks ε.diagram.presentation :=
  ⟨templateSimple_iso_forward h, templateSimple_iso_forward h.symm⟩

/-- ES2022 Def 2.16 read with ray ports per template, on diagram classes. It is
a calibration domain (`Calibration.TemplateSimpleCensus`), not the execution's,
which is ray-injective. -/
def SourceDiagram.templateSimple (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d (fun δ => TemplateSimpleRayLinks δ.diagram.presentation)
    (by
      intro δ ε h
      obtain ⟨i⟩ := h
      exact propext (templateSimple_iso_iff i))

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


/-!
## Endpoint-incidence identity for stellar diagrams

The 2026 HAL thesis, §49.16 (PDF pp. 236–237), writes a per-vertex
injection from incident *edges* to ray indices. Its §49.33 (p. 242)
also permits contraction of an edge whose two ends meet one vertex.
A single incident-edge label does not by itself distinguish the two
ends of such a graph self-loop; the literal displayed distinctness
condition of §49.16, if instantiated at v = v', is contradictory.

The definitions here use the two ends of every indexed edge as
*separate incidences* (edge identity × Boolean side). This is an
explicit candidate for a well-typed incidence model, NOT a proof that
the printed thesis definition already specifies this interpretation.
The equivalence below uses the existing source-diagram simple-link
condition and the additional 2020/thesis-style ray-injectivity rule.

This file does not define graph contraction or actualisation.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The original indexed ray port at either end of a graph edge.
False selects the left/source end and true the right/target end.
The two ends have distinct identities even for a vertex self-loop. -/
def DiagramOver.portAtEdgeSide (δ : DiagramOver Ψ A)
    (e : Fin δ.graph.edgeCount)
    (side : Bool) : RayPort δ.graph :=
  if side then δ.diagram.presentation.rightPort e
    else δ.diagram.presentation.leftPort e

theorem DiagramOver.portAtEdgeSide_usedBy
    (δ : DiagramOver Ψ A)
    (e : Fin δ.graph.edgeCount)
    (side : Bool) :
    PortUsedBy δ (δ.portAtEdgeSide e side) e := by
  cases side <;> simp [DiagramOver.portAtEdgeSide, PortUsedBy]

/-- The actual finite family of endpoint incidences is indexed by
(edge, side), not by edge alone. Equality here means the *same ray
occurrence* at the same graph vertex, not equality of ray terms. -/
def DiagramOver.IncidencePortInjective (δ : DiagramOver Ψ A) : Prop :=
  Function.Injective
    (fun es : Fin δ.graph.edgeCount × Bool =>
      δ.portAtEdgeSide es.1 es.2)

/-- Under the simple-ray-link condition already included in every
PresentedDiagram, per-ray uniqueness across edges also gives
uniqueness across both *ends* of every edge. The latter includes
self-loops with two distinct ray positions. -/
theorem DiagramOver.incidencePortInjective_of_rayInjective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) :
    δ.IncidencePortInjective := by
  intro x y hxy
  rcases x with ⟨e, s⟩
  rcases y with ⟨f, t⟩
  change δ.portAtEdgeSide e s = δ.portAtEdgeSide f t at hxy
  have hf : PortUsedBy δ (δ.portAtEdgeSide e s) f := by
    rw [hxy]
    exact δ.portAtEdgeSide_usedBy f t
  have he : e = f :=
    hi (δ.portAtEdgeSide e s) e f
      (δ.portAtEdgeSide_usedBy e s) hf
  subst f
  have hs : s = t := by
    cases s <;> cases t
    · rfl
    · have hports : δ.diagram.presentation.leftPort e =
          δ.diagram.presentation.rightPort e := by
        simpa [DiagramOver.portAtEdgeSide] using hxy
      exact False.elim (δ.diagram.rayLinksSimple.1 e hports)
    · have hports : δ.diagram.presentation.rightPort e =
          δ.diagram.presentation.leftPort e := by
        simpa [DiagramOver.portAtEdgeSide] using hxy
      exact False.elim (δ.diagram.rayLinksSimple.1 e hports.symm)
    · rfl
  cases hs
  rfl

/-- Conversely, an injective map on indexed edge ends forbids
distinct edges from claiming a single original port. -/
theorem DiagramOver.rayInjective_of_incidencePortInjective
    (δ : DiagramOver Ψ A)
    (hi : δ.IncidencePortInjective) :
    DiagramRayInjective δ := by
  intro p e f he hf
  have findSide (g : Fin δ.graph.edgeCount)
      (hg : PortUsedBy δ p g) :
      ∃ side : Bool, δ.portAtEdgeSide g side = p := by
    rcases hg with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  obtain ⟨s, hs⟩ := findSide e he
  obtain ⟨t, ht⟩ := findSide f hf
  have hpair : (e, s) = (f, t) :=
    hi (hs.trans ht.symm)
  exact congrArg Prod.fst hpair

/-- The two existing conditions on PresentedDiagram amount exactly
to an injective *endpoint-incidence* map on the ray-port occurrences.
This is the loop-aware interface the contraction step uses
(`ContractionResidualEdges`, `ContractionRayInjectivity`), without claiming
to have resolved the thesis wording. -/
theorem DiagramOver.rayInjective_iff_incidencePortInjective
    (δ : DiagramOver Ψ A) :
    DiagramRayInjective δ ↔ δ.IncidencePortInjective := by
  constructor
  · exact δ.incidencePortInjective_of_rayInjective
  · exact δ.rayInjective_of_incidencePortInjective

end TranscendentalSyntax.SourceStellar
