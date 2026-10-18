import TranscendentalSyntax.RayInjectivity

/-!
# Endpoint-incidence identity for stellar diagrams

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
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) : RayPort δ.diagram.presentation.graph :=
  if side then δ.diagram.presentation.rightPort e
    else δ.diagram.presentation.leftPort e

theorem DiagramOver.portAtEdgeSide_usedBy
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    PortUsedBy δ (δ.portAtEdgeSide e side) e := by
  cases side <;> simp [DiagramOver.portAtEdgeSide, PortUsedBy]

/-- The actual finite family of endpoint incidences is indexed by
(edge, side), not by edge alone. Equality here means the *same ray
occurrence* at the same graph vertex, not equality of ray terms. -/
def DiagramOver.IncidencePortInjective (δ : DiagramOver Ψ A) : Prop :=
  Function.Injective
    (fun es : Fin δ.diagram.presentation.graph.edgeCount × Bool =>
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
  have findSide (g : Fin δ.diagram.presentation.graph.edgeCount)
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
This gives a usable non-loop/loop-aware interface for future
contraction without claiming to have resolved the thesis wording. -/
theorem DiagramOver.rayInjective_iff_incidencePortInjective
    (δ : DiagramOver Ψ A) :
    DiagramRayInjective δ ↔ δ.IncidencePortInjective := by
  constructor
  · exact δ.incidencePortInjective_of_rayInjective
  · exact δ.rayInjective_of_incidencePortInjective

end TranscendentalSyntax.SourceStellar
