import TranscendentalSyntax.TrackBGroundObservation

/-!
# Track B1.0 — a finite-graph rigidity lemma for witness census

A nonempty connected multigraph in which every vertex is incident to
at most one edge cannot contain a second edge if it has any edge at
all. This is independent of stellar semantics and does not assume
a bounded vertex or edge enumeration.

The source-specific next step is to derive the incidence condition
from one selected ray position per indexed star and the existing
ray-injectivity predicate, rather than asserting it for all diagrams.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A genuine *graph* degree bound; loops and parallel edges are not
    suppressed by definition. -/
def UniqueIncidentEdge (g : FiniteMultigraph) : Prop :=
  ∀ (v : Fin g.vertexCount) (e f : Fin g.edgeCount),
    (g.source e = v ∨ g.target e = v) →
    (g.source f = v ∨ g.target f = v) →
    e = f

/-- Every step in a degree-one graph starting at a chosen edge stays
    at one of its two endpoints. This works for arbitrary finite walks. -/
private theorem walk_stays_at_edge
    (g : FiniteMultigraph) (hu : UniqueIncidentEdge g)
    (e₀ : Fin g.edgeCount)
    {u v : Fin g.vertexCount}
    (w : g.Walk u v)
    (hmem : u = g.source e₀ ∨ u = g.target e₀) :
    v = g.source e₀ ∨ v = g.target e₀ := by
  induction w with
  | refl _ => exact hmem
  | step e adjacent tail ih =>
    have he : e = e₀ := by
      apply hu _ e e₀
      · rcases adjacent with ⟨hs, _⟩ | ⟨ht, _⟩
        · exact Or.inl hs.symm
        · exact Or.inr ht.symm
      · rcases hmem with hs | ht
        · exact Or.inl hs.symm
        · exact Or.inr ht.symm
    subst e
    apply ih
    rcases adjacent with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact Or.inr hd.symm
    · exact Or.inl hd.symm

/-- A connected degree-one multigraph with a chosen edge has no
    further edges. This does not presuppose graph finiteness beyond
    its already indexed presentation. -/
theorem connected_unique_incident_edge
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hu : UniqueIncidentEdge g)
    (e₀ : Fin g.edgeCount) :
    ∀ e : Fin g.edgeCount, e = e₀ := by
  intro e
  have hmem :
      g.source e = g.source e₀ ∨ g.source e = g.target e₀ :=
    walk_stays_at_edge g hu e₀
      (hc.2 (g.source e₀) (g.source e)) (Or.inl rfl)
  apply hu (g.source e) e e₀
  · exact Or.inl rfl
  · rcases hmem with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Connectedness rules out any isolated third vertex. -/
theorem connected_unique_incident_vertices
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hu : UniqueIncidentEdge g)
    (e₀ : Fin g.edgeCount) :
    ∀ v : Fin g.vertexCount,
      v = g.source e₀ ∨ v = g.target e₀ := by
  intro v
  exact walk_stays_at_edge g hu e₀
    (hc.2 (g.source e₀) v) (Or.inl rfl)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
