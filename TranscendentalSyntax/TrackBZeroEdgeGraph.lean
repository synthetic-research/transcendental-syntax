import TranscendentalSyntax.TrackBGraphRigidity

/-!
# Track B1.0 — connected edge-free diagrams are singletons

General graph theorem, independent of source ray duality or the
counting carrier: a nonempty connected finite multigraph with zero
edges has exactly one vertex. This is the graph-level zero-edge
case needed for the *complete* source-witness census.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

theorem connected_zero_edge_vertices_equal
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hz : g.edgeCount = 0) :
    ∀ u v : Fin g.vertexCount, u = v := by
  intro u v
  have walk := hc.2 u v
  induction walk with
  | refl _ => rfl
  | step e _ _ _ =>
      exact Fin.elim0 (hz ▸ e)

theorem connected_zero_edge_vertexCount_one
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hz : g.edgeCount = 0) :
    g.vertexCount = 1 := by
  have hn : 0 < g.vertexCount := hc.1
  by_cases h : g.vertexCount ≤ 1
  · omega
  · have htwo : 1 < g.vertexCount := by omega
    let vZero : Fin g.vertexCount := ⟨0, hn⟩
    let vOne : Fin g.vertexCount := ⟨1, htwo⟩
    have eq : vZero = vOne :=
      connected_zero_edge_vertices_equal g hc hz vZero vOne
    have hh := congrArg Fin.val eq
    have : (0 : Nat) = 1 := hh
    omega

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
