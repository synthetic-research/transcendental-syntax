import TranscendentalSyntax.TrackBTemplateSaturationEdgeCount

/-!
# Track B — connected two-edge graphs have a common endpoint

This is a graph theorem independent of source-star labels, ray duality,
and output counting. It is a reusable prerequisite for the exact
template-simple fan census.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- In any connected two-edge finite multigraph, the two distinct
    edges meet at some vertex, including when the graph has loops.
    No cardinality bound on vertices is stipulated in the theorem. -/
theorem connected_two_edges_share_endpoint
    (g : FiniteMultigraph)
    (hc : g.Connected)
    (hn : g.edgeCount = 2)
    (e₀ e₁ : Fin g.edgeCount)
    (hne : e₀ ≠ e₁) :
    g.source e₀ = g.source e₁ ∨
    g.source e₀ = g.target e₁ ∨
    g.target e₀ = g.source e₁ ∨
    g.target e₀ = g.target e₁ := by
  by_cases h : g.source e₀ = g.source e₁ ∨
      g.source e₀ = g.target e₁ ∨
      g.target e₀ = g.source e₁ ∨
      g.target e₀ = g.target e₁
  · exact h
  exfalso
  have edgeCases (e : Fin g.edgeCount) : e = e₀ ∨ e = e₁ := by
    by_cases hz : e = e₀
    · exact Or.inl hz
    · right
      apply Fin.ext
      have hb := e.isLt
      have hb0 := e₀.isLt
      have hb1 := e₁.isLt
      have hdiff : e₀.val ≠ e₁.val := by
        intro heq
        exact hne (Fin.ext heq)
      have hdiff2 : e.val ≠ e₀.val := by
        intro heq
        exact hz (Fin.ext heq)
      omega
  have noCommon (v : Fin g.vertexCount)
      (h0 : v = g.source e₀ ∨ v = g.target e₀)
      (h1 : v = g.source e₁ ∨ v = g.target e₁) : False := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact h (Or.inl (h0.symm.trans h1))
    · exact h (Or.inr (Or.inl (h0.symm.trans h1)))
    · exact h (Or.inr (Or.inr (Or.inl (h0.symm.trans h1))))
    · exact h (Or.inr (Or.inr (Or.inr (h0.symm.trans h1))))
  have walkStay {u v : Fin g.vertexCount}
      (w : g.Walk u v) :
      (u = g.source e₀ ∨ u = g.target e₀) →
      (v = g.source e₀ ∨ v = g.target e₀) := by
    induction w with
    | refl _ =>
      intro hu
      exact hu
    | step e adjacent tail ih =>
      intro hu
      rcases edgeCases e with he | he
      · subst e
        apply ih
        rcases adjacent with ⟨_, ht⟩ | ⟨_, ht⟩
        · exact Or.inr ht
        · exact Or.inl ht
      · subst e
        have hu' : u = g.source e₁ ∨ u = g.target e₁ := by
          rcases adjacent with ⟨hs, _⟩ | ⟨ht, _⟩
          · exact Or.inl hs
          · exact Or.inr ht
        exact False.elim (noCommon u hu hu')
  have last : g.source e₁ = g.source e₀ ∨
      g.source e₁ = g.target e₀ :=
    walkStay (hc.2 (g.source e₀) (g.source e₁)) (Or.inl rfl)
  exact noCommon (g.source e₁) last (Or.inl rfl)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
