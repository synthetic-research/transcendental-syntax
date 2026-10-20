import TranscendentalSyntax.TrackBTemplateExactCensus

/-!
# Track B — exact free-port inventory of the canonical 2022-style fan

The unique source-labelled saturated template-simple ground class has
a canonical representative with two negative links. We prove that its
only free occurrence port is the neutral a of the centre star. This
is not a theorem about the published unrestricted execution operator
or a quotient of all principal actualisation values.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- The canonical template-simple fan has exactly one occurrence-local
    free ray position, the neutral centre ray a at (vertex 0, ray 0).
    Both -c positions and the centre +c position are linked. -/
theorem templateFan_only_free
    (p : RayPort templateFan.diagram.presentation.graph)
    (hp : FreePort templateFan p) :
    p = ⟨(0 : Fin 3), 0⟩ := by
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  rcases p with ⟨v, k⟩
  change k < s.1 at hlt
  have hv : v = (0 : Fin 3) ∨ v = (1 : Fin 3) ∨
      v = (2 : Fin 3) := by
    have hb := v.isLt
    change v.val < 3 at hb
    by_cases h0 : v.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : v.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · right
        right
        have h2 : v.val = 2 := by omega
        exact Fin.ext h2
  rcases hv with h0 | h1 | h2
  · subst v
    have hn : s.1 = 2 := by
      change (quotientOfRaw Φ) 0 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk
    · subst k
      rfl
    · subst k
      exfalso
      apply hnot
      exact ⟨(0 : Fin 2), Or.inl (by decide)⟩
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) 1 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨(0 : Fin 2), Or.inr (by decide)⟩
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) 2 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨(1 : Fin 2), Or.inr (by decide)⟩

/-- The chosen 2022-style fan has exactly one saturated diagram class,
    and that representative has only the a free port, with principal
    actualisation certified by template_fan_actualises_to_a. -/
theorem templateSimple_ground_structure_and_free_port :
    (∀ d : SourceDiagram (quotientOfRaw Φ) C,
      TemplateSimpleGroundSaturated d ↔
        d = sourceDiagramOf templateFan) ∧
    (∀ p : RayPort templateFan.diagram.presentation.graph,
      FreePort templateFan p →
        p = ⟨(0 : Fin 3), 0⟩) ∧
    templateFanPrincipal.actualiseAt
      ({ port := ⟨(0 : Fin 3), 0⟩
         ray := { count := 2, star := centre, found := by rfl, index := 0 }
         position_eq := rfl
         free := template_fan_a_free } : templateFan.FreeRayWitness) =
      ScopedTerm.fromTerm (0 : Fin 3) a := by
  refine ⟨ground_templateSimple_saturated_iff_fan,
    templateFan_only_free, ?_⟩
  exact template_fan_actualises_to_a

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
