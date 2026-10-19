import TranscendentalSyntax.TrackBGroundSourceNormalization

/-!
# Track B1.0 — endpoint classification in the ground source example

These are source-level statements about selected dependency edges, not
about arbitrary graph labels or enumerator-provided candidate lists.
They rely on the previously proved alpha-rigidity of this particular
variable-free constellation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A source ray, transported along raw ground-constellation identity,
    has exactly the same value; this is proof-only transport. -/
private theorem raw_cast_value
    {raw : RawConstellation σ} {i : Nat}
    (h : raw = Φ) (r : IndexedRay raw i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

/-- Selected indexed rays have no possibilities other than the
    positive +c ray from source 0, or the negative -c ray from 1/2. -/
theorem selected_ray_value
    (δ : DiagramOver (quotientOfRaw Φ) C)
    {i : Nat} (r : IndexedRay δ.raw i)
    (hsel : HasSelectedColour C r.value) :
    r.value = if i = 0 then plus else minus := by
  have hraw := raw_eq_phi δ
  let s : IndexedRay Φ i := hraw ▸ r
  have hv : s.value = r.value := raw_cast_value hraw r
  have hpos := selected_ray_position δ r hsel
  by_cases h0 : i = 0
  · subst i
    have eq : s.value = positiveAt.value := by
      apply IndexedRay.value_eq_of_position
      simpa [s] using hpos
    rw [← hv, eq]
    rfl
  · have h1or2 : i = 1 ∨ i = 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · by_cases h2 : i = 2
        · exact Or.inr h2
        · have hn : Φ i = none := by
            simp [Φ, h0, h1, h2]
          have hf := s.found
          rw [hn] at hf
          cases hf
    rcases h1or2 with hi | hi
    · subst i
      have eq : s.value = negativeAtOne.value := by
        apply IndexedRay.value_eq_of_position
        simpa [s, h0] using hpos
      rw [← hv, eq]
      rfl
    · subst i
      have eq : s.value = negativeAtTwo.value := by
        apply IndexedRay.value_eq_of_position
        simpa [s, h0] using hpos
      rw [← hv, eq]
      rfl

/-- Source duality of this pair of *ground positive* rays is impossible:
    substitution cannot change either nullary coloured head. -/
theorem plus_not_self_dual : ¬ Dual C plus plus := by
  intro h
  obtain ⟨_, _, θ, heq⟩ := h
  simp [plus, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at heq

/-- The same obstruction for a pair of negative ground rays. -/
theorem minus_not_self_dual : ¬ Dual C minus minus := by
  intro h
  have heq := h.2.2.2
  simp [minus, Term.rename, Term.subst,
    Term.opposite, Head.opposite] at heq

/-- Every dependency edge must connect *source 0* to one of
    the two negative source indices. This is an orientation-free
    classification of the actual underlying source labels. -/
theorem edge_has_positive_and_negative
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ((δ.diagram.presentation.map.edge e).source = 0 ∧
      (δ.diagram.presentation.map.edge e).target ≠ 0) ∨
    ((δ.diagram.presentation.map.edge e).source ≠ 0 ∧
      (δ.diagram.presentation.map.edge e).target = 0) := by
  let d := δ.diagram.presentation.map.edge e
  have hl := selected_ray_value δ d.left d.dual.1
  have hr := selected_ray_value δ d.right d.dual.2.1
  by_cases hs : d.source = 0
  · left
    refine ⟨hs, ?_⟩
    intro ht
    have both : Dual C plus plus := by
      have hd := d.dual
      rw [hl, hr] at hd
      simpa [hs, ht] using hd
    exact plus_not_self_dual both
  · right
    refine ⟨hs, ?_⟩
    by_contra ht
    have both : Dual C minus minus := by
      have hd := d.dual
      rw [hl, hr] at hd
      simpa [hs, ht] using hd
    exact minus_not_self_dual both

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
