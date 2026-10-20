import TranscendentalSyntax.TrackBActiveSelectedPort

/-!
# Universally selected ground ray values for the active two-colour source

This theorem gives the exact coloured head of every semantic
dependency-edge endpoint, through all independently alpha-renamed
representatives of the raw source constellation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem active_value_cast
    {raw : RawConstellation activeSignature} {i : Nat}
    (h : raw = activeRaw) (r : IndexedRay raw i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

private theorem active_position_cast
    {raw : RawConstellation activeSignature} {i : Nat}
    (h : raw = activeRaw) (r : IndexedRay raw i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- The only possible selected value at source 0/1/2/3 is respectively
positive c₀, negative c₀, positive c₁, negative c₁. In particular neither uncoloured neutral a ray
can be selected as an edge endpoint. -/
theorem active_selected_value
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    {i : Nat} (ray : IndexedRay δ.raw i)
    (hsel : HasSelectedColour activeColours ray.value) :
    ray.value =
      (if i = 0 then activePositiveZero
        else if i = 1 then activeNegativeZero
        else if i = 2 then activePositiveOne
        else activeNegativeOne) := by
  let s : IndexedRay activeRaw i := active_raw_eq δ ▸ ray
  have hv : s.value = ray.value :=
    active_value_cast (active_raw_eq δ) ray
  have hp : s.index.val = ray.index.val :=
    active_position_cast (active_raw_eq δ) ray
  have hpos := active_selected_position δ ray hsel
  by_cases h0 : i = 0
  · subst i
    have hs : s.index.val = 1 := by
      rw [hp]
      simpa using hpos
    have heq : s.value = (activePositiveRay true).value := by
      apply IndexedRay.value_eq_of_position
      simpa [activePositiveRay] using hs
    have hval : s.value = activePositiveZero := by
      simpa [activePositiveRay, IndexedRay.value, activePositiveStar]
        using heq
    simpa using (hv.symm.trans hval)
  · by_cases h1 : i = 1
    · subst i
      have hs : s.index.val = 0 := by
        rw [hp]
        simpa using hpos
      have heq : s.value = (activeNegativeRay true).value := by
        apply IndexedRay.value_eq_of_position
        simpa [activeNegativeRay] using hs
      have hval : s.value = activeNegativeZero := by
        simpa [activeNegativeRay, IndexedRay.value, activeNegativeStar]
          using heq
      simpa [h0] using (hv.symm.trans hval)
    · by_cases h2 : i = 2
      · subst i
        have hs : s.index.val = 1 := by
          rw [hp]
          simpa using hpos
        have heq : s.value = (activePositiveRay false).value := by
          apply IndexedRay.value_eq_of_position
          simpa [activePositiveRay] using hs
        have hval : s.value = activePositiveOne := by
          simpa [activePositiveRay, IndexedRay.value, activePositiveStar]
            using heq
        simpa [h0, h1] using (hv.symm.trans hval)
      · by_cases h3 : i = 3
        · subst i
          have hs : s.index.val = 0 := by
            rw [hp]
            simpa using hpos
          have heq : s.value = (activeNegativeRay false).value := by
            apply IndexedRay.value_eq_of_position
            simpa [activeNegativeRay] using hs
          have hval : s.value = activeNegativeOne := by
            simpa [activeNegativeRay, IndexedRay.value, activeNegativeStar]
              using heq
          simpa [h0, h1, h2] using (hv.symm.trans hval)
        · have hnone : activeRaw i = none := by
            simp [activeRaw, h0, h1, h2, h3]
          have hf := s.found
          rw [hnone] at hf
          cases hf

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
