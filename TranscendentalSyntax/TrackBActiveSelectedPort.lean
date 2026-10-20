import TranscendentalSyntax.TrackBActiveGroundRigidity

/-!
# Selected ray positions over the full active two-colour source

This source-universal property is essential to the full link
classification; it ranges over every independently alpha-renamed
diagram presentation, not merely the concrete positive/negative
rays chosen when constructing candidate diagrams.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem active_raw_cast_position
    {raw : RawConstellation activeSignature} {i : Nat}
    (h : raw = activeRaw) (ray : IndexedRay raw i) :
    (h ▸ ray).index.val = ray.index.val := by
  cases h
  rfl

private theorem active_raw_cast_value
    {raw : RawConstellation activeSignature} {i : Nat}
    (h : raw = activeRaw) (ray : IndexedRay raw i) :
    (h ▸ ray).value = ray.value := by
  cases h
  rfl

private theorem active_neutral_not_selected :
    ¬ HasSelectedColour activeColours activeNeutral := by
  intro h
  obtain ⟨i, _⟩ := h
  exact Fin.elim0 i

/-- Every selected ray in ANY alpha-representative of the active
ground source is at index 1 in a positive centre (0 or 2) and index
0 in a negative singleton (1 or 3). -/
theorem active_selected_position
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    {i : Nat} (r : IndexedRay δ.raw i)
    (hsel : HasSelectedColour activeColours r.value) :
    r.index.val = if i = 0 ∨ i = 2 then 1 else 0 := by
  let s : IndexedRay activeRaw i := active_raw_eq δ ▸ r
  have hv : s.value = r.value :=
    active_raw_cast_value (active_raw_eq δ) r
  have hselS : HasSelectedColour activeColours s.value := by
    rw [hv]
    exact hsel
  have hpos : s.index.val = r.index.val :=
    active_raw_cast_position (active_raw_eq δ) r
  by_cases h0 : i = 0
  · subst i
    have hsource : activeRaw 0 =
        some ⟨2, activePositiveStar true⟩ := by
      simp [activeRaw]
    have hsigma :
        (⟨s.count, s.star⟩ : RawStar activeSignature) =
          ⟨2, activePositiveStar true⟩ :=
      Option.some.inj (s.found.symm.trans hsource)
    have hn : s.count = 2 := congrArg Sigma.fst hsigma
    have hb : s.index.val < 2 := by
      simpa [hn] using s.index.isLt
    have wanted : s.index.val = 1 := by
      by_cases h1 : s.index.val = 1
      · exact h1
      · have hzero : s.index.val = 0 := by omega
        let base : IndexedRay activeRaw 0 := {
          count := 2
          star := activePositiveStar true
          found := hsource
          index := 0
        }
        have heq : s.value = base.value :=
          IndexedRay.value_eq_of_position s base
            (by simpa [base] using hzero)
        have hv0 : base.value = activeNeutral := rfl
        exact False.elim (active_neutral_not_selected
          (by rw [heq, hv0] at hselS; exact hselS))
    rw [← hpos]
    simpa using wanted
  · by_cases h2 : i = 2
    · subst i
      have hsource : activeRaw 2 =
          some ⟨2, activePositiveStar false⟩ := by
        simp [activeRaw]
      have hsigma :
          (⟨s.count, s.star⟩ : RawStar activeSignature) =
            ⟨2, activePositiveStar false⟩ :=
        Option.some.inj (s.found.symm.trans hsource)
      have hn : s.count = 2 := congrArg Sigma.fst hsigma
      have hb : s.index.val < 2 := by
        simpa [hn] using s.index.isLt
      have wanted : s.index.val = 1 := by
        by_cases h1 : s.index.val = 1
        · exact h1
        · have hzero : s.index.val = 0 := by omega
          let base : IndexedRay activeRaw 2 := {
            count := 2
            star := activePositiveStar false
            found := hsource
            index := 0
          }
          have heq : s.value = base.value :=
            IndexedRay.value_eq_of_position s base
              (by simpa [base] using hzero)
          have hv0 : base.value = activeNeutral := rfl
          exact False.elim (active_neutral_not_selected
            (by rw [heq, hv0] at hselS; exact hselS))
      rw [← hpos]
      simpa [h0] using wanted
    · have hother : i = 1 ∨ i = 3 := by
        by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases h3 : i = 3
          · exact Or.inr h3
          · have hn : activeRaw i = none := by
              simp [activeRaw, h0, h1, h2, h3]
            have hf := s.found
            rw [hn] at hf
            cases hf
      rcases hother with h1 | h3
      · subst i
        have hsource : activeRaw 1 =
            some ⟨1, activeNegativeStar true⟩ := by
          simp [activeRaw]
        have hsigma :
            (⟨s.count, s.star⟩ : RawStar activeSignature) =
              ⟨1, activeNegativeStar true⟩ :=
          Option.some.inj (s.found.symm.trans hsource)
        have hn : s.count = 1 := congrArg Sigma.fst hsigma
        have wanted : s.index.val = 0 := by
          have hb : s.index.val < 1 := by
            simpa [hn] using s.index.isLt
          omega
        rw [← hpos]
        simpa using wanted
      · subst i
        have hsource : activeRaw 3 =
            some ⟨1, activeNegativeStar false⟩ := by
          simp [activeRaw]
        have hsigma :
            (⟨s.count, s.star⟩ : RawStar activeSignature) =
              ⟨1, activeNegativeStar false⟩ :=
          Option.some.inj (s.found.symm.trans hsource)
        have hn : s.count = 1 := congrArg Sigma.fst hsigma
        have wanted : s.index.val = 0 := by
          have hb : s.index.val < 1 := by
            simpa [hn] using s.index.isLt
          omega
        rw [← hpos]
        simpa using wanted

/-- Each endpoint of every dependency edge uses the unique
selected position of the corresponding original source star. -/
theorem active_edge_selected_positions
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.leftPort e).position =
      (if δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) = 0 ∨
        δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) = 2 then 1 else 0) ∧
    (δ.diagram.presentation.rightPort e).position =
      (if δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) = 0 ∨
        δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) = 2 then 1 else 0) := by
  constructor
  · change (δ.diagram.presentation.map.edge e).left.index.val =
      if (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) = 0 ∨
        δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e) = 2) then 1 else 0
    rw [← δ.diagram.presentation.map.preservesSource e]
    exact active_selected_position δ
      (δ.diagram.presentation.map.edge e).left
      (δ.diagram.presentation.map.edge e).dual.1
  · change (δ.diagram.presentation.map.edge e).right.index.val =
      if (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) = 0 ∨
        δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e) = 2) then 1 else 0
    rw [← δ.diagram.presentation.map.preservesTarget e]
    exact active_selected_position δ
      (δ.diagram.presentation.map.edge e).right
      (δ.diagram.presentation.map.edge e).dual.2.1

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
