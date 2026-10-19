import TranscendentalSyntax.TrackBGraphRigidity

/-!
# Track B1.0 — source-qualified single selectable ray position

Over the exact ground raw constellation [a,+c]+[-c]+[-c],
each source star has *at most one selected ray position*:
source 0 has selected position 1; source 1 or 2 has position 0.
This proof transports the raw star inventory through arbitrary
per-source bijective alpha-renamings before using the source ray
indices. It makes no finiteness assumption on diagram presentations.

Combined with occurrence-ray injectivity, this will impose a
degree-one bound on any source diagram over this constellation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every selected ray of an arbitrary α-representative has the one
    permitted position. For the positive source template it is 1;
    for either negative source template it is 0. -/
theorem selected_ray_position
    (ε : DiagramOver (quotientOfRaw Φ) C)
    {i : Nat} (r : IndexedRay ε.raw i)
    (hsel : HasSelectedColour C r.value) :
    r.index.val = if i = 0 then 1 else 0 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram true) ε
  have hraw : renameRawConstellation ρ Φ = ε.raw := by
    simpa only [diagram, presentedDiagramOver] using hρ
  by_cases hi : i = 0
  · subst i
    have hs : ε.raw 0 =
        some ⟨2, renameStar (ρ 0).forward centre⟩ := by
      rw [← hraw]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hsigma :
        (⟨r.count, r.star⟩ : RawStar σ) =
        ⟨2, renameStar (ρ 0).forward centre⟩ :=
      Option.some.inj (r.found.symm.trans hs)
    have hc : r.count = 2 := congrArg Sigma.fst hsigma
    have hb : r.index.val < 2 := by
      simpa [hc] using r.index.isLt
    have hp : r.index.val = 1 := by
      by_contra hneq
      have hz : r.index.val = 0 := by omega
      exact unselectable_zero ε r hz hsel
    simpa using hp
  · have hsupport : i = 1 ∨ i = 2 := by
      by_contra hno
      have h1 : i ≠ 1 := by
        intro h
        exact hno (Or.inl h)
      have h2 : i ≠ 2 := by
        intro h
        exact hno (Or.inr h)
      have hn : ε.raw i = none := by
        rw [← hraw]
        simp [renameRawConstellation, Φ, hi, h1, h2]
      have hf := r.found
      rw [hn] at hf
      cases hf
    rcases hsupport with h1 | h2
    · subst i
      have hs : ε.raw 1 =
          some ⟨1, renameStar (ρ 1).forward negative⟩ := by
        rw [← hraw]
        simp [renameRawConstellation, renameRawStar, Φ]
      have heq :
          (⟨r.count, r.star⟩ : RawStar σ) =
          ⟨1, renameStar (ρ 1).forward negative⟩ :=
        Option.some.inj (r.found.symm.trans hs)
      have hc : r.count = 1 := congrArg Sigma.fst heq
      have hb : r.index.val < 1 := by
        simpa [hc] using r.index.isLt
      have hp : r.index.val = 0 := by omega
      simpa using hp
    · subst i
      have hs : ε.raw 2 =
          some ⟨1, renameStar (ρ 2).forward negative⟩ := by
        rw [← hraw]
        simp [renameRawConstellation, renameRawStar, Φ]
      have heq :
          (⟨r.count, r.star⟩ : RawStar σ) =
          ⟨1, renameStar (ρ 2).forward negative⟩ :=
        Option.some.inj (r.found.symm.trans hs)
      have hc : r.count = 1 := congrArg Sigma.fst heq
      have hb : r.index.val < 1 := by
        simpa [hc] using r.index.isLt
      have hp : r.index.val = 0 := by omega
      simpa using hp

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
