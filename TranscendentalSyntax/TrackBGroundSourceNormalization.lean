import TranscendentalSyntax.TrackBWitnessMultiplicity

/-!
# Track B1.0 — ground constellations are rigid under variable renaming

The three source templates contain no variables. Thus every
independent bijective source-star alpha-renaming fixes this particular
raw constellation, despite the general SourceDiagram quotient
allowing nontrivial alpha-representatives.

This permits the remaining witness endpoint census to inspect the
actual source indices and actual ground rays without silently
selecting a convenient α-representative.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem rename_a (ρ : Nat → Nat) :
    Term.rename ρ a = a := by
  change Term.app (Head.plain 1 : Head σ) (fun i => Term.rename ρ (Fin.elim0 i)) =
    Term.app (Head.plain 1 : Head σ) Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

private theorem rename_plus (ρ : Nat → Nat) :
    Term.rename ρ plus = plus := by
  change Term.app (Head.colour true 0 rfl : Head σ)
      (fun i => Term.rename ρ (Fin.elim0 i)) =
    Term.app (Head.colour true 0 rfl : Head σ) Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

private theorem rename_minus (ρ : Nat → Nat) :
    Term.rename ρ minus = minus := by
  change Term.app (Head.colour false 0 rfl : Head σ)
      (fun i => Term.rename ρ (Fin.elim0 i)) =
    Term.app (Head.colour false 0 rfl : Head σ) Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

private theorem rename_centre (ρ : Nat → Nat) :
    renameStar ρ centre = centre := by
  funext i
  have hv : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
    have bound := i.isLt
    change i.val < 2 at bound
    by_cases hz : i.val = 0
    · exact Or.inl (Fin.ext hz)
    · right
      have ho : i.val = 1 := by omega
      exact Fin.ext ho
  rcases hv with h | h
  · subst i
    simpa [renameStar, centre] using rename_a ρ
  · subst i
    simpa [renameStar, centre] using rename_plus ρ

private theorem rename_negative (ρ : Nat → Nat) :
    renameStar ρ negative = negative := by
  funext i
  exact rename_minus ρ

/-- Independent per-source variable renaming is the identity on this
    ground constellation, including its two different negative indices. -/
theorem rename_phi (ρ : Nat → VariablePermutation) :
    renameRawConstellation ρ Φ = Φ := by
  funext i
  by_cases h0 : i = 0
  · subst i
    simp [renameRawConstellation, renameRawStar, Φ, rename_centre]
  · by_cases h1 : i = 1
    · subst i
      simp [renameRawConstellation, renameRawStar, Φ, rename_negative]
    · by_cases h2 : i = 2
      · subst i
        simp [renameRawConstellation, renameRawStar, Φ, rename_negative]
      · simp [renameRawConstellation, Φ, h0, h1, h2]

/-- Every DiagramOver representative of the quotient-level *ground*
    constellation carries precisely the same raw star inventory.
    This is a theorem, not a new restriction or quotient policy. -/
theorem raw_eq_phi
    (δ : DiagramOver (quotientOfRaw Φ) C) :
    δ.raw = Φ := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram true) δ
  have h : renameRawConstellation ρ Φ = δ.raw := by
    simpa only [diagram, presentedDiagramOver] using hρ
  rw [rename_phi] at h
  exact h.symm

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
