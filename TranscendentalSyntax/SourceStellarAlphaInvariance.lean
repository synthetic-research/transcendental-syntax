import TranscendentalSyntax.SourceStellarAlphaAudit

/-!
# Quotient invariance under independent bijective star renamings

This is the first explicit descent result for the chosen bijective
interpretation of Convention 2.5: changing variable names separately
in each indexed star leaves the quotient-level constellation unchanged.

It is NOT yet a theorem that the labelled dependency graph, diagrams,
saturation, or execution descend to the quotient. Those further
invariance statements need separate proof.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Rename every ray of one indexed star, preserving its cardinality
    and its ray-index identities. -/
def renameRawStar {σ : Signature}
    (ρ : VariablePermutation) (s : RawStar σ) : RawStar σ :=
  ⟨s.1, renameStar ρ.forward s.2⟩

/-- Star-local renamings: unlike a single global renaming, each source
    occurrence may choose its own invertible change of variable names. -/
def renameRawConstellation {σ : Signature}
    (ρ : Nat → VariablePermutation) (Φ : RawConstellation σ) :
    RawConstellation σ :=
  fun i => (Φ i).map (renameRawStar (ρ i))

theorem alphaClassOfRaw_rename {σ : Signature}
    (ρ : VariablePermutation) (s : RawStar σ) :
    alphaClassOfRaw (renameRawStar ρ s) = alphaClassOfRaw s := by
  cases s with
  | mk n star =>
      apply congrArg (Sigma.mk n)
      apply Quotient.sound
      exact alphaEq_symm ⟨ρ, rfl⟩

/-- Renaming a presentation independently at each star index changes
    no quotient-level constellation. -/
theorem quotientOfRaw_rename {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation) :
    quotientOfRaw (renameRawConstellation ρ Φ) = quotientOfRaw Φ := by
  funext i
  cases h : Φ i with
  | none =>
      simp [quotientOfRaw, renameRawConstellation, h]
  | some star =>
      change some (alphaClassOfRaw (renameRawStar (ρ i) star)) =
        some (alphaClassOfRaw star)
      rw [alphaClassOfRaw_rename]

/-- Renamings do not add or erase star occurrences. -/
theorem occurs_rename_iff {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    (i : Nat) :
    Occurs (renameRawConstellation ρ Φ) i ↔ Occurs Φ i := by
  unfold Occurs renameRawConstellation
  cases h : Φ i with
  | none => simp [h]
  | some star => simp [h]

end TranscendentalSyntax.SourceStellar
