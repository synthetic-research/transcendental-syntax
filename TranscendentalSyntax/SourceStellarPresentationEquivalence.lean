import TranscendentalSyntax.SourceStellarQuotientPresentations

/-!
# Completeness of independent bijective renaming for source presentations

For the explicitly chosen *bijective* interpretation of the paper's
alpha-equivalence, equality of quotient-level constellations is
equivalent to the existence of a variable permutation at each star
index taking one raw presentation to the other.

The existence direction is classical, and this theorem does not
resolve whether the paper's ambiguous Notation 2.4 intends that
bijective notion or a broader notion of variable-to-variable renaming.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Two raw indexed stars representing the same alpha-class differ
    by an actual bijection of their variable names. -/
theorem renameRawStar_of_alphaClassEq {σ : Signature}
    (a b : RawStar σ) (h : alphaClassOfRaw a = alphaClassOfRaw b) :
    ∃ ρ : VariablePermutation, renameRawStar ρ a = b := by
  rcases a with ⟨n, a⟩
  rcases b with ⟨m, b⟩
  have hn : n = m := congrArg Sigma.fst h
  subst m
  have hq : (Quotient.mk (alphaSetoid σ n) a : AlphaStar σ n) =
      Quotient.mk (alphaSetoid σ n) b := by
    have hh : HEq (Quotient.mk (alphaSetoid σ n) a)
        (Quotient.mk (alphaSetoid σ n) b) :=
      (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq hh
  obtain ⟨ρ, hr⟩ : AlphaEq a b := Quotient.exact hq
  refine ⟨ρ, ?_⟩
  change (⟨n, renameStar ρ.forward a⟩ : RawStar σ) = ⟨n,b⟩
  rw [hr]

/-- Class equality and independent source-star renaming coincide. -/
theorem quotientOfRaw_eq_iff_renaming {σ : Signature}
    (Φ Ψ : RawConstellation σ) :
    quotientOfRaw Φ = quotientOfRaw Ψ ↔
    ∃ ρ : Nat → VariablePermutation,
      renameRawConstellation ρ Φ = Ψ := by
  constructor
  · intro h
    classical
    have hper : ∀ i : Nat,
        ∃ ρ : VariablePermutation,
          (Φ i).map (renameRawStar ρ) = Ψ i := by
      intro i
      have hi := congrArg (fun f : Constellation σ => f i) h
      cases ha : Φ i with
      | none =>
          cases hb : Ψ i with
          | none =>
              exact ⟨VariablePermutation.identity, by simp [ha, hb]⟩
          | some star =>
              simp [quotientOfRaw, ha, hb] at hi
      | some a =>
          cases hb : Ψ i with
          | none =>
              simp [quotientOfRaw, ha, hb] at hi
          | some b =>
              have heq : alphaClassOfRaw a = alphaClassOfRaw b := by
                simpa [quotientOfRaw, ha, hb] using hi
              obtain ⟨ρ, hr⟩ := renameRawStar_of_alphaClassEq a b heq
              refine ⟨ρ, ?_⟩
              simp [ha, hb, hr]
    let ρ : Nat → VariablePermutation := fun i =>
      Classical.choose (hper i)
    refine ⟨ρ, ?_⟩
    funext i
    exact Classical.choose_spec (hper i)
  · rintro ⟨ρ, hρ⟩
    rw [← hρ]
    exact (quotientOfRaw_rename Φ ρ).symm

end TranscendentalSyntax.SourceStellar
