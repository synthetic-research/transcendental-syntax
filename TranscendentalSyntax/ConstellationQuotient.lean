import TranscendentalSyntax.ConstellationRenaming

/-!
# Existence of raw presentations of quotient-level source constellations

The raw-star families used to state diagrams have a surjective projection
onto the chosen bijective alpha-quotient. Every quotient constellation
has a raw presentation; representative selection is classical and is
not a source-level computation.

This is *not yet* a definition of canonical diagram identity across
distinct raw presentations. That construction must further quotient
the transported labelled graph isomorphism relation.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Every quotient class has a raw representative. This is a genuine
    existence proof from quotient induction, not a chosen canonical term. -/
private theorem existsRawStarOfClass {σ : Signature}
    (q : IndexedAlphaStar σ) :
    ∃ s : RawStar σ, alphaClassOfRaw s = q := by
  rcases q with ⟨n, q⟩
  induction q using Quotient.inductionOn with
  | _ star =>
      exact ⟨⟨n, star⟩, rfl⟩

/-- One representative of an indexed alpha-star, chosen classically. -/
noncomputable def chooseRawStar {σ : Signature}
    (q : IndexedAlphaStar σ) : RawStar σ :=
  Classical.choose (existsRawStarOfClass q)

theorem alphaClassOf_chosen {σ : Signature}
    (q : IndexedAlphaStar σ) :
    alphaClassOfRaw (chooseRawStar q) = q :=
  Classical.choose_spec (existsRawStarOfClass q)

/-- An arbitrary countable family of alpha-stars admits representatives.
    The choice is made separately at each constellation index. -/
noncomputable def chooseRawConstellation {σ : Signature}
    (Ψ : Constellation σ) : RawConstellation σ :=
  fun i => (Ψ i).map chooseRawStar

/-- The projection of that chosen presentation is exactly the source
    constellation; no finiteness assumption on its support. -/
theorem quotientOfRaw_chosen {σ : Signature}
    (Ψ : Constellation σ) :
    quotientOfRaw (chooseRawConstellation Ψ) = Ψ := by
  funext i
  cases h : Ψ i with
  | none =>
      simp [quotientOfRaw, chooseRawConstellation, h]
  | some q =>
      simp [quotientOfRaw, chooseRawConstellation, h,
        alphaClassOf_chosen]


/-! ## Raw representative comparison via independent bijective α-renamings -/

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
    injection h with _ hh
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
