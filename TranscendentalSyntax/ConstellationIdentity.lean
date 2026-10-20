import TranscendentalSyntax.Syntax

/-!
# Constellation identity

Constellations up to α-equivalence (ES2022 Notation 2.4 and Convention 2.5;
thesis §48.12): independent bijective renaming of each star, and raw
presentations of quotient-level constellations.

This module merges `ConstellationRenaming`, `ConstellationQuotient` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Quotient invariance under independent bijective star renamings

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
      simp [quotientOfRaw, renameRawConstellation, h, alphaClassOfRaw_rename]

/-- Renamings do not add or erase star occurrences. -/
theorem occurs_rename_iff {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    (i : Nat) :
    Occurs (renameRawConstellation ρ Φ) i ↔ Occurs Φ i := by
  unfold Occurs renameRawConstellation
  cases h : Φ i with
  | none => simp
  | some star => simp

end TranscendentalSyntax.SourceStellar


/-!
## Existence of raw presentations of quotient-level source constellations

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
              exact ⟨VariablePermutation.identity, by simp⟩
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
              simp [hr]
    let ρ : Nat → VariablePermutation := fun i =>
      Classical.choose (hper i)
    refine ⟨ρ, ?_⟩
    funext i
    exact Classical.choose_spec (hper i)
  · rintro ⟨ρ, hρ⟩
    rw [← hρ]
    exact (quotientOfRaw_rename Φ ρ).symm


end TranscendentalSyntax.SourceStellar
