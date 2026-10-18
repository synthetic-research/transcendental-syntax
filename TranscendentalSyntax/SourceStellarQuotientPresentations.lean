import TranscendentalSyntax.SourceStellarDiagramClassRenaming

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

/-- One representative of an indexed alpha-star, using quotient choice.
    Its choice is mathematically irrelevant for the underlying star
    quotient, but choosing it does not give a canonical syntactic term. -/
noncomputable def chooseRawStar {σ : Signature}
    (q : IndexedAlphaStar σ) : RawStar σ :=
  ⟨q.1, Quotient.out q.2⟩

theorem alphaClassOf_chosen {σ : Signature}
    (q : IndexedAlphaStar σ) :
    alphaClassOfRaw (chooseRawStar q) = q := by
  cases q with
  | mk n q =>
      apply congrArg (Sigma.mk n)
      exact Quotient.out_eq q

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

end TranscendentalSyntax.SourceStellar
