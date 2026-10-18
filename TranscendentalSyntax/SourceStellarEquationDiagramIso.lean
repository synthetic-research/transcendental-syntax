import TranscendentalSyntax.SourceStellarEquationPortIdentity

/-!
# Source diagram equations under isomorphism

The two raw constellations of an isomorphism may differ by
independent bijective alpha-renamings. A selected ray is determined
by its raw constellation index and ray position; that fact, combined
with the explicit raw renaming, must be proved at the term level
before transporting any equation solutions.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A selected ray in two alpha-related raw constellations has
the expected renamed value when its source index and position
agree. This uses the *actual* indexed source rays, not a postulate
about chosen graph equations. -/
theorem IndexedRay.value_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward r.value = s.value := by
  subst Θ
  have h := IndexedRay.value_eq_of_position
    (r.rename Φ ρ) s hpos
  simpa only [IndexedRay.rename_value] using h

/-- The preceding ray identity also survives erasure of all
polarity/colour annotations, which is the operation used by P(delta). -/
theorem IndexedRay.underlying_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward (Term.underlying r.value) =
      Term.underlying s.value := by
  rw [← Term.underlying_rename]
  exact congrArg Term.underlying
    (IndexedRay.value_eq_renamed ρ hraw r s hpos)

end TranscendentalSyntax.SourceStellar
