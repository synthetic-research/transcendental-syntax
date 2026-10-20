import TranscendentalSyntax.UnderlyingEquations

/-!
# Principal unifiers

A principal unifier of an equation is a solution through which every
other solution factors. `ScopedEquation.PrincipalFamilySolution` is the
same notion for an indexed family of equations; the index keeps edge
multiplicity. No algorithm is assumed.

The sources treat unification as a preliminary: ES2020 Defs 1–6,
ES2022 Appendix A and thesis Appendix B. Existence is proved
elsewhere: in cases by `ScopedElementaryUnification`,
`ScopedGroundUnification`, `NullaryPrincipalUnification` and
`FinitePrincipalMGUExistence`, and for every signature in the
`BinaryUnifierCorrespondence` bridge.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Sequential application of mathematical substitutions equals a
single substitution whose variable images are substituted. -/
theorem ScopedTerm.subst_comp {σ : Signature} {ι : Type}
    (θ μ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst μ (ScopedTerm.subst θ t) =
      ScopedTerm.subst (fun v x => ScopedTerm.subst μ (θ v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst μ (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun v x => ScopedTerm.subst μ (θ v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The factorisation condition used by the word *principal*: every
unifier of q is an instance of this one. No algorithm is assumed. -/
structure ScopedEquation.PrincipalUnifier {σ : Signature} {ι : Type}
    (q : ScopedEquation σ ι) where
  substitution : ι → Nat → ScopedTerm σ ι
  solves : ScopedEquation.Satisfied substitution q
  principal : ∀ η : ι → Nat → ScopedTerm σ ι,
    ScopedEquation.Satisfied η q →
    ∃ μ : ι → Nat → ScopedTerm σ ι,
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

/-- A principal solution of an *indexed family* of equations. Unlike
merely witnessing global solvability, every other solution factors
through this substitution. The index type preserves edge multiplicity. -/
structure ScopedEquation.PrincipalFamilySolution
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι) where
  substitution : ι → Nat → ScopedTerm σ ι
  solves : ∀ e, ScopedEquation.Satisfied substitution (P e)
  principal : ∀ η : ι → Nat → ScopedTerm σ ι,
    (∀ e, ScopedEquation.Satisfied η (P e)) →
    ∃ μ : ι → Nat → ScopedTerm σ ι,
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

end TranscendentalSyntax.SourceStellar
