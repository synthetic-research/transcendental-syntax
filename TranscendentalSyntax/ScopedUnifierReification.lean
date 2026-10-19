import TranscendentalSyntax.ScopedPrefixFusionDual

/-!
# Faithful reification of occurrence-scoped unifiers

A source diagram's variables are indexed by (vertex occurrence, name).
Source rays use Nat variables. The ScopeCode map is injective, not
assumed surjective. Build an actual source substitution from any
scoped substitution by choosing the unique preimage of each encoded
variable; variables outside the code image are left unchanged.

This proves that applying a scoped substitution then reifying is
literally the same as reifying first then applying the constructed
source substitution, with no accidental cross-occurrence aliasing.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Reify an occurrence-scoped substitution into a source Nat-variable
substitution. Values at names outside the ScopeCode image are left
as the original variable. The choice of preimage is unambiguous by
ScopeCode.injective. -/
noncomputable def ScopedTerm.sourceSubstitution
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι) (n : Nat) : Term σ := by
  classical
  exact if h : ∃ v x, code.encode v x = n then
    (θ (Classical.choose h)
      (Classical.choose (Classical.choose_spec h))).toSource code
  else .var n

/-- The name of each scoped variable is mapped to exactly the
reification of its intended substituted value; no source occurrence
can be conflated with another one. -/
theorem ScopedTerm.sourceSubstitution_encoded
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι) (v : ι) (x : Nat) :
    ScopedTerm.sourceSubstitution code θ (code.encode v x) =
      (θ v x).toSource code := by
  classical
  let h : ∃ w y, code.encode w y = code.encode v x := ⟨v, x, rfl⟩
  unfold ScopedTerm.sourceSubstitution
  simp only [dite_eq_left h]
  have hxy : code.encode (Classical.choose h)
      (Classical.choose (Classical.choose_spec h)) =
      code.encode v x :=
    Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨hv, hx⟩ := code.injective hxy
  have hpair :
      (Classical.choose h, Classical.choose (Classical.choose_spec h)) =
        (v, x) := by
    apply Prod.ext
    · exact hv
    · exact hx
  exact congrArg (fun q : ι × Nat => (θ q.1 q.2).toSource code)
    hpair

/-- Substitution commutes with injection into the source term
language, for ANY scoped substitution, including internally coloured
ones. No surjectivity of ScopeCode is required. -/
theorem ScopedTerm.toSource_subst
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    (ScopedTerm.subst θ t).toSource code =
      Term.subst (ScopedTerm.sourceSubstitution code θ)
        (t.toSource code) := by
  induction t with
  | var v x =>
      exact (ScopedTerm.sourceSubstitution_encoded code θ v x).symm
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (args i)).toSource code) =
        Term.app head
          (fun i => Term.subst (ScopedTerm.sourceSubstitution code θ)
            ((args i).toSource code))
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- Reifying a common solution to an occurrence-scoped equation
produces an actual Nat-variable source unifier of that equation.
This is the missing type-level bridge for the residual-source
unifiability requirement; the actual residual source-ray *values*
must still be identified with these reified scoped terms separately. -/
theorem ScopedEquation.reified_solvable
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (q : ScopedEquation σ ι)
    (μ : ι → Nat → ScopedTerm σ ι)
    (hμ : ScopedEquation.Satisfied μ q) :
    ∃ η : Nat → Term σ,
      Term.subst η (q.lhs.toSource code) =
        Term.subst η (q.rhs.toSource code) := by
  refine ⟨ScopedTerm.sourceSubstitution code μ, ?_⟩
  rw [← ScopedTerm.toSource_subst, ← ScopedTerm.toSource_subst]
  exact congrArg (ScopedTerm.toSource code) hμ

end TranscendentalSyntax.SourceStellar
