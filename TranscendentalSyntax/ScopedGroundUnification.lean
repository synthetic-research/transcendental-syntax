import TranscendentalSyntax.ScopedElementaryUnification

/-!
# Ground and mixed ground/variable singleton MGUs

Originally Study 54.

For arbitrary source signatures, including function symbols of
arbitrary finite arity, a term with NO scoped variables is invariant
under every substitution. This gives a complete mathematical
classification of solvable GROUND/ground and VARIABLE/ground equations,
without restricting the signature to nullary symbols.

The theorem concerns fully coloured recursive scoped syntax and its
actual principal-unifier factorization condition, not the finite
binary address model.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

/-- Groundness is recursive through every argument of arbitrary-arity
plain or signed source constructors. -/
def ScopedTerm.Ground : ScopedTerm σ V → Prop
  | .var _ _ => False
  | .app head args => ∀ i : Fin head.arity, Ground (args i)

/-- Any ground scoped term is invariant under ALL substitutions. -/
theorem ScopedTerm.subst_ground
    (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V)
    (ht : ScopedTerm.Ground t) :
    ScopedTerm.subst θ t = t := by
  induction t with
  | var v x =>
      exact False.elim ht
  | app head args ih =>
      change ∀ i, ScopedTerm.Ground (args i) at ht
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst θ (args i)) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i (ht i)

/-- Groundness eliminates every possible occurs-check dependency,
even for recursively nested signed colours. -/
theorem ScopedTerm.ground_absent
    (v : V) (x : Nat)
    (t : ScopedTerm σ V)
    (ht : ScopedTerm.Ground t) :
    ScopedTerm.Absent v x t := by
  induction t with
  | var w y =>
      exact False.elim ht
  | app head args ih =>
      change ∀ i, ScopedTerm.Ground (args i) at ht
      rintro ⟨i, hi⟩
      exact ih i (ht i) hi

/-- A solvable equation between TWO ground source terms must already
be literally equal. Thus identity substitution is principal for
every such solvable equation, independently of signature arity. -/
noncomputable def ScopedEquation.principalGroundGround
    (lhs rhs : ScopedTerm σ V)
    (hl : ScopedTerm.Ground lhs)
    (hr : ScopedTerm.Ground rhs)
    (hs : ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ
        (⟨lhs, rhs⟩ : ScopedEquation σ V)) :
    ScopedEquation.PrincipalUnifier
      (⟨lhs, rhs⟩ : ScopedEquation σ V) := by
  classical
  let θ := Classical.choose hs
  have hθ : ScopedEquation.Satisfied θ
      (⟨lhs, rhs⟩ : ScopedEquation σ V) := Classical.choose_spec hs
  have he : lhs = rhs := by
    calc
      lhs = ScopedTerm.subst θ lhs :=
        (ScopedTerm.subst_ground θ lhs hl).symm
      _ = ScopedTerm.subst θ rhs := hθ
      _ = rhs := ScopedTerm.subst_ground θ rhs hr
  cases he
  exact ScopedEquation.principalReflexive lhs

/-- A scoped variable can be assigned an arbitrary GROUND term of
any finite nesting depth without an occurs check; the groundness
theorem proves the required absence and the solver is principal. -/
noncomputable def ScopedEquation.principalVarGround
    (v : V) (x : Nat) (rhs : ScopedTerm σ V)
    (hg : ScopedTerm.Ground rhs) :
    ScopedEquation.PrincipalUnifier
      (⟨.var v x, rhs⟩ : ScopedEquation σ V) :=
  ScopedEquation.principalVarEquation v x rhs
    (ScopedTerm.ground_absent v x rhs hg)

/-- The symmetric variable equation is equally principal. -/
noncomputable def ScopedEquation.principalGroundVar
    (v : V) (x : Nat) (lhs : ScopedTerm σ V)
    (hg : ScopedTerm.Ground lhs) :
    ScopedEquation.PrincipalUnifier
      (⟨lhs, .var v x⟩ : ScopedEquation σ V) :=
  (ScopedEquation.principalVarGround v x lhs hg).swap

end TranscendentalSyntax.SourceStellar
