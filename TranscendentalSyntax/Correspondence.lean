import TranscendentalSyntax.ScopedUnifierReification
import TranscendentalSyntax.ScopedGroundUnification
import TranscendentalSyntax.FiniteModel.TotalExecutableResults

/-!
# Study 55 — explicit permitted Correspondence bridge and arity-respecting compilation into the certified binary term algebra

The finite model's total unifier accepts a binary free term algebra,
not Eng–Seiller's arbitrary-arity scoped first-order terms. We
compile each application to a tagged head and an exact-length list of
encoded children, using a DISTINCT terminator atom. Distinct source
colours/polarities are retained in the tag.

The variable encoder is any injective ScopeCode, including the existing
collision-free ScopeCode.forFin for actual diagram occurrence scopes.
We prove that arbitrary scoped substitutions commute with compilation.
This is a necessary but not sufficient condition for importing a
binary principal unifier: closure of binary outputs under the grammar
and transport of arbitrary factor substitutions still need proof.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

abbrev BinarySyntax (σ : Signature) :=
  TranscendentalSyntax.Term (Option (Head σ))

/-- An encoded argument list is represented as a right-associated
binary spine, terminated by a tag DISTINCT from every source head. -/
def ScopedTerm.encodeBinaryArgs (xs : List (BinarySyntax σ)) :
    BinarySyntax σ :=
  xs.foldr TranscendentalSyntax.Term.pair
    (TranscendentalSyntax.Term.atom none)

/-- Exact source-head tagging plus an arity-length list of encoded
children. This retains all signed-head polarity, arbitrary arity,
ordered arguments and repeated occurrences. -/
def ScopedTerm.encodeBinary (code : ScopeCode V) :
    ScopedTerm σ V → BinarySyntax σ
  | .var v x => .var (code.encode v x)
  | .app head args =>
      .pair (.atom (some head))
        (encodeBinaryArgs (List.ofFn
          (fun i : Fin head.arity => encodeBinary code (args i))))

/-- Binary substitution respects the right-associated encoded
argument spine, without assuming the substitution preserves the
source grammar. This is an unconditional algebraic statement. -/
theorem ScopedTerm.binarySubst_encodeArgs
    (ρ : Nat → BinarySyntax σ)
    (xs : List (BinarySyntax σ)) :
    TranscendentalSyntax.Term.subst ρ (encodeBinaryArgs xs) =
      encodeBinaryArgs (xs.map (TranscendentalSyntax.Term.subst ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.subst ρ x)
        (TranscendentalSyntax.Term.subst ρ (encodeBinaryArgs xs)) =
        TranscendentalSyntax.Term.pair
          (TranscendentalSyntax.Term.subst ρ x)
          (encodeBinaryArgs
            (xs.map (TranscendentalSyntax.Term.subst ρ)))
      rw [ih]

/-- Lift an arbitrary scoped substitution to binary terms on the
encoded variables, leaving foreign binary variable IDs unchanged.
Classical choice is only used to invert the injective code on its
image; this is NOT an MGU assumption. -/
noncomputable def ScopedTerm.encodeBinarySubstitution
    (code : ScopeCode V)
    (θ : V → Nat → ScopedTerm σ V) :
    Nat → BinarySyntax σ := by
  classical
  exact fun z =>
    if h : ∃ pair : V × Nat, code.encode pair.1 pair.2 = z then
      encodeBinary code (θ (Classical.choose h).1
        (Classical.choose h).2)
    else .var z

end TranscendentalSyntax.SourceStellar
