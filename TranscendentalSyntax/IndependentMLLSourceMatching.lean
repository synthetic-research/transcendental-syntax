import TranscendentalSyntax.IndependentMLLSourceBridge
import TranscendentalSyntax.Duality
import TranscendentalSyntax.ScopedReification

/-!
# Computational c-ray matching and occurrence scope (Track C2)

A source-level matching calibration, not execution adequacy.

The Eng--Seiller source Dual predicate independently freshens the two
ray variables before first-order unification. This module checks that
the literal +c(p_v(X)) and -c(p_v(X)) rays produced by the independent
MLL bridge satisfy that predicate, by constructing an explicit joint
substitution (odd variable 1 goes to even variable 0).

The source root variable X is not a global shared mathematical variable
between different stellar star occurrences. The ScopedTerm and ScopeCode
lemmas record that distinction separately. No diagram, fusion, or MGU
admissibility theorem is asserted here.
-/

namespace TranscendentalSyntax.IndependentMLL

/-- Select both signed rays of the *computational c family*, and no
other colour. This is intentionally independent of the testing
constellation's t colour. -/
def computationalSelected (_pol : Bool) (symbol : Nat) : Prop :=
  symbol = 0

/-- The same conclusion's computational root rays have the required
source Dual witness, with independently freshened variables. -/
theorem matching_root_dual {n : Nat} (v : Fin n) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
  refine ⟨(fun x => if x = 1 then
      (SourceStellar.Term.var 0 : SourceStellar.Term computationalSignature)
      else .var x), ?_⟩
  rfl

/-- The source is not allowed to conflate X of two different star
occurrences merely because each template uses local variable 0. -/
theorem independent_template_variables {m : Nat}
    (left right : Fin m) (h : left ≠ right) :
    (SourceStellar.ScopedTerm.var left 0 :
      SourceStellar.ScopedTerm computationalSignature (Fin m)) ≠
    SourceStellar.ScopedTerm.var right 0 :=
  SourceStellar.ScopedTerm.variables_disjoint h

/-- The existing arithmetic source-code injection gives two distinct
global names to the *same* local variable under different occurrences.
This is about source variable allocation, not equality of ray values. -/
theorem distinct_reified_variable_names {m : Nat}
    (left right : Fin m) (h : left ≠ right) :
    (SourceStellar.ScopeCode.forFin m).encode left 0 ≠
      (SourceStellar.ScopeCode.forFin m).encode right 0 := by
  intro heq
  exact h ((SourceStellar.ScopeCode.forFin m).injective heq).1

end TranscendentalSyntax.IndependentMLL
