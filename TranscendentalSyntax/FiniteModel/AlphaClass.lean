import TranscendentalSyntax.FiniteModel.SupportAlpha
import TranscendentalSyntax.FiniteModel.CanonicalResidualAdequacy

/-!
# Study 21 — Canonical alpha-class for finite indexed residuals

The mutual-instance quotient from the prior study is now known to be
precisely the quotient by invertible variable renaming on the observed
finite support. We construct that alpha quotient explicitly and prove
that the executable finite unifier gives an MGU-independent member
of it.

The claim is for the finite free first-order term algebra and the
actual ordered residual list with indexed ports. It is not a claim
about unrestricted stellar execution, graph saturation, or the
multiplicity of distinct execution witnesses.
-/

namespace TranscendentalSyntax
namespace AlphaClass

open FiniteUnification ScopedUnification
open ResidualInstanceQuotient SupportAlpha
open AlphaResidual

variable {Symbol : Type}

/-- Ordered indexed residual lists are quotiented by an actual
    variable-to-variable renaming with inverse maps on the supports. -/
def alphaSetoid (Symbol : Type) :
    Setoid (List (Port × Ray Symbol)) where
  r := SupportAlpha
  iseqv := ⟨
    (fun a =>
      (support_alpha_iff_mutual a a).mpr (mutual_refl a)),
    (fun {a b} h =>
      (support_alpha_iff_mutual b a).mpr
        (mutual_symm a b ((support_alpha_iff_mutual a b).mp h))),
    (fun {a b c} hab hbc =>
      (support_alpha_iff_mutual a c).mpr
        (mutual_trans a b c
          ((support_alpha_iff_mutual a b).mp hab)
          ((support_alpha_iff_mutual b c).mp hbc)))⟩

def ResidualAlphaClass (Symbol : Type) : Type :=
  Quotient (alphaSetoid Symbol)

def alphaClassOf (rs : List (Port × Ray Symbol)) :
    ResidualAlphaClass Symbol :=
  Quotient.mk (alphaSetoid Symbol) rs

/-- Equality in this quotient means exactly that the indexed lists
    are related by mutually inverse variable renamings on their support. -/
theorem alpha_class_eq_iff (a b : List (Port × Ray Symbol)) :
    alphaClassOf a = alphaClassOf b ↔ SupportAlpha a b := by
  constructor
  · intro h
    change Quotient.mk (alphaSetoid Symbol) a =
      Quotient.mk (alphaSetoid Symbol) b at h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- The previously constructed residual quotient has exactly the
    same equality criterion as the explicit alpha-renaming quotient. -/
theorem mutual_class_eq_iff_alpha
    (a b : List (Port × Ray Symbol)) :
    classOf a = classOf b ↔ SupportAlpha a b := by
  constructor
  · intro h
    apply (support_alpha_iff_mutual a b).mpr
    change Quotient.mk (residualSetoid Symbol) a =
      Quotient.mk (residualSetoid Symbol) b at h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound
      ((support_alpha_iff_mutual a b).mp h)

/-- Any choice of principal unifier yields the same alpha-class of
    the ordered indexed residual list, with exactly the same ports. -/
theorem principal_alpha_class_invariant
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    alphaClassOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => μ (encode occ x))) =
    alphaClassOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => ν (encode occ x))) := by
  apply Quotient.sound
  exact alpha_implies_support_alpha _ _
    (principal_residual_alpha catalog d μ ν hμ hν)

/-- Fuel-free actualisation into an explicitly alpha-invariant class. -/
def actualiseAlpha [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Option (ResidualAlphaClass Symbol) :=
  match TotalExecutableUnifier.solve (constraints catalog d) with
  | .solved μ _ =>
      some (alphaClassOf
        (OccurrenceResidual.residualWith catalog d
          (fun occ x => μ (encode occ x))))
  | .impossible _ => none

/-- The concrete MGU chosen by the executable solver does not affect
    its alpha-quotiented result. -/
theorem actualiseAlpha_eq_of_principal [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ν : Nat → Term Symbol)
    (hν : Principal (constraints catalog d) ν) :
    actualiseAlpha catalog d =
      some (alphaClassOf (OccurrenceResidual.residualWith catalog d
        (fun occ x => ν (encode occ x)))) := by
  unfold actualiseAlpha
  cases hrun : TotalExecutableUnifier.solve
      (constraints catalog d) with
  | solved μ cert =>
      have hclass := principal_alpha_class_invariant
        catalog d μ ν (Derivation.principal cert) hν
      simpa only [hclass]
  | impossible refutation =>
      exact False.elim (refutation ν hν.1)

/-- On well-formed finite diagrams, the solver produces an alpha-class
    if and only if the underlying link system is jointly correct. -/
theorem actualiseAlpha_some_iff_jointlyCorrect [DecidableEq Symbol]
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    (∃ output : ResidualAlphaClass Symbol,
      actualiseAlpha catalog d = some output) ↔
      JointlyCorrect catalog d := by
  constructor
  · rintro ⟨output, houtput⟩
    unfold actualiseAlpha at houtput
    cases hrun : TotalExecutableUnifier.solve
        (constraints catalog d) with
    | solved μ cert =>
        have hs := (finite_diagram_principal_of_derivation
          catalog d hwell μ cert).1
        exact (ResidualCorrespondence.jointlyCorrect_iff_exists_solves
          catalog d).mpr ⟨_, hs⟩
    | impossible refutation =>
        simp [hrun] at houtput
  · intro hj
    obtain ⟨σ, hσ⟩ :=
      (jointlyCorrect_iff_finite_solvable catalog d hwell).mp hj
    unfold actualiseAlpha
    cases hrun : TotalExecutableUnifier.solve
        (constraints catalog d) with
    | solved μ cert =>
        exact ⟨_, rfl⟩
    | impossible refutation =>
        exact False.elim (refutation σ hσ)

end AlphaClass
end TranscendentalSyntax
