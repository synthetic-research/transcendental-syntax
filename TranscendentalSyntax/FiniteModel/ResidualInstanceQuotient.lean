import TranscendentalSyntax.FiniteModel.PrincipalResidualLists

/-!
# Study 21 — Residual equivalence by mutual instantiation

Define a provable equivalence relation on concrete ordered indexed
residual lists. Two lists are equivalent if each is obtained from the
other by a single, uniform substitution of ray addresses.

The equivalence preserves the exact port sequence and its repetitions.
It is deliberately NOT defined as alpha-renaming by a variable
permutation; that stronger claim needs a separate proof.
-/

namespace TranscendentalSyntax
namespace ResidualInstanceQuotient

open FiniteUnification ScopedUnification PrincipalResidualLists
open ResidualListTransport

variable {Symbol : Type}

theorem instantiateList_id (rs : List (Port × Ray Symbol)) :
    instantiateList Term.var rs = rs := by
  induction rs with
  | nil => rfl
  | cons item tail ih =>
      rcases item with ⟨port, ray⟩
      rcases ray with ⟨colour, positive, address⟩
      simp [instantiateList, instantiateRay, Term.subst_id, ih]

theorem instantiateList_comp
    (θ ψ : Nat → Term Symbol)
    (rs : List (Port × Ray Symbol)) :
    instantiateList ψ (instantiateList θ rs) =
      instantiateList (fun x => Term.subst ψ (θ x)) rs := by
  induction rs with
  | nil => rfl
  | cons item tail ih =>
      rcases item with ⟨port, ray⟩
      rcases ray with ⟨colour, positive, address⟩
      simp [instantiateList, instantiateRay, Term.subst_comp, ih]

/-- Mutual instantiation by two global address substitutions. -/
def MutualInstances
    (a b : List (Port × Ray Symbol)) : Prop :=
  ∃ θ ψ : Nat → Term Symbol,
    b = instantiateList θ a ∧
    a = instantiateList ψ b

theorem mutual_refl (a : List (Port × Ray Symbol)) :
    MutualInstances a a := by
  refine ⟨Term.var, Term.var, ?_, ?_⟩
  · exact (instantiateList_id a).symm
  · exact (instantiateList_id a).symm

theorem mutual_symm (a b : List (Port × Ray Symbol))
    (h : MutualInstances a b) : MutualInstances b a := by
  obtain ⟨θ, ψ, hab, hba⟩ := h
  exact ⟨ψ, θ, hba, hab⟩

theorem mutual_trans (a b c : List (Port × Ray Symbol))
    (hab : MutualInstances a b) (hbc : MutualInstances b c) :
    MutualInstances a c := by
  obtain ⟨θ, ψ, h_ab, h_ba⟩ := hab
  obtain ⟨η, ζ, h_bc, h_cb⟩ := hbc
  refine ⟨(fun x => Term.subst η (θ x)),
    (fun x => Term.subst ψ (ζ x)), ?_, ?_⟩
  · calc
      c = instantiateList η b := h_bc
      _ = instantiateList η (instantiateList θ a) := by rw [h_ab]
      _ = instantiateList (fun x => Term.subst η (θ x)) a :=
        instantiateList_comp θ η a
  · calc
      a = instantiateList ψ b := h_ba
      _ = instantiateList ψ (instantiateList ζ c) := by rw [h_cb]
      _ = instantiateList (fun x => Term.subst ψ (ζ x)) c :=
        instantiateList_comp ζ ψ c

/-- The mathematically justified quotient of ordered indexed residuals.
    It retains port provenance; only address substitution is quotiented. -/
def residualSetoid (Symbol : Type) :
    Setoid (List (Port × Ray Symbol)) where
  r := MutualInstances
  iseqv := ⟨(fun a => mutual_refl a),
    (fun {a b} h => mutual_symm a b h),
    (fun {a b c} hab hbc => mutual_trans a b c hab hbc)⟩

def ResidualClass (Symbol : Type) : Type :=
  Quotient (residualSetoid Symbol)

def classOf (rs : List (Port × Ray Symbol)) : ResidualClass Symbol :=
  Quotient.mk (residualSetoid Symbol) rs

/-- Every principal unifier represents the same abstract residual
    class, independently of its variable-choice or elimination order. -/
theorem principal_class_invariant
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : Principal (constraints catalog d) μ)
    (hν : Principal (constraints catalog d) ν) :
    classOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => μ (encode occ x))) =
    classOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => ν (encode occ x))) := by
  apply Quotient.sound
  obtain ⟨θ, ψ, hνList, hμList⟩ :=
    principal_lists_mutual_instances catalog d μ ν hμ hν
  exact ⟨θ, ψ, hνList, hμList⟩

end ResidualInstanceQuotient
end TranscendentalSyntax
