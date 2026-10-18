import TranscendentalSyntax.PrincipalResidualLists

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
    (theta psi : Nat → Term Symbol)
    (rs : List (Port × Ray Symbol)) :
    instantiateList psi (instantiateList theta rs) =
      instantiateList (fun x => Term.subst psi (theta x)) rs := by
  induction rs with
  | nil => rfl
  | cons item tail ih =>
      rcases item with ⟨port, ray⟩
      rcases ray with ⟨colour, positive, address⟩
      simp [instantiateList, instantiateRay, Term.subst_comp, ih]

/-- Mutual instantiation by two global address substitutions. -/
def MutualInstances
    (a b : List (Port × Ray Symbol)) : Prop :=
  ∃ theta psi : Nat → Term Symbol,
    b = instantiateList theta a ∧
    a = instantiateList psi b

theorem mutual_refl (a : List (Port × Ray Symbol)) :
    MutualInstances a a := by
  refine ⟨Term.var, Term.var, ?_, ?_⟩
  · exact (instantiateList_id a).symm
  · exact (instantiateList_id a).symm

theorem mutual_symm (a b : List (Port × Ray Symbol))
    (h : MutualInstances a b) : MutualInstances b a := by
  obtain ⟨theta, psi, hab, hba⟩ := h
  exact ⟨psi, theta, hba, hab⟩

theorem mutual_trans (a b c : List (Port × Ray Symbol))
    (hab : MutualInstances a b) (hbc : MutualInstances b c) :
    MutualInstances a c := by
  obtain ⟨theta, psi, h_ab, h_ba⟩ := hab
  obtain ⟨eta, zeta, h_bc, h_cb⟩ := hbc
  refine ⟨(fun x => Term.subst eta (theta x)),
    (fun x => Term.subst psi (zeta x)), ?_, ?_⟩
  · calc
      c = instantiateList eta b := h_bc
      _ = instantiateList eta (instantiateList theta a) := by rw [h_ab]
      _ = instantiateList (fun x => Term.subst eta (theta x)) a :=
        instantiateList_comp theta eta a
  · calc
      a = instantiateList psi b := h_ba
      _ = instantiateList psi (instantiateList zeta c) := by rw [h_cb]
      _ = instantiateList (fun x => Term.subst psi (zeta x)) c :=
        instantiateList_comp zeta psi c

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
    (mu nu : Nat → Term Symbol)
    (hmu : Principal (constraints catalog d) mu)
    (hnu : Principal (constraints catalog d) nu) :
    classOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => mu (encode occ x))) =
    classOf (OccurrenceResidual.residualWith catalog d
      (fun occ x => nu (encode occ x))) := by
  apply Quotient.sound
  obtain ⟨theta, psi, hnuList, hmuList⟩ :=
    principal_lists_mutual_instances catalog d mu nu hmu hnu
  exact ⟨theta, psi, hnuList, hmuList⟩

end ResidualInstanceQuotient
end TranscendentalSyntax
