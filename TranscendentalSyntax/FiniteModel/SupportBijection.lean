import TranscendentalSyntax.FiniteModel.SupportAlpha

/-!
# Study 21 — A genuine bijection of observed residual variables

SupportAlpha supplies variable-only substitutions f and g that are
inverse on the variables actually occurring in two indexed residual
lists. We show that f sends the first support *into* the second and
g sends the second support *into* the first. Their inverse equations
then give a bijection of the two finite observed supports.

This is stronger than merely having two inverse laws on arbitrary
numeric functions: the ranges are proved to be the correct supports.
No assertion is made about global permutations of unused variables.
-/

namespace TranscendentalSyntax
namespace SupportBijection

open UnificationObstructions
open ResidualListTransport AlphaResidual SupportAlpha

variable {Symbol : Type}

/-- A variable occurrence is transported by a variable-only
    substitution, even if the renaming function is not injective. -/
theorem occurs_under_renaming
    (f : Nat → Nat) (t : Term Symbol) (x : Nat)
    (hx : Occurs x t) :
    Occurs (f x) (Term.subst (fun y => .var (f y)) t) := by
  induction t with
  | var z =>
      change z = x at hx
      subst z
      rfl
  | atom _ =>
      cases hx
  | pair a b ha hb =>
      change Occurs x a ∨ Occurs x b at hx
      change Occurs (f x)
        (Term.subst (fun y => .var (f y)) a) ∨
        Occurs (f x)
          (Term.subst (fun y => .var (f y)) b)
      rcases hx with hx | hx
      · exact Or.inl (ha hx)
      · exact Or.inr (hb hx)

/-- Every observed variable stays observed at its renamed image in
    the corresponding, fully substituted indexed residual list. -/
theorem occursIn_under_renaming
    (f : Nat → Nat) (rs : List (Port × Ray Symbol))
    (x : Nat) (hx : OccursIn x rs) :
    OccursIn (f x)
      (instantiateList (fun y => .var (f y)) rs) := by
  obtain ⟨item, hitem, hocc⟩ := hx
  refine ⟨(item.1,
    instantiateRay (fun y => .var (f y)) item.2), ?_, ?_⟩
  · change (item.1, instantiateRay (fun y => .var (f y)) item.2) ∈
      rs.map (fun pr => (pr.1,
        instantiateRay (fun y => .var (f y)) pr.2))
    exact List.mem_map.mpr ⟨item,hitem,rfl⟩
  · change Occurs (f x)
      (Term.subst (fun y => .var (f y)) item.2.address)
    exact occurs_under_renaming f item.2.address x hocc

/-- The two maps witnessing support alpha-equivalence are a genuine
    pair of mutually inverse mappings *between the variable supports*,
    including preservation of membership on both sides. -/
theorem alpha_support_bijection
    (a b : List (Port × Ray Symbol))
    (h : SupportAlpha a b) :
    ∃ f g : Nat → Nat,
      b = instantiateList (fun x => .var (f x)) a ∧
      a = instantiateList (fun x => .var (g x)) b ∧
      (∀ x, OccursIn x a → OccursIn (f x) b) ∧
      (∀ y, OccursIn y b → OccursIn (g y) a) ∧
      (∀ x, OccursIn x a → g (f x) = x) ∧
      (∀ y, OccursIn y b → f (g y) = y) := by
  obtain ⟨f,g,hab,hba,hgf,hfg⟩ := h
  refine ⟨f,g,hab,hba,?_,?_,hgf,hfg⟩
  · intro x hx
    rw [hab]
    exact occursIn_under_renaming f a x hx
  · intro y hy
    rw [hba]
    exact occursIn_under_renaming g b y hy

/-- In particular the forward variable renaming is injective on
    the finite observed support of the first residual list. -/
theorem alpha_support_injective
    (a b : List (Port × Ray Symbol))
    (h : SupportAlpha a b) :
    ∃ f : Nat → Nat, ∀ x z,
      OccursIn x a → OccursIn z a →
      f x = f z → x = z := by
  obtain ⟨f,g,_,_,_,_,hgf,_⟩ :=
    alpha_support_bijection a b h
  refine ⟨f,?_⟩
  intro x z hx hz h
  calc
    x = g (f x) := (hgf x hx).symm
    _ = g (f z) := by rw [h]
    _ = z := hgf z hz

/-- Each variable in the second residual support has a preimage in
    the first one, proving support-level surjectivity as well. -/
theorem alpha_support_surjective
    (a b : List (Port × Ray Symbol))
    (h : SupportAlpha a b) :
    ∃ f : Nat → Nat, ∀ y,
      OccursIn y b → ∃ x, OccursIn x a ∧ f x = y := by
  obtain ⟨f,g,_,_,_,hga,_,hfg⟩ :=
    alpha_support_bijection a b h
  refine ⟨f,?_⟩
  intro y hy
  exact ⟨g y,hga y hy,hfg y hy⟩

end SupportBijection
end TranscendentalSyntax
