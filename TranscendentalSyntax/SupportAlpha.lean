import TranscendentalSyntax.AlphaResidual

/-!
# Study 21 — Explicit variable maps for alpha-equivalent residuals

The support-level substitutions proved in AlphaResidual can be
converted to genuine variable-to-variable maps f and g. Their maps
are inverses on the sets of variables actually occurring in the two
indexed residual lists, and the complete ordered residual lists
are related by pure variable renaming.

This does not assert a globally fixed permutation of unused natural-
number indices; only the relevant finite support is constrained.
-/

namespace TranscendentalSyntax
namespace SupportAlpha

open UnificationObstructions
open ResidualListTransport AlphaResidual

variable {Symbol : Type}

/-- Read the variable image of a substitution, using the identity on
    variables outside the support where an image is not a variable. -/
def variablePart (θ : Nat → Term Symbol) (x : Nat) : Nat :=
  match θ x with
  | .var y => y
  | _ => x

theorem variablePart_of_var (θ : Nat → Term Symbol)
    (x y : Nat) (h : θ x = .var y) :
    variablePart θ x = y := by
  simp [variablePart, h]

/-- Two substitutions agreeing on all variables that occur in a term
    have equal substituted outputs for that term. -/
theorem subst_congr_on_occurrences
    (θ κ : Nat → Term Symbol) (t : Term Symbol) :
    (∀ x, Occurs x t → θ x = κ x) →
    Term.subst θ t = Term.subst κ t := by
  induction t with
  | var x =>
      intro h
      exact h x (by rfl)
  | atom a =>
      intro h
      rfl
  | pair a b ha hb =>
      intro h
      simp only [Term.subst_pair]
      exact congrArg₂ Term.pair
        (ha (fun x hx => h x (Or.inl hx)))
        (hb (fun x hx => h x (Or.inr hx)))

/-- Agreement on the variable support of an ordered residual list
    gives equal lists under whole-list substitution. -/
theorem instantiateList_congr_on_support
    (θ κ : Nat → Term Symbol)
    (rs : List (Port × Ray Symbol)) :
    (∀ x, OccursIn x rs → θ x = κ x) →
      instantiateList θ rs = instantiateList κ rs := by
  induction rs with
  | nil =>
      intro _
      rfl
  | cons item rest ih =>
      intro h
      have hhead : Term.subst θ item.2.address =
          Term.subst κ item.2.address := by
        apply subst_congr_on_occurrences θ κ item.2.address
        intro x hx
        exact h x ⟨item, by simp, hx⟩
      have hrest : instantiateList θ rest =
          instantiateList κ rest := by
        apply ih
        intro x hx
        obtain ⟨pr, hmem, hocc⟩ := hx
        exact h x ⟨pr, by simp [hmem], hocc⟩
      cases item with
      | mk port ray =>
          cases ray with
          | mk colour positive address =>
              simpa [instantiateList, instantiateRay] using
                congrArg₂ List.cons
                  (show (port,
                    { colour := colour, positive := positive,
                      address := Term.subst θ address } : Port × Ray Symbol) =
                    (port,
                    { colour := colour, positive := positive,
                      address := Term.subst κ address } : Port × Ray Symbol)
                   from by simp only [hhead])
                  hrest

/-- If θ is variable-valued on the support, its action on the whole
    indexed list is exactly the action of its extracted variable map. -/
theorem instantiateList_as_renaming
    (θ : Nat → Term Symbol) (rs : List (Port × Ray Symbol))
    (h : ∀ x, OccursIn x rs → ∃ y, θ x = .var y) :
    instantiateList θ rs =
      instantiateList (fun x => .var (variablePart θ x)) rs := by
  apply instantiateList_congr_on_support
  intro x hx
  obtain ⟨y,hy⟩ := h x hx
  simpa [variablePart,hy]

/-- Explicit alpha-equivalence uses only variable-to-variable
    substitutions, with inverse variable maps on the observed
    supports of both lists. -/
def SupportAlpha
    (a b : List (Port × Ray Symbol)) : Prop :=
  ∃ f g : Nat → Nat,
    b = instantiateList (fun x => .var (f x)) a ∧
    a = instantiateList (fun x => .var (g x)) b ∧
    (∀ x, OccursIn x a → g (f x) = x) ∧
    (∀ y, OccursIn y b → f (g y) = y)

/-- Every mutual-instantiation equivalence between residual lists
    can be witnessed by pure variable renamings that are inverse
    on their respective observed variable supports. -/
theorem alpha_implies_support_alpha
    (a b : List (Port × Ray Symbol))
    (h : AlphaEquivalent a b) :
    SupportAlpha a b := by
  obtain ⟨θ, ψ, hab, hba, hforward, hbackward⟩ := h
  let f : Nat → Nat := variablePart θ
  let g : Nat → Nat := variablePart ψ
  have hθ : ∀ x, OccursIn x a →
      θ x = .var (f x) := by
    intro x hx
    obtain ⟨y,hy,_⟩ := hforward x hx
    simpa [f,variablePart,hy]
  have hψ : ∀ y, OccursIn y b →
      ψ y = .var (g y) := by
    intro y hy
    obtain ⟨x,hx,_⟩ := hbackward y hy
    simpa [g,variablePart,hx]
  have hrenameA :=
    instantiateList_congr_on_support θ (fun x => .var (f x)) a hθ
  have hrenameB :=
    instantiateList_congr_on_support ψ (fun x => .var (g x)) b hψ
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · calc
      b = instantiateList θ a := hab
      _ = instantiateList (fun x => .var (f x)) a := hrenameA
  · calc
      a = instantiateList ψ b := hba
      _ = instantiateList (fun x => .var (g x)) b := hrenameB
  · intro x hx
    obtain ⟨y,hxy,hyx⟩ := hforward x hx
    have hf : f x = y := variablePart_of_var θ x y hxy
    have hg : g y = x := variablePart_of_var ψ y x hyx
    rw [hf,hg]
  · intro y hy
    obtain ⟨x,hyx,hxy⟩ := hbackward y hy
    have hg : g y = x := variablePart_of_var ψ y x hyx
    have hf : f x = y := variablePart_of_var θ x y hxy
    rw [hg,hf]

theorem support_alpha_implies_mutual
    (a b : List (Port × Ray Symbol))
    (h : SupportAlpha a b) :
    ResidualInstanceQuotient.MutualInstances a b := by
  obtain ⟨f,g,hab,hba,_,_⟩ := h
  exact ⟨(fun x => .var (f x)), (fun x => .var (g x)),
    hab, hba⟩

/-- For indexed free-term residuals, mutual instantiation is
    equivalent to bijective renaming on each list's finite support. -/
theorem support_alpha_iff_mutual
    (a b : List (Port × Ray Symbol)) :
    SupportAlpha a b ↔
      ResidualInstanceQuotient.MutualInstances a b := by
  constructor
  · exact support_alpha_implies_mutual a b
  · intro h
    exact alpha_implies_support_alpha a b
      (AlphaResidual.mutual_implies_alpha a b h)

end SupportAlpha
end TranscendentalSyntax
