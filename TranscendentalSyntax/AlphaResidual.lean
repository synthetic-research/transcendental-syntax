import TranscendentalSyntax.VariableRenaming

/-!
# Study 21 — Mutual instances are alpha-renamings on residual support

The previously established mutual-instance quotient is not merely an
arbitrary quotient by term substitution. In a free first-order term
algebra, a pair of substitutions taking a finite residual list to
another and back cannot introduce constructors on any variable
actually occurring in either list. On those finite supports both
factors map variables to variables and are inverse.

This is an alpha-renaming statement on *observed variable support*.
It does not assert the chosen substitutions are global permutations
of every unused Nat variable.
-/

namespace TranscendentalSyntax
namespace AlphaResidual

open ResidualListTransport ResidualInstanceQuotient
open UnificationObstructions VariableRenaming

variable {Symbol : Type}

/-- A variable occurs in a surviving address at a concrete indexed port. -/
def OccursIn (x : Nat) (rs : List (Port × Ray Symbol)) : Prop :=
  ∃ item ∈ rs, Occurs x item.2.address

private theorem map_fixed_of_mem {α : Type} (f : α → α)
    (rs : List α) (hfixed : rs.map f = rs)
    (item : α) (hmem : item ∈ rs) : f item = item := by
  induction rs with
  | nil =>
      cases hmem
  | cons hd tl ih =>
      have hh : f hd :: tl.map f = hd :: tl := by
        simpa only [List.map_cons] using hfixed
      have heq : f hd = hd := by
        injection hh with heq _
        exact heq
      have htl : tl.map f = tl := by
        injection hh with _ htl
        exact htl
      rcases List.mem_cons.mp hmem with hitem | hitem
      · subst item
        exact heq
      · exact ih htl hitem

/-- If the composition of two substitutions fixes a whole indexed
    residual list, their action is inverse and variable-only at every
    variable that actually appears in an address of the list. -/
theorem variable_image_of_fixed_list
    (θ ψ : Nat → Term Symbol)
    (rs : List (Port × Ray Symbol)) (x : Nat)
    (hfixed : instantiateList ψ (instantiateList θ rs) = rs)
    (hx : OccursIn x rs) :
    ∃ y, θ x = .var y ∧ ψ y = .var x := by
  obtain ⟨item, hitem, hxitem⟩ := hx
  have hmap :
      rs.map (fun pr =>
        (pr.1, instantiateRay ψ (instantiateRay θ pr.2))) = rs := by
    simpa [instantiateList, List.map_map] using hfixed
  have hpr :=
    map_fixed_of_mem
      (fun pr : Port × Ray Symbol =>
        (pr.1, instantiateRay ψ (instantiateRay θ pr.2)))
      rs hmap item hitem
  have haddr :
      Term.subst ψ (Term.subst θ item.2.address) =
        item.2.address := by
    have h := congrArg
      (fun pr : Port × Ray Symbol => pr.2.address) hpr
    simpa [instantiateRay] using h
  exact variable_image_of_fixed_term θ ψ item.2.address
    x hxitem haddr

/-- An alpha-renaming witness for two ordered indexed residuals:
    the complete lists are instances in both directions, and the
    substitution factors act as inverse variable renamings on each
    respective observed variable support. -/
def AlphaEquivalent
    (a b : List (Port × Ray Symbol)) : Prop :=
  ∃ θ ψ : Nat → Term Symbol,
    b = instantiateList θ a ∧
    a = instantiateList ψ b ∧
    (∀ x, OccursIn x a →
      ∃ y, θ x = .var y ∧ ψ y = .var x) ∧
    (∀ y, OccursIn y b →
      ∃ x, ψ y = .var x ∧ θ x = .var y)

/-- Mutual instantiation forces the stronger support-renaming
    property, without requiring a separate hypothesis about the
    substitutions' syntax. -/
theorem mutual_implies_alpha
    (a b : List (Port × Ray Symbol))
    (h : MutualInstances a b) :
    AlphaEquivalent a b := by
  obtain ⟨θ, ψ, hab, hba⟩ := h
  have hfixA : instantiateList ψ (instantiateList θ a) = a := by
    rw [← hab]
    exact hba.symm
  have hfixB : instantiateList θ (instantiateList ψ b) = b := by
    rw [← hba]
    exact hab.symm
  refine ⟨θ, ψ, hab, hba, ?_, ?_⟩
  · intro x hx
    exact variable_image_of_fixed_list θ ψ a x hfixA hx
  · intro y hy
    exact variable_image_of_fixed_list ψ θ b y hfixB hy

theorem alpha_implies_mutual
    (a b : List (Port × Ray Symbol))
    (h : AlphaEquivalent a b) :
    MutualInstances a b := by
  obtain ⟨θ, ψ, hab, hba, _, _⟩ := h
  exact ⟨θ, ψ, hab, hba⟩

theorem alpha_iff_mutual
    (a b : List (Port × Ray Symbol)) :
    AlphaEquivalent a b ↔ MutualInstances a b :=
  ⟨alpha_implies_mutual a b, mutual_implies_alpha a b⟩

/-- The original quotient coincides with alpha-equivalence on the
    finite variables actually present in the indexed residual lists. -/
theorem principal_residual_alpha
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (μ ν : Nat → Term Symbol)
    (hμ : FiniteUnification.Principal
      (ScopedUnification.constraints catalog d) μ)
    (hν : FiniteUnification.Principal
      (ScopedUnification.constraints catalog d) ν) :
    AlphaEquivalent
      (OccurrenceResidual.residualWith catalog d
        (fun occ x => μ (ScopedUnification.encode occ x)))
      (OccurrenceResidual.residualWith catalog d
        (fun occ x => ν (ScopedUnification.encode occ x))) := by
  apply mutual_implies_alpha
  obtain ⟨θ, ψ, hab, hba⟩ :=
    PrincipalResidualLists.principal_lists_mutual_instances
      catalog d μ ν hμ hν
  exact ⟨θ, ψ, hab, hba⟩

end AlphaResidual
end TranscendentalSyntax
