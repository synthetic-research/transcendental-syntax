import TranscendentalSyntax.Execution.Boundary
import TranscendentalSyntax.Interactions.PortTuple

/-!
# Principal residuals along the boundary map

The ordinary clause variant theorem permits arbitrary permutations of the
resolvent. Here the correspondence is fixed by the interaction arrow.
We first obtain two global factor substitutions, then extract variable
renamings from their cancellation on each residual item. The renamings
are mutually inverse on the variables occurring in the residuals, not
asserted to be permutations of all Nat. No choice of a canonical MGU or
of a coherent global extension of these renamings is required.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}
variable {δ δ' : Interaction ι}
variable (P : ι → Clause Symbol)

/-- The principal residual item at a specified boundary occurrence, with
the chosen substitution as an argument. Option follows the existing
item lookup; membership in the boundary ensures that the item exists. -/
def boundaryValueWith (μ : Nat → Term Symbol) (o : Boundary P δ) :
    Option (Item Symbol) :=
  (δ.item P o.val).map fun x => (x.rename (slot o.val.inst)).subst μ

/-- The boundary lookup is total on its declared port set. -/
theorem boundaryValueWith_exists (μ : Nat → Term Symbol) (o : Boundary P δ) :
    ∃ i, boundaryValueWith P μ o = some i := by
  obtain ⟨x, hx⟩ := mem_occurrences_iff.mp (mem_unlinked.mp o.property).1
  exact ⟨(x.rename (slot o.val.inst)).subst μ, by simp [boundaryValueWith, hx]⟩

namespace FiniteIso

/-- A single substitution factors the residual along this particular
boundary bijection, by principality and transport of solutions. -/
theorem boundaryValueWith_factor (f : FiniteIso δ δ')
    {μ μ' : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hμ' : Solves (δ'.equations P) μ') :
    ∃ θ : Nat → Term Symbol, ∀ o : Boundary P δ,
      boundaryValueWith P μ' (f.boundaryMap P o) =
        (boundaryValueWith P μ o).map (Item.subst θ) := by
  obtain ⟨θ, hθ⟩ := hμ.2 _ (f.toIso.solves_rename P hμ')
  refine ⟨θ, fun o => ?_⟩
  unfold boundaryValueWith
  rw [f.boundaryMap_item P o, f.boundaryMap_val P o]
  cases δ.item P o.val with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Option.some.injEq, Item.rename, Item.subst_comp,
        Term.subst_var, Occurrence.relabel_inst]
      congr 1
      funext v
      simpa only [renameSlots_slot] using hθ (slot o.val.inst v)

/-- Principal residuals are mutual instances with the positions prescribed
by the boundary map, with one global substitution in each direction. -/
theorem boundaryValueWith_mutual (f : FiniteIso δ δ')
    {μ μ' : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hμ' : Principal (δ'.equations P) μ') :
    ∃ θ τ : Nat → Term Symbol, ∀ o : Boundary P δ,
      boundaryValueWith P μ' (f.boundaryMap P o) =
        (boundaryValueWith P μ o).map (Item.subst θ) ∧
      boundaryValueWith P μ o =
        (boundaryValueWith P μ' (f.boundaryMap P o)).map (Item.subst τ) := by
  obtain ⟨θ, hθ⟩ := f.boundaryValueWith_factor P hμ hμ'.1
  obtain ⟨τ, hτ⟩ := f.symm.boundaryValueWith_factor P hμ' hμ.1
  refine ⟨θ, τ, fun o => ⟨hθ o, ?_⟩⟩
  have h := hτ (f.boundaryMap P o)
  rw [f.boundaryMap_symm_apply P o] at h
  exact h

/-- Pointwise residual equivariance, with joint variable renamings rather
than arbitrary factor substitutions. Both maps are chosen once for the
whole residual, not separately at each occurrence. -/
theorem boundaryValueWith_rename (f : FiniteIso δ δ')
    {μ μ' : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hμ' : Principal (δ'.equations P) μ') :
    ∃ r s : Nat → Nat, ∀ o : Boundary P δ,
      boundaryValueWith P μ' (f.boundaryMap P o) =
        (boundaryValueWith P μ o).map (Item.rename r) ∧
      boundaryValueWith P μ o =
        (boundaryValueWith P μ' (f.boundaryMap P o)).map (Item.rename s) := by
  obtain ⟨θ, τ, h⟩ := f.boundaryValueWith_mutual P hμ hμ'
  exact PortTuple.rename_of_mutual_subst h

/-- Principal residual tuples are jointly alpha-equivalent after pulling
the target tuple back along the specified boundary map. -/
theorem boundaryValueWith_alpha (f : FiniteIso δ δ')
    {μ μ' : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hμ' : Principal (δ'.equations P) μ') :
    PortTuple.Alpha (boundaryValueWith P μ)
      (fun o => boundaryValueWith P μ' (f.boundaryMap P o)) := by
  obtain ⟨r, s, h⟩ := f.boundaryValueWith_rename P hμ hμ'
  refine ⟨r, s, ?_, ?_⟩
  · funext o
    exact (h o).1.symm
  · funext o
    exact (h o).2.symm

end FiniteIso

end Interaction

end TranscendentalSyntax
