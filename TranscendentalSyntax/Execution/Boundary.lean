import TranscendentalSyntax.Execution.FiniteIsomorphism
import TranscendentalSyntax.Execution.Invariance

/-!
# Boundary of a finite-domain interaction arrow

Use occurrences themselves rather than their positions in a chosen enumeration
of the residual. The existing unlinked list is a duplicate-free enumeration.
The map on these occurrences is independent of the chosen total representative
of a finite arrow. This is the port functor of ordinary accepted interactions;
it is not yet an equivariant principal-residual tuple or symmetric hiding.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- The finite boundary: precisely the unlinked occurrences, including term
occurrences. The list `δ.unlinked P` enumerates it without repetitions. -/
abbrev Boundary (P : ι → Clause Symbol) (δ : Interaction ι) :=
  {o : Occurrence // o ∈ δ.unlinked P}

namespace FiniteIso

variable {δ δ' δ'' : Interaction ι}
variable (P : ι → Clause Symbol)

/-- Transport a boundary occurrence using only the finite forward map. -/
def boundaryMap (f : FiniteIso δ δ') (o : Boundary P δ) : Boundary P δ' :=
  ⟨⟨(f.toFun ⟨o.val.inst, inst_lt_of_mem_unlinked o.property⟩).val, o.val.pos⟩, by
    have ho := inst_lt_of_mem_unlinked o.property
    change (⟨(f.toFun ⟨o.val.inst, ho⟩).val, o.val.pos⟩ : Occurrence) ∈ δ'.unlinked P
    rw [f.toIso_spec ⟨o.val.inst, ho⟩]
    exact (f.toIso.relabel_mem_unlinked_iff P ho).mpr o.property⟩

/-- Comparison with the existing occurrence relabelling. -/
theorem boundaryMap_val (f : FiniteIso δ δ') (o : Boundary P δ) :
    (f.boundaryMap P o).val = o.val.relabel f.toIso.toFun := by
  change (⟨(f.toFun ⟨o.val.inst, inst_lt_of_mem_unlinked o.property⟩).val,
    o.val.pos⟩ : Occurrence) = _
  rw [f.toIso_spec]
  cases o.val
  rfl

/-- The original item is unchanged, before renaming instance variables or
applying a principal unifier. -/
theorem boundaryMap_item (f : FiniteIso δ δ') (o : Boundary P δ) :
    δ'.item P (f.boundaryMap P o).val = δ.item P o.val := by
  rw [f.boundaryMap_val P o]
  exact f.toIso.item_relabel P (inst_lt_of_mem_unlinked o.property)

theorem boundaryMap_refl (o : Boundary P δ) :
    (refl δ).boundaryMap P o = o := by
  apply Subtype.ext
  change (⟨o.val.inst, o.val.pos⟩ : Occurrence) = o.val
  cases o.val
  rfl

theorem boundaryMap_trans (f : FiniteIso δ δ') (g : FiniteIso δ' δ'')
    (o : Boundary P δ) :
    (f.trans g).boundaryMap P o = g.boundaryMap P (f.boundaryMap P o) := by
  apply Subtype.ext
  rfl

theorem boundaryMap_symm_apply (f : FiniteIso δ δ') (o : Boundary P δ) :
    f.symm.boundaryMap P (f.boundaryMap P o) = o := by
  rw [← boundaryMap_trans, trans_symm, boundaryMap_refl]

theorem boundaryMap_apply_symm (f : FiniteIso δ δ') (o : Boundary P δ') :
    f.boundaryMap P (f.symm.boundaryMap P o) = o := by
  rw [← boundaryMap_trans, symm_trans, boundaryMap_refl]

/-- The boundary transport is a bijection, including when the boundary is empty. -/
theorem boundaryMap_bijective (f : FiniteIso δ δ') :
    (∀ a b : Boundary P δ, f.boundaryMap P a = f.boundaryMap P b → a = b) ∧
      ∀ b : Boundary P δ', ∃ a : Boundary P δ, f.boundaryMap P a = b := by
  constructor
  · intro a b h
    rw [← f.boundaryMap_symm_apply P a, ← f.boundaryMap_symm_apply P b, h]
  · intro b
    exact ⟨f.symm.boundaryMap P b, f.boundaryMap_apply_symm P b⟩

/-- Agreement at one boundary occurrence determines the whole arrow from
an admissible ordinary interaction. This implies faithfulness when its
boundary is nonempty, and freeness of its automorphism action there. -/
theorem eq_of_boundaryMap_apply_eq {A : Symbol → Prop} (hδ : δ.Admissible P A)
    {f g : FiniteIso δ δ'} (o : Boundary P δ)
    (h : f.boundaryMap P o = g.boundaryMap P o) : f = g := by
  apply eq_of_apply_eq hδ ⟨o.val.inst, inst_lt_of_mem_unlinked o.property⟩
  apply Fin.ext
  exact congrArg (fun z : Boundary P δ' => z.val.inst) h

/-- The connected-component relation of the accepted presentation groupoid
is exactly equality in the existing execution quotient. -/
theorem nonempty_iff_execution_eq {A : Symbol → Prop} {c : Completion}
    (h : δ.Accepted P A c) (h' : δ'.Accepted P A c) :
    Nonempty (FiniteIso δ δ') ↔ Execution.mk P A c δ h = Execution.mk P A c δ' h' :=
  nonempty_iff.trans (Execution.mk_eq_mk_iff h h').symm

end FiniteIso

end Interaction

end TranscendentalSyntax
