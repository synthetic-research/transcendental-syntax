import TranscendentalSyntax.Composition.Hiding.SymmetricAcceptance
import TranscendentalSyntax.Interactions.Slots

/-!
# Scoped transport of symmetric solutions

An isomorphism has a joint variable renaming at each instance. Combine
these using the existing disjoint slots. We only need forward maps on
variable names, not a global permutation of Nat. Pullback of solutions
works in either direction by choosing witnesses for the corresponding
arrow. The same equation transports all scoped values, including unlinked
ones, and will be used for principal residuals.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol} {D E : Presentation X}

/-- A scoped value after a given substitution, at any actual port. -/
def valueWith (D : Presentation X) (μ : Nat → Term Symbol)
    (p : Family.Ports X D.family) : Item Symbol :=
  ((D.value p).rename (slot p.1.val)).subst μ

namespace Iso

/-- Choose the local joint variable renamings, not separate maps per port. -/
theorem exists_localRename (f : Iso D E) :
    ∃ r : Fin D.family.size → Nat → Nat, ∀ p : Family.Ports X D.family,
      (D.value p).rename (r p.1) =
        E.value (Family.Map.portMap X f.familyIso.forward p) := by
  have h (i : Fin D.family.size) :
      ∃ r : Nat → Nat, ∀ p : X.port (D.family.template i),
        ((X.item (D.family.template i) p).value).rename r =
          (X.item (E.family.template (f.familyIso.forward.vertex i))
            (X.portMap (f.familyIso.forward.atVertex i) p)).value := by
    obtain ⟨r, _, hr, _⟩ := X.value_alpha (f.familyIso.forward.atVertex i)
    refine ⟨r, fun p => ?_⟩
    exact Option.some.inj (congrFun hr p)
  exact ⟨fun i => Classical.choose (h i), fun p =>
    Classical.choose_spec (h p.1) p.2⟩

/-- Combine independent local maps with the instance function, using
unslot. Outside the source instance domain the choice is irrelevant. -/
def scopedRename (f : Iso D E) (r : Fin D.family.size → Nat → Nat)
    (x : Nat) : Nat :=
  match unslot x with
  | some (i, y) =>
    if hi : i < D.family.size then
      slot (f.familyIso.forward.vertex ⟨i, hi⟩).val (r ⟨i, hi⟩ y)
    else x
  | none => x

theorem scopedRename_slot (f : Iso D E) (r : Fin D.family.size → Nat → Nat)
    (i : Fin D.family.size) (x : Nat) :
    f.scopedRename r (slot i.val x) =
      slot (f.familyIso.forward.vertex i).val (r i x) := by
  simp [scopedRename, i.isLt]

/-- One global name map transports all values at their prescribed ports. -/
theorem exists_scopedRename (f : Iso D E) :
    ∃ R : Nat → Nat, ∀ p : Family.Ports X D.family,
      ((D.value p).rename (slot p.1.val)).rename R =
        (E.value (Family.Map.portMap X f.familyIso.forward p)).rename
          (slot (f.familyIso.forward.vertex p.1).val) := by
  obtain ⟨r, hr⟩ := f.exists_localRename
  refine ⟨f.scopedRename r, fun p => ?_⟩
  rw [← hr p, Item.rename_comp_alpha, Item.rename_comp_alpha]
  congr 1
  funext x
  exact f.scopedRename_slot r p.1 x

/-- Pull back a target substitution along the common scoped renaming.
The identity holds for all values, not only those in the equations. -/
theorem exists_pullback (f : Iso D E) (ν : Nat → Term Symbol) :
    ∃ μ : Nat → Term Symbol, ∀ p : Family.Ports X D.family,
      D.valueWith μ p = E.valueWith ν (Family.Map.portMap X f.familyIso.forward p) := by
  obtain ⟨R, hR⟩ := f.exists_scopedRename
  refine ⟨fun x => ν (R x), fun p => ?_⟩
  have h := congrArg (Item.subst ν) (hR p)
  change (((D.value p).rename (slot p.1.val)).rename R).subst ν =
    E.valueWith ν (Family.Map.portMap X f.familyIso.forward p) at h
  simpa only [Item.rename, Item.subst_comp, Term.subst_var, valueWith] using h

private theorem valueWith_literal (D : Presentation X) (μ : Nat → Term Symbol)
    (p : Family.Ports X D.family) (b : Literal Symbol)
    (h : D.valueWith μ p = .literal b) :
    ∃ a : Literal Symbol, D.value p = .literal a ∧
      (a.arg.rename (slot p.1.val)).subst μ = b.arg := by
  cases hv : D.value p with
  | term t =>
    simp [valueWith, hv, Item.rename, Item.subst] at h
  | literal a =>
    refine ⟨a, rfl, ?_⟩
    have he : (a.rename (slot p.1.val)).subst μ = b :=
      Item.literal.inj (show Item.literal ((a.rename (slot p.1.val)).subst μ) =
        Item.literal b from by rw [valueWith, hv] at h; exact h)
    exact congrArg Literal.arg he

/-- A target solution pulls back to a source solution, simultaneously
transporting all scoped values. -/
theorem solves_pullback (f : Iso D E) {ν : Nat → Term Symbol}
    (hν : E.Solves ν) :
    ∃ μ : Nat → Term Symbol, D.Solves μ ∧
      ∀ p : Family.Ports X D.family,
        D.valueWith μ p = E.valueWith ν (Family.Map.portMap X f.familyIso.forward p) := by
  obtain ⟨μ, hμ⟩ := f.exists_pullback ν
  refine ⟨μ, ?_, hμ⟩
  intro p q hpq
  let p' := Family.Map.portMap X f.familyIso.forward p
  let q' := Family.Map.portMap X f.familyIso.forward q
  obtain ⟨a, b, ha, hb, he⟩ := hν p' q' ((f.linked_iff p q).mp hpq)
  have hp : D.valueWith μ p = .literal ((a.rename (slot p'.1.val)).subst ν) := by
    rw [hμ p]
    change E.valueWith ν p' = _
    rw [valueWith, ha]
    rfl
  have hq : D.valueWith μ q = .literal ((b.rename (slot q'.1.val)).subst ν) := by
    rw [hμ q]
    change E.valueWith ν q' = _
    rw [valueWith, hb]
    rfl
  obtain ⟨a', ha', hea⟩ := valueWith_literal D μ p _ hp
  obtain ⟨b', hb', heb⟩ := valueWith_literal D μ q _ hq
  exact ⟨a', b', ha', hb', hea.trans (he.trans heb.symm)⟩

theorem solvable_iff (f : Iso D E) : D.Solvable ↔ E.Solvable := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨ν, hν, _⟩ := f.symm.solves_pullback hμ
    exact ⟨ν, hν⟩
  · rintro ⟨ν, hν⟩
    obtain ⟨μ, hμ, _⟩ := f.solves_pullback hν
    exact ⟨μ, hμ⟩

theorem accepted_iff (f : Iso D E) (A : Symbol → Prop) :
    D.Accepted A ↔ E.Accepted A :=
  ⟨fun h => ⟨f.nonempty_map h.nonempty, f.connected_map h.connected,
    f.selected_map h.selected, f.solvable_iff.mp h.solvable, f.complete_map h.complete⟩,
  fun h => ⟨f.symm.nonempty_map h.nonempty, f.symm.connected_map h.connected,
    f.symm.selected_map h.selected, f.solvable_iff.mpr h.solvable,
    f.symm.complete_map h.complete⟩⟩

end Iso

end Symmetric.Presentation

end TranscendentalSyntax
