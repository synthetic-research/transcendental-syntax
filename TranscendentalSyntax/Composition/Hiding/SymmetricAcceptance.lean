import TranscendentalSyntax.Composition.Hiding.SymmetricPresentations
import TranscendentalSyntax.Composition.Hiding.SymmetricEligibility

/-!
# Acceptance of symmetric presentations

The definitions do not use ordinary execution, expansion or an enumeration
of links. Each instance renames its variables apart using the existing
slot function. Labels decide eligibility; values determine solvability.
Connectivity is defined by paths in the instance graph. A matching already
ensures distinct endpoints and at most one partner per occurrence.

This module defines acceptance independently. The structural transport
lemmas below do not yet prove invariance of principal unifiers or
solvability under independent local value renamings.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}

/-- A label at an actual occurrence, with its own independent scope. -/
def label (D : Presentation X) (p : Family.Ports X D.family) : Item Symbol :=
  (X.item (D.family.template p.1) p.2).label

/-- A value at an actual occurrence, sharing scope with the other values
of the same instance only. -/
def value (D : Presentation X) (p : Family.Ports X D.family) : Item Symbol :=
  (X.item (D.family.template p.1) p.2).value

def Adjacent (D : Presentation X) (i j : Fin D.family.size) : Prop :=
  ∃ p q, D.linked p q ∧ p.1 = i ∧ q.1 = j

inductive Reaches (D : Presentation X) : Fin D.family.size → Fin D.family.size → Prop
  | refl (i) : Reaches D i i
  | tail {i j k} : Reaches D i j → D.Adjacent j k → Reaches D i k

def Connected (D : Presentation X) : Prop :=
  ∀ i j, D.Reaches i j

/-- The selected label condition; matching uniqueness is already part
of the presentation. -/
def Selected (D : Presentation X) (A : Symbol → Prop) : Prop :=
  ∀ p q, D.linked p q →
    ∃ a b : Literal Symbol, D.label p = .literal a ∧
      D.label q = .literal b ∧ A a.symbol ∧ a.Complementary b

/-- One joint substitution solves every link equation on values, with
variables scoped by the actual instance indices. Both literal endpoints
are required; no equation on absent or nonliteral arguments is admitted. -/
def Solves (D : Presentation X) (μ : Nat → Term Symbol) : Prop :=
  ∀ p q, D.linked p q →
    ∃ a b : Literal Symbol, D.value p = .literal a ∧ D.value q = .literal b ∧
      (a.arg.rename (slot p.1.val)).subst μ = (b.arg.rename (slot q.1.val)).subst μ

def Solvable (D : Presentation X) : Prop :=
  ∃ μ : Nat → Term Symbol, D.Solves μ

/-- Structural completion relative to the entire obligation predicate. -/
def Complete (D : Presentation X) (A : Symbol → Prop) : Prop :=
  ∀ p a, D.label p = .literal a → X.Linkable A a → ∃ q, D.linked p q

structure Accepted (D : Presentation X) (A : Symbol → Prop) : Prop where
  nonempty : 0 < D.family.size
  connected : D.Connected
  selected : D.Selected A
  solvable : D.Solvable
  complete : D.Complete A

namespace Iso

variable {D E : Presentation X}

theorem label_alpha (f : Iso D E) (p : Family.Ports X D.family) :
    Item.Alpha (D.label p) (E.label (Family.Map.portMap X f.familyIso.forward p)) :=
  X.label_alpha (f.familyIso.forward.atVertex p.1) p.2

theorem adjacent_map (f : Iso D E) {i j : Fin D.family.size}
    (h : D.Adjacent i j) :
    E.Adjacent (f.familyIso.forward.vertex i) (f.familyIso.forward.vertex j) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  exact ⟨Family.Map.portMap X f.familyIso.forward p,
    Family.Map.portMap X f.familyIso.forward q, (f.linked_iff p q).mp hpq,
    congrArg f.familyIso.forward.vertex hp, congrArg f.familyIso.forward.vertex hq⟩

theorem reaches_map (f : Iso D E) {i j : Fin D.family.size}
    (h : D.Reaches i j) :
    E.Reaches (f.familyIso.forward.vertex i) (f.familyIso.forward.vertex j) := by
  induction h with
  | refl => exact .refl _
  | tail _ ha ih => exact .tail ih (f.adjacent_map ha)

theorem connected_map (f : Iso D E) (h : D.Connected) : E.Connected := by
  intro i j
  have he := f.reaches_map (h (f.familyIso.backward.vertex i)
    (f.familyIso.backward.vertex j))
  rwa [f.familyIso.vertex_right_inv, f.familyIso.vertex_right_inv] at he

theorem connected_iff (f : Iso D E) : D.Connected ↔ E.Connected :=
  ⟨f.connected_map, f.symm.connected_map⟩

theorem nonempty_map (f : Iso D E) (h : 0 < D.family.size) :
    0 < E.family.size :=
  Nat.zero_lt_of_lt (f.familyIso.forward.vertex ⟨0, h⟩).isLt

theorem nonempty_iff (f : Iso D E) : 0 < D.family.size ↔ 0 < E.family.size :=
  ⟨f.nonempty_map, f.symm.nonempty_map⟩

/-- Transport selected complementary labels in the direction of an arrow. -/
theorem selected_map (f : Iso D E) {A : Symbol → Prop}
    (h : D.Selected A) : E.Selected A := by
  intro p q hpq
  let p' := Family.Map.portMap X f.familyIso.backward p
  let q' := Family.Map.portMap X f.familyIso.backward q
  have hl : D.linked p' q' := by
    apply (f.linked_iff p' q').mpr
    change E.linked (Family.Map.portMap X f.familyIso.forward
      (Family.Map.portMap X f.familyIso.backward p))
      (Family.Map.portMap X f.familyIso.forward
      (Family.Map.portMap X f.familyIso.backward q))
    rwa [f.familyIso.portMap_right_inv X, f.familyIso.portMap_right_inv X]
  obtain ⟨a, b, ha, hb, hA, hc⟩ := h p' q' hl
  have hpa := f.label_alpha p'
  have hqb := f.label_alpha q'
  change Item.Alpha (D.label p') (E.label (Family.Map.portMap X f.familyIso.forward
    (Family.Map.portMap X f.familyIso.backward p))) at hpa
  change Item.Alpha (D.label q') (E.label (Family.Map.portMap X f.familyIso.forward
    (Family.Map.portMap X f.familyIso.backward q))) at hqb
  rw [ha, f.familyIso.portMap_right_inv X] at hpa
  rw [hb, f.familyIso.portMap_right_inv X] at hqb
  obtain ⟨a', ha'⟩ := hpa.exists_literal
  obtain ⟨b', hb'⟩ := hqb.exists_literal
  rw [ha'] at hpa
  rw [hb'] at hqb
  have hcomp := hpa.complementary hqb hc
  obtain ⟨r, _, hr, _⟩ := hpa
  have he : a.rename r = a' := Item.literal.inj hr
  refine ⟨a', b', ha', hb', ?_, hcomp⟩
  rw [← he]
  exact hA

theorem selected_iff (f : Iso D E) (A : Symbol → Prop) :
    D.Selected A ↔ E.Selected A :=
  ⟨f.selected_map, f.symm.selected_map⟩

theorem complete_map (f : Iso D E) {A : Symbol → Prop}
    (h : D.Complete A) : E.Complete A := by
  intro p a ha hA
  let p' := Family.Map.portMap X f.familyIso.backward p
  have hlabel := f.symm.label_alpha p
  rw [ha] at hlabel
  obtain ⟨b, hb⟩ := hlabel.exists_literal
  change D.label p' = .literal b at hb
  change Item.Alpha (.literal a) (D.label p') at hlabel
  rw [hb] at hlabel
  obtain ⟨q, hq⟩ := h p' b hb (X.linkable_of_alpha A hlabel hA)
  refine ⟨Family.Map.portMap X f.familyIso.forward q, ?_⟩
  have he := (f.linked_iff p' q).mp hq
  change E.linked (Family.Map.portMap X f.familyIso.forward
    (Family.Map.portMap X f.familyIso.backward p))
    (Family.Map.portMap X f.familyIso.forward q) at he
  rwa [f.familyIso.portMap_right_inv X] at he

theorem complete_iff (f : Iso D E) (A : Symbol → Prop) :
    D.Complete A ↔ E.Complete A :=
  ⟨f.complete_map, f.symm.complete_map⟩

end Iso

end Symmetric.Presentation

end TranscendentalSyntax
