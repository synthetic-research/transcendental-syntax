import TranscendentalSyntax.FusionPositions
import TranscendentalSyntax.Indexing

/-!
# Canonical finite numbering of source star positions

The source grammar insists on `Fin n` ray positions. Existing fusion
proofs precisely retain subtypes of original `Fin` values and their
tagged sums. Here we construct explicit, reversible Fin reindexings
using nothing besides Lean's Nat/Fin arithmetic, avoiding an
unproved finite-enumeration certificate or an external Mathlib
dependency.

Deleting one selected position from `Fin n` yields exactly
`Fin (n-1)`; joining two finite positional inventories yields
`Fin (n+m)`. In particular, the former is valid even for n=1.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Insert a ray position into the old index set while skipping the
single consumed slot. -/
def insertOmitted {n : Nat} (j : Fin n)
    (k : Fin (n - 1)) : Fin n :=
  if h : k.val < j.val then
    ⟨k.val, by have hj := j.isLt; have hk := k.isLt; omega⟩
  else
    ⟨k.val + 1, by have hj := j.isLt; have hk := k.isLt; omega⟩

theorem insertOmitted_ne {n : Nat} (j : Fin n)
    (k : Fin (n - 1)) : insertOmitted j k ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  unfold insertOmitted at hv
  split at hv <;> simp only at hv <;> omega

/-- Remove an old ray position other than the consumed slot. -/
def removeOmitted {n : Nat} (j : Fin n)
    (p : {r : Fin n // r ≠ j}) : Fin (n - 1) :=
  if h : p.val.val < j.val then
    ⟨p.val.val, by
      have hp := p.val.isLt
      have hj := j.isLt
      omega⟩
  else
    ⟨p.val.val - 1, by
      have hp := p.val.isLt
      have hj := j.isLt
      have hne : p.val.val ≠ j.val := by
        intro heq
        exact p.property (Fin.ext heq)
      omega⟩

/-- Explicit invertible enumeration after deleting a position. -/
def omitFinPosition {n : Nat} (j : Fin n) :
    IndexBijection (Fin (n - 1)) {p : Fin n // p ≠ j} where
  forward := fun k => ⟨insertOmitted j k, insertOmitted_ne j k⟩
  backward := removeOmitted j
  leftInv := by
    intro k
    apply Fin.ext
    dsimp [removeOmitted, insertOmitted]
    by_cases hk : k.val < j.val
    · simp [hk]
    · have hge : ¬ k.val + 1 < j.val := by omega
      simp [hk, hge]
  rightInv := by
    intro p
    apply Subtype.ext
    apply Fin.ext
    have hp := p.val.isLt
    have hj := j.isLt
    have hne : p.val.val ≠ j.val := by
      intro heq
      exact p.property (Fin.ext heq)
    dsimp [removeOmitted, insertOmitted]
    by_cases h : p.val.val < j.val
    · simp [h]
    · have h2 : ¬ p.val.val - 1 < j.val := by omega
      simp [h, h2]
      omega

/-- Split the integer interval [0,n+m) at n into two tagged blocks. -/
def finiteSumForward (n m : Nat) (z : Fin (n + m)) :
    Fin n ⊕ Fin m :=
  if h : z.val < n then
    .inl ⟨z.val, h⟩
  else
    .inr ⟨z.val - n, by have hz := z.isLt; omega⟩

/-- Inverse of the tagged-block split, keeping independent positions. -/
def finiteSumBackward (n m : Nat) : Fin n ⊕ Fin m →
    Fin (n + m)
  | .inl x => ⟨x.val, by have hx := x.isLt; omega⟩
  | .inr y => ⟨n + y.val, by have hy := y.isLt; omega⟩

/-- Independent sums of finite ray families are canonically numbered
as one Fin-indexed family. -/
def finiteSumPositions (n m : Nat) :
    IndexBijection (Fin (n + m)) (Fin n ⊕ Fin m) where
  forward := finiteSumForward n m
  backward := finiteSumBackward n m
  leftInv := by
    intro z
    apply Fin.ext
    unfold finiteSumBackward finiteSumForward
    by_cases h : z.val < n
    · simp [h]
    · simp [h]
      omega
  rightInv := by
    intro z
    cases z with
    | inl x =>
        unfold finiteSumBackward finiteSumForward
        simp [x.isLt]
    | inr y =>
        unfold finiteSumBackward finiteSumForward
        have hy := y.isLt
        have h : ¬ n + y.val < n := by omega
        simp [h]

/-- Invertible reindexing is compatible with tagged disjoint sum. -/
def IndexBijection.sum {α β γ δ : Type}
    (f : IndexBijection α β) (g : IndexBijection γ δ) :
    IndexBijection (α ⊕ γ) (β ⊕ δ) where
  forward
    | .inl a => .inl (f.forward a)
    | .inr c => .inr (g.forward c)
  backward
    | .inl b => .inl (f.backward b)
    | .inr d => .inr (g.backward d)
  leftInv := by
    intro x
    cases x with
    | inl a =>
        change Sum.inl (f.backward (f.forward a)) = Sum.inl a
        rw [f.leftInv]
    | inr c =>
        change Sum.inr (g.backward (g.forward c)) = Sum.inr c
        rw [g.leftInv]
  rightInv := by
    intro x
    cases x with
    | inl b =>
        change Sum.inl (f.forward (f.backward b)) = Sum.inl b
        rw [f.rightInv]
    | inr d =>
        change Sum.inr (g.forward (g.backward d)) = Sum.inr d
        rw [g.rightInv]

/-- Completely eliminate the finite-index certificate for local
two-star fusion: if the source stars have n and m rays, the residual
star has exactly (n-1)+(m-1) independent ray positions. -/
def fusionFinPositions {n m : Nat} (j : Fin n) (k : Fin m) :
    IndexBijection (Fin ((n - 1) + (m - 1)))
      (FusionRayPositions j k) :=
  (finiteSumPositions (n - 1) (m - 1)).trans
    ((omitFinPosition j).sum (omitFinPosition k))

/-- Restrict an index bijection to predicates that it transports.
This is generic finite-index machinery, not a stellar-specific axiom. -/
def IndexBijection.subtypeIff {α β : Type}
    (f : IndexBijection α β) (P : α → Prop) (Q : β → Prop)
    (h : ∀ a, P a ↔ Q (f.forward a)) :
    IndexBijection {a : α // P a} {b : β // Q b} where
  forward := fun a => ⟨f.forward a.val, (h a.val).mp a.property⟩
  backward := fun b => ⟨f.backward b.val, (h _).mpr (by
    rw [f.rightInv]
    exact b.property)⟩
  leftInv := by
    intro a
    apply Subtype.ext
    exact f.leftInv a.val
  rightInv := by
    intro b
    apply Subtype.ext
    exact f.rightInv b.val

/-- Flatten nested survivor conditions without equating separate
finite positions or using classical choice. -/
def flattenTwoSubtypes {α : Type}
    (P Q : α → Prop) :
    IndexBijection {b : {a : α // P a} // Q b.val}
      {a : α // P a ∧ Q a} where
  forward := fun b => ⟨b.val.val, b.val.property, b.property⟩
  backward := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
  leftInv := by
    intro b
    cases b with
    | mk b hb =>
      cases b
      rfl
  rightInv := by
    intro a
    cases a
    rfl

/-- A graph self-loop deletes two **different** positions of one star.
This is exactly a canonical `Fin ((n-1)-1)` enumeration of the
surviving single-star rays; no second copy of the star is introduced. -/
def loopFinPositions {n : Nat}
    (j k : Fin n) (hne : j ≠ k) :
    IndexBijection (Fin ((n - 1) - 1)) (LoopFusionPositions j k) := by
  let f := omitFinPosition j
  have hkj : k ≠ j := Ne.symm hne
  let kpos : Fin (n - 1) := f.backward ⟨k, hkj⟩
  let second := omitFinPosition kpos
  have htransport :
      ∀ a : Fin (n - 1),
        (a ≠ kpos) ↔ ((f.forward a).val ≠ k) := by
    intro a
    constructor
    · intro ha hf
      have hsub : f.forward a = (⟨k, hkj⟩ : {p : Fin n // p ≠ j}) :=
        Subtype.ext hf
      have hback := congrArg f.backward hsub
      rw [f.leftInv] at hback
      exact ha hback
    · intro hf ha
      apply hf
      have heq := congrArg f.forward ha
      rw [f.rightInv] at heq
      exact congrArg Subtype.val heq
  exact second.trans
    ((f.subtypeIff (fun a => a ≠ kpos)
      (fun p => p.val ≠ k) htransport).trans
      (flattenTwoSubtypes (fun a : Fin n => a ≠ j)
        (fun a : Fin n => a ≠ k)))

end TranscendentalSyntax.SourceStellar
