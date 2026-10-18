import TranscendentalSyntax.FusionPositions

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
  split at hv <;> simp only [Fin.val_mk] at hv <;> omega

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
    IndexIso (Fin (n - 1)) {p : Fin n // p ≠ j} where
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
      simp [h, h2] <;> omega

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
    IndexIso (Fin (n + m)) (Fin n ⊕ Fin m) where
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
def IndexIso.sum {α β γ δ : Type}
    (f : IndexIso α β) (g : IndexIso γ δ) :
    IndexIso (α ⊕ γ) (β ⊕ δ) where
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
    IndexIso (Fin ((n - 1) + (m - 1)))
      (FusionRayPositions j k) :=
  (finiteSumPositions (n - 1) (m - 1)).trans
    ((omitFinPosition j).sum (omitFinPosition k))

end TranscendentalSyntax.SourceStellar
