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

/-- Positions of `Fin n` except a selected slot, canonically
enumerated by `Fin (n-1)` in their original numeric order. -/
def omitFinPosition {n : Nat} (j : Fin n) :
    IndexIso (Fin (n - 1)) {p : Fin n // p ≠ j} where
  forward := fun k =>
    if h : k.val < j.val then
      ⟨⟨k.val, by have hj := j.isLt; have hk := k.isLt; omega⟩,
        by intro hp; have hv := congrArg Fin.val hp; omega⟩
    else
      ⟨⟨k.val + 1, by have hj := j.isLt; have hk := k.isLt; omega⟩,
        by intro hp; have hv := congrArg Fin.val hp; omega⟩
  backward := fun p =>
    if h : p.val.val < j.val then
      ⟨p.val.val, by
        have hj := j.isLt
        omega⟩
    else
      ⟨p.val.val - 1, by
        have hj := j.isLt
        have hp := p.val.isLt
        have hneq : p.val.val ≠ j.val := by
          intro hval
          exact p.property (Fin.ext hval)
        omega⟩
  leftInv := by
    intro k
    apply Fin.ext
    change (if h : (if h' : k.val < j.val then
      (⟨k.val, by omega⟩ : Fin n) else
      (⟨k.val + 1, by omega⟩ : Fin n)).val < j.val then
      (⟨(if h' : k.val < j.val then
        (⟨k.val, by omega⟩ : Fin n) else
        (⟨k.val + 1, by omega⟩ : Fin n)).val, by omega⟩ : Fin (n - 1))
      else
      (⟨(if h' : k.val < j.val then
        (⟨k.val, by omega⟩ : Fin n) else
        (⟨k.val + 1, by omega⟩ : Fin n)).val - 1, by omega⟩ : Fin (n - 1))).val =
      k.val
    split <;> split <;> omega
  rightInv := by
    intro p
    apply Subtype.ext
    apply Fin.ext
    have hp := p.val.isLt
    have hj := j.isLt
    have hneq : p.val.val ≠ j.val := by
      intro heq
      exact p.property (Fin.ext heq)
    change (if h : (if h' : p.val.val < j.val then
      (⟨p.val.val, by omega⟩ : Fin (n - 1)) else
      (⟨p.val.val - 1, by omega⟩ : Fin (n - 1))).val < j.val then
      (⟨(if h' : p.val.val < j.val then
        (⟨p.val.val, by omega⟩ : Fin (n - 1)) else
        (⟨p.val.val - 1, by omega⟩ : Fin (n - 1))).val, by omega⟩ : Fin n)
      else
      (⟨(if h' : p.val.val < j.val then
        (⟨p.val.val, by omega⟩ : Fin (n - 1)) else
        (⟨p.val.val - 1, by omega⟩ : Fin (n - 1))).val + 1, by omega⟩ : Fin n)).val =
      p.val.val
    split <;> split <;> omega

/-- Explicit split of consecutive finite ray positions into a tagged
left block and right block; the source is the disjoint union, never a
quotient by possibly equal ray terms. -/
def finiteSumPositions (n m : Nat) :
    IndexIso (Fin (n + m)) (Fin n ⊕ Fin m) where
  forward := fun z =>
    if h : z.val < n then
      .inl ⟨z.val, h⟩
    else
      .inr ⟨z.val - n, by have hz := z.isLt; omega⟩
  backward
    | .inl x => ⟨x.val, by have hx := x.isLt; omega⟩
    | .inr y => ⟨n + y.val, by have hy := y.isLt; omega⟩
  leftInv := by
    intro z
    apply Fin.ext
    change (match (if h : z.val < n then
      Sum.inl (⟨z.val, h⟩ : Fin n)
      else Sum.inr (⟨z.val - n, by omega⟩ : Fin m)) with
      | .inl x => x.val
      | .inr y => n + y.val) = z.val
    split <;> omega
  rightInv := by
    intro z
    cases z with
    | inl x =>
        change (if h : x.val < n then
          Sum.inl (⟨x.val, h⟩ : Fin n)
          else Sum.inr (⟨x.val - n, by omega⟩ : Fin m)) =
            Sum.inl x
        simp [x.isLt]
    | inr y =>
        have hy := y.isLt
        change (if h : n + y.val < n then
          Sum.inl (⟨n + y.val, h⟩ : Fin n)
          else Sum.inr (⟨n + y.val - n, by omega⟩ : Fin m)) =
            Sum.inr y
        simp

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
