/-!
# Generic type-index isomorphism

An explicitly invertible change of index type, independent of
stellarity, graph diagrams and fusion. Used both for quotient transport
and for the indexed positions of a fused star.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Explicit bijection without assumptions about cardinal equality. -/
structure IndexIso (α β : Type) where
  forward : α → β
  backward : β → α
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ y, forward (backward y) = y

namespace IndexIso

def identity (α : Type) : IndexIso α α where
  forward := id
  backward := id
  leftInv := by intro x; rfl
  rightInv := by intro x; rfl

def symm {α β : Type} (f : IndexIso α β) : IndexIso β α where
  forward := f.backward
  backward := f.forward
  leftInv := f.rightInv
  rightInv := f.leftInv

def trans {α β γ : Type} (f : IndexIso α β)
    (g : IndexIso β γ) : IndexIso α γ where
  forward := g.forward ∘ f.forward
  backward := f.backward ∘ g.backward
  leftInv := by
    intro x
    change f.backward (g.backward (g.forward (f.forward x))) = x
    rw [g.leftInv, f.leftInv]
  rightInv := by
    intro y
    change g.forward (f.forward (f.backward (g.backward y))) = y
    rw [f.rightInv, g.rightInv]

/-- A type exhausted by two distinct elements of `Fin n` is `Fin 2`. -/
def ofTwo {n : Nat} (u v : Fin n) (hne : u ≠ v)
    (hcover : ∀ x : Fin n, x = u ∨ x = v) : IndexIso (Fin 2) (Fin n) where
  forward := fun w => if w.val = 0 then u else v
  backward := fun x => if x = u then 0 else 1
  leftInv := by
    intro w
    have hw := w.isLt
    by_cases hz : w.val = 0
    · have : w = 0 := Fin.ext hz
      subst this
      simp
    · have : w = 1 := Fin.ext (by omega)
      subst this
      simp [Ne.symm hne]
  rightInv := by
    intro x
    rcases hcover x with hx | hx
    · subst x
      simp
    · subst x
      simp [Ne.symm hne]

/-- `Fin n` with a single element is `Fin 1`. -/
def ofUnique {n : Nat} (e₀ : Fin n) (hall : ∀ e : Fin n, e = e₀) :
    IndexIso (Fin 1) (Fin n) where
  forward := fun _ => e₀
  backward := fun _ => 0
  leftInv := by
    intro e
    apply Fin.ext
    have he : e.val < 1 := e.isLt
    omega
  rightInv := fun e => (hall e).symm

end IndexIso

end TranscendentalSyntax.SourceStellar
