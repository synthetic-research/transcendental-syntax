import Lean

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

end IndexIso

end TranscendentalSyntax.SourceStellar
