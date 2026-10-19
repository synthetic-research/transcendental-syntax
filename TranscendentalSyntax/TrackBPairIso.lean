import TranscendentalSyntax.TrackBZeroEdgeSaturation

/-!
# Track B1.0 — two-endpoint and one-edge index isomorphisms

These are generic finite-index normalizations. Neither source labels
nor stellar output multiplicities are stipulated by them. The proof
uses both inverses, ensuring an actual labelled diagram isomorphism
can later be built rather than equating graphical presentations by
cardinality alone.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem splitFinTwo (w : Fin 2) :
    w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
  have h := w.isLt
  change w.val < 2 at h
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · right
    have ho : w.val = 1 := by omega
    exact Fin.ext ho

/-- A vertex set exhausted by two distinct endpoints is isomorphic
    to Fin 2, without declaring a canonical endpoint orientation. -/
def endpointsIso {n : Nat}
    (u v : Fin n) (hne : u ≠ v)
    (hcover : ∀ x : Fin n, x = u ∨ x = v) :
    IndexIso (Fin 2) (Fin n) where
  forward := fun w => if w.val = 0 then u else v
  backward := fun x => if x = u then 0 else 1
  leftInv := by
    intro w
    rcases splitFinTwo w with hw | hw
    · subst w
      simp
    · subst w
      simp [Ne.symm hne]
  rightInv := by
    intro x
    rcases hcover x with hx | hx
    · subst x
      simp
    · subst x
      simp [Ne.symm hne]

/-- A one-edge index type is isomorphic to Fin 1 whenever all its
    elements are the chosen edge. -/
def uniqueEdgeIso {n : Nat}
    (e₀ : Fin n) (hall : ∀ e : Fin n, e = e₀) :
    IndexIso (Fin 1) (Fin n) where
  forward := fun _ => e₀
  backward := fun _ => 0
  leftInv := by
    intro e
    apply Fin.ext
    have he : e.val < 1 := e.isLt
    omega
  rightInv := by
    intro e
    exact (hall e).symm

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
