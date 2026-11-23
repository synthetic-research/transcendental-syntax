import TranscendentalSyntax.LocatedSoundnessWithCut
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# Moving a linking to the cut placements, canonically oriented

#58 (C3). The two premises of a cut on `A`, `⊢ A, Γ` and `⊢ A^⊥, Δ`, are placed as #330 places
them (`cutLeft`: `A` at `n = |Γ| + |Δ|`, `Γ` at `0, …`; `cutRight`: `A^⊥` at `n + 1`, `Δ` at
`|Γ|, …`). This module says how a derivation's links there relate to its linking, and to the
linking of a proof net that it sequentialises. Syntax only: derivations, linkings and placements.

**The moves** (`moveLeft`, `moveRight`). A linking of `⊢ A, Γ` moves to `cutLeft` by #326's
cycle `cycleVertex n` (`A` from `0` to `n`, `Γ` down by one), and a linking of `⊢ A^⊥, Δ` moves to
`cutRight` by `shiftVertex (n + 1) |Γ|` (`A^⊥` from `0` to `n + 1`, `Δ` from `1, …` to `|Γ|, …`).
These are the maps by which `placedCorrect_left_of_correctMIX` and
`placedCorrect_right_of_correctMIX` move `CorrectMIX` linkings.

**A derivation's links at the cut placements are its linking, moved** (`links_cutLeft`,
`links_cutRight`). Each cut placement is the root placement with its addresses moved
(`rootPlacement_cycle`, `rootPlacement_shift`), and the links are natural in the addresses
(#324's `Derivation.links_map`). These are equalities of lists, extracted from the proofs of
`placedCorrect_left_of_correctMIX` and `placedCorrect_right_of_correctMIX`.

**Canonical orientation** (`perm_cutLeft`, `perm_cutRight`). A proof net of `⊢ Θ` is given by a
linking `L` of the leaves, which may put either end of a pair first. A derivation that
sequentialises it has `L` as its linking only up to orientation and order (#323's `LinkEquiv`).
#350's polarised vehicle depends on the order of a pair's ends (`oneLinkingVehicle_not_swap`), so
a proof net is translated through its canonically oriented linking `orient Θ L` (#353), which
puts the leaf of `Xᵢ` first in each pair. A derivation's linking is `orient Θ L` up to order, with
no flips (`perm_orient`). Moved, at `cutLeft` and `cutRight` a derivation's links are the moved
oriented linking of its proof net, up to the order of the pairs. This is the transport that a cut theorem
for proof nets needs, from the links of two derivations to the linkings of the two nets. Moved
without the orientation, `L` can differ from the links by flips
(`CutPlacementTransportExamples`, in `Calibration`).

**Not claimed.** No statement here is about vehicles, execution or membership: all are about lists
of pairs of addresses, and the vehicle is cited only for why the orientation matters. No cut
theorem for proof nets is stated here, and no sequentialisation: the derivation is given, with its
linking equal to `L` up to `LinkEquiv`.
-/

namespace TranscendentalSyntax.MLL

variable {Γ Δ : List Formula} {A : Formula}

/-! ## The moves -/

/-- **A linking of `⊢ A, Γ`, moved to `cutLeft`**: `A` from `0` to `n = |Γ| + |Δ|`, `Γ` down by
one, by the cycle `cycleVertex n`, as `placedCorrect_left_of_correctMIX` moves it. -/
def moveLeft (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (cycleVertex (Γ.length + Δ.length) e.1, cycleVertex (Γ.length + Δ.length) e.2)

/-- **A linking of `⊢ A^⊥, Δ`, moved to `cutRight`**: `A^⊥` from `0` to `n + 1`, `Δ` from `1, …` to
`|Γ|, …`, by `shiftVertex`, as `placedCorrect_right_of_correctMIX` moves it. -/
def moveRight (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (shiftVertex (Γ.length + Δ.length + 1) Γ.length e.1,
    shiftVertex (Γ.length + Δ.length + 1) Γ.length e.2)

/-! ## A derivation's links at the cut placements -/

/-- **A derivation's links at `cutLeft` are its linking, moved**: `cutLeft` is the root placement
of `⊢ A, Γ` moved by the cycle, and the links are natural in the addresses. -/
theorem links_cutLeft (d' : Derivation (A :: Γ)) :
    d'.links (cutLeft Γ Δ A) = moveLeft Γ Δ d'.linking := by
  have hΘ : (rootPlacement (A :: Γ) 0).map
      (fun c => (c.1, cycleVertex (Γ.length + Δ.length) c.2)) = cutLeft Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_cycle _ Γ 1 (by omega) (by omega)]
    rfl
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)]
  rfl

/-- **A derivation's links at `cutRight` are its linking, moved**: `cutRight` is the root
placement of `⊢ A^⊥, Δ` moved by `shiftVertex`, and the links are natural in the addresses. -/
theorem links_cutRight (d : Derivation (A.dual :: Δ)) :
    d.links (cutRight Γ Δ A) = moveRight Γ Δ d.linking := by
  have hΘ : (rootPlacement (A.dual :: Δ) 0).map
      (fun c => (c.1, shiftVertex (Γ.length + Δ.length + 1) Γ.length c.2)) = cutRight Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_shift _ _ Δ 0]
    rfl
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)]
  rfl

/-! ## The oriented linking of the proof net -/

/-- **At `cutLeft`, a derivation's links are its net's oriented linking, moved, up to order**: when
`d'.linking` is `L` up to orientation and order, the links of `d'` at `cutLeft` are
`moveLeft Γ Δ (orient (A :: Γ) L)` up to the order of the pairs, with no flips. -/
theorem perm_cutLeft (d' : Derivation (A :: Γ)) {L : Links} (h : LinkEquiv d'.linking L) :
    (d'.links (cutLeft Γ Δ A)).Perm (moveLeft Γ Δ (orient (A :: Γ) L)) := by
  rw [links_cutLeft]
  exact (perm_orient d' h).map _

/-- **At `cutRight`, a derivation's links are its net's oriented linking, moved, up to order**:
when `d.linking` is `L` up to orientation and order, the links of `d` at `cutRight` are
`moveRight Γ Δ (orient (A.dual :: Δ) L)` up to the order of the pairs, with no flips. -/
theorem perm_cutRight (d : Derivation (A.dual :: Δ)) {L : Links} (h : LinkEquiv d.linking L) :
    (d.links (cutRight Γ Δ A)).Perm (moveRight Γ Δ (orient (A.dual :: Δ) L)) := by
  rw [links_cutRight]
  exact (perm_orient d h).map _

end TranscendentalSyntax.MLL
