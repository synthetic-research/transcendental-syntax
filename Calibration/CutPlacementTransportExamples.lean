import Calibration.LocatedOneClassOrientationExamples
import TranscendentalSyntax.CutPlacementTransport

/-!
# Moving linkings to the cut placements: `tensorAxioms` against the identity on `X₀ ⊗ X₁`

A calibration of `CutPlacementTransport` (#58, C3), on syntax alone: derivations, linkings and
placements, with no constellation.

The cut on `A = X₀ ⊗ X₁` (`Acut`) of #329's `tensorAxioms` (`⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`, so
`Γ = X₀^⊥, X₁^⊥`, `Γcut`) against the identity `idTensor` (`⊢ X₀^⊥ ⅋ X₁^⊥, X₀ ⊗ X₁`, so
`Δ = X₀ ⊗ X₁`, `Δcut`). With `n = 3`, #330's placements put `Γ` at `0, 1`, `Δ` at `2`, `A` at `3`
and `A^⊥` at `4`.

- **The left premise.** The links of `tensorAxioms` at `cutLeft` are `(3·l, 0)` and `(3·r, 1)`
  (`left_links`): its linking `(0·l, 1)`, `(0·r, 2)` moved by the cycle. Its proof net given with
  its pairs reversed, #353's `reversed`, is `LinkEquiv` to its linking. Oriented and moved, it is
  the links up to order (`left_perm`, by `perm_cutLeft`); moved without the orientation, it is not
  (`left_not_perm`): both its pairs are flipped.
- **The right premise.** The linking of `idTensor` is `(1·l, 0·l)`, `(1·r, 0·r)`, the leaf of `Xᵢ`
  first (`idTensor_linking`), and its links at `cutRight` are `(2·l, 4·l)` and `(2·r, 4·r)`
  (`right_links`). Its proof net given with `Xᵢ^⊥` first (`flipped`) orients back to its linking
  (`orient_flipped`); oriented and moved, it is the links up to order (`right_perm`, by
  `perm_cutRight`), and moved without the orientation, it is not (`right_not_perm`).

**Not claimed.** Anything about vehicles, execution or membership, and no cut theorem: these are
lists of pairs of addresses.
-/

namespace TranscendentalSyntax.MLL.CutPlacementTransportExamples

open DerivationConnectednessExamples LocatedOneClassOrientationExamples

/-- The cut formula, `X₀ ⊗ X₁`. -/
abbrev Acut : Formula := .tensor (.atom 0) (.atom 1)

/-- The rest of the left premise, `X₀^⊥, X₁^⊥`. -/
abbrev Γcut : List Formula := [.negAtom 0, .negAtom 1]

/-- The rest of the right premise, `X₀ ⊗ X₁`. -/
abbrev Δcut : List Formula := [Acut]

/-! ## The left premise: `tensorAxioms` at `cutLeft` -/

/-- **The links of `tensorAxioms` at `cutLeft`**: its linking moved by the cycle, `X₀ ⊗ X₁` from
`0` to `3` and `X₀^⊥`, `X₁^⊥` from `1`, `2` to `0`, `1`. -/
theorem left_links :
    tensorAxioms.links (cutLeft Γcut Δcut Acut) =
      [((3, [.left]), (0, [])), ((3, [.right]), (1, []))] :=
  (links_cutLeft tensorAxioms).trans rfl

/-- **The reversed net, oriented and moved, is the links up to order.** -/
theorem left_perm :
    (tensorAxioms.links (cutLeft Γcut Δcut Acut)).Perm
      (moveLeft Γcut Δcut (orient Γtensor reversed)) :=
  perm_cutLeft tensorAxioms reversed_linkEquiv

/-- **Moved without the orientation, it is not**: `(0, 3·l)` is the flip of the link `(3·l, 0)`. -/
theorem left_not_perm :
    ¬ (tensorAxioms.links (cutLeft Γcut Δcut Acut)).Perm (moveLeft Γcut Δcut reversed) := by
  rw [left_links]
  decide

/-! ## The right premise: the identity on `X₀ ⊗ X₁` at `cutRight` -/

/-- **The identity on `X₀ ⊗ X₁`**, `⊢ X₀^⊥ ⅋ X₁^⊥, X₀ ⊗ X₁`: `tensorAxioms` with `X₀ ⊗ X₁` exchanged
to the end, and a par. -/
def idTensor : Derivation (Acut.dual :: Δcut) :=
  .par (.exch [.negAtom 0] (Δ := []) (.exch [] (Δ := [.negAtom 1]) tensorAxioms))

/-- **Its linking**, the leaf of `Xᵢ` first: `X₀` at `1·l` to `X₀^⊥` at `0·l`, `X₁` at `1·r` to
`X₁^⊥` at `0·r`. -/
theorem idTensor_linking :
    idTensor.linking = [((1, [.left]), (0, [.left])), ((1, [.right]), (0, [.right]))] := rfl

/-- **Its links at `cutRight`**: its linking moved by `shiftVertex`, `X₀^⊥ ⅋ X₁^⊥` from `0` to `4`
and `X₀ ⊗ X₁` from `1` to `2`. -/
theorem right_links :
    idTensor.links (cutRight Γcut Δcut Acut) =
      [((2, [.left]), (4, [.left])), ((2, [.right]), (4, [.right]))] := by
  rw [links_cutRight, idTensor_linking]
  rfl

/-- **Its proof net with `Xᵢ^⊥` first in each pair.** -/
def flipped : Links := [((0, [.left]), (1, [.left])), ((0, [.right]), (1, [.right]))]

/-- **It is `idTensor`'s linking up to `LinkEquiv`.** -/
theorem flipped_linkEquiv : LinkEquiv idTensor.linking flipped :=
  ⟨flipped, by rw [idTensor_linking]; exact .cons (.inr rfl) (.cons (.inr rfl) .nil), .refl _⟩

/-- **`orient` turns it back**, by the labels of `⊢ X₀^⊥ ⅋ X₁^⊥, X₀ ⊗ X₁`. -/
theorem orient_flipped : orient (Acut.dual :: Δcut) flipped = idTensor.linking := by
  decide

/-- **Oriented and moved, it is the links up to order.** -/
theorem right_perm :
    (idTensor.links (cutRight Γcut Δcut Acut)).Perm
      (moveRight Γcut Δcut (orient (Acut.dual :: Δcut) flipped)) :=
  perm_cutRight idTensor flipped_linkEquiv

/-- **Moved without the orientation, it is not**: `(4·l, 2·l)` is the flip of the link
`(2·l, 4·l)`. -/
theorem right_not_perm :
    ¬ (idTensor.links (cutRight Γcut Δcut Acut)).Perm (moveRight Γcut Δcut flipped) := by
  rw [right_links]
  decide

end TranscendentalSyntax.MLL.CutPlacementTransportExamples
