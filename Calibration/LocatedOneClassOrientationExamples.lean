import Calibration.DerivationConnectednessExamples
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# Orientation on `tensorAxioms`: reversing the pairs changes the polarised vehicle

A calibration of `LocatedOneClassOrientation` (#58, C3), the typed-orientation bridge for #350's
one-class model. It is representation infrastructure, not a source definition, and a fact about
presentations (a bijection of occurrences, at the stable sites); no execution is used.

- **The linking** of #329's `tensorAxioms` (`⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`) is
  `[(0·l, 1), (0·r, 2)]`, `Xᵢ` first (`tensorAxioms_linking`), so it is oriented
  (`Derivation.orient_linking`).
- **Reversing its pairs** (`reversed`) gives a `LinkEquiv` linking (`reversed_linkEquiv`) with an
  equivalent unpolarised vehicle (`reversed_linkingVehicle`), whose polarised vehicle is not an
  equivalent presentation of `tensorAxioms`' (`reversed_oneLinkingVehicle_not`). One pair alone
  already shows it (`first_pair_not_swap`, #350's review's `[(u, v)]` against `[(v, u)]`).
- **`orient` repairs it**: the reversed linking orients back to `tensorAxioms`' linking
  (`orient_reversed`), so its oriented polarised vehicle is `tensorAxioms`' polarised vehicle.
- **The signs of the leaves** of `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥` are `true` at `X₀` and `X₁` and `false`
  at `X₀^⊥` and `X₁^⊥` (`placedSign_Γtensor`), and each pair of `tensorAxioms`' linking runs from a
  leaf of sign `true` to one of sign `false`, by `links_literals` (`tensorAxioms_link_signs`).

**Not claimed.** Anything semantic: the calibration does not ask whether the reversed vehicle lies
in `⟦⊢ Γ⟧¹`.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassOrientationExamples

open SourceStellar DerivationConnectednessExamples

/-- **`tensorAxioms`' linking**: `X₀` at `0·l` to `X₀^⊥` at `1`, `X₁` at `0·r` to `X₁^⊥` at `2`. -/
theorem tensorAxioms_linking :
    tensorAxioms.linking = [((0, [.left]), (1, [])), ((0, [.right]), (2, []))] := rfl

/-- **Its pairs reversed**: `X^⊥` first. -/
def reversed : Links := [((1, []), (0, [.left])), ((2, []), (0, [.right]))]

/-- **The reversed linking is `tensorAxioms`' up to `LinkEquiv`.** -/
theorem reversed_linkEquiv : LinkEquiv tensorAxioms.linking reversed :=
  ⟨reversed, .cons (.inr rfl) (.cons (.inr rfl) .nil), .refl _⟩

/-- **Their unpolarised vehicles are equivalent presentations** (#315's
`linkingVehicle_presentationEquivalent`). -/
theorem reversed_linkingVehicle :
    (linkingVehicle tensorAxioms.linking).PresentationEquivalent (linkingVehicle reversed) :=
  linkingVehicle_presentationEquivalent reversed_linkEquiv

/-- **Their polarised vehicles are not**: the pair `(0·l, 1)` is not a pair of `reversed`. -/
theorem reversed_oneLinkingVehicle_not :
    ¬ tensorAxioms.oneVehicle.PresentationEquivalent (oneLinkingVehicle reversed) := fun ⟨e⟩ => by
  have := mem_of_oneLinkingVehicle_presentationEquiv e ((0, [.left]), (1, []))
    (by rw [tensorAxioms_linking]; exact List.mem_cons_self)
  simp [reversed] at this

/-- **One pair suffices**: `tensorAxioms`' first pair and its reverse, #350's review's example. -/
theorem first_pair_not_swap :
    ¬ (oneLinkingVehicle [((0, [.left]), (1, []))]).PresentationEquivalent
      (oneLinkingVehicle [((1, []), (0, [.left]))]) :=
  oneLinkingVehicle_not_swap (by simp)

/-- **`orient` repairs the reversal**: by the labels of `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`. -/
theorem orient_reversed : orient Γtensor reversed = tensorAxioms.linking := by
  decide

/-- **So the oriented polarised vehicles agree.** -/
theorem orient_reversed_oneVehicle :
    oneLinkingVehicle (orient Γtensor reversed) = tensorAxioms.oneVehicle := by
  rw [orient_reversed]
  rfl

/-! ## The signs of the leaves -/

/-- **The leaf signs of `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`**: `true` at the two leaves of `X₀ ⊗ X₁`, `false`
at `X₀^⊥` and `X₁^⊥`. By computation. -/
theorem placedSign_Γtensor :
    placedSign (rootPlacement Γtensor 0) (.address (0, [.left])) = true ∧
      placedSign (rootPlacement Γtensor 0) (.address (0, [.right])) = true ∧
      placedSign (rootPlacement Γtensor 0) (.address (1, [])) = false ∧
      placedSign (rootPlacement Γtensor 0) (.address (2, [])) = false := by
  decide

/-- **Each pair of `tensorAxioms`' linking runs from a leaf of sign `true` to one of sign
`false`**: a leaf of `Xᵢ` to a leaf of `Xᵢ^⊥` (`links_literals`), whose signs are their literals'
(`placedSign_eq_literalSign`), with no computation. -/
theorem tensorAxioms_link_signs {e : SequentVertex × SequentVertex}
    (he : e ∈ tensorAxioms.linking) :
    placedSign (rootPlacement Γtensor 0) (.address e.1) = true ∧
      placedSign (rootPlacement Γtensor 0) (.address e.2) = false := by
  obtain ⟨_, h₁, h₂⟩ := links_literals tensorAxioms _ (map_fst_rootPlacement Γtensor 0) e he
  exact ⟨placedSign_eq_literalSign (rootPlacement_apart Γtensor 0) h₁,
    placedSign_eq_literalSign (rootPlacement_apart Γtensor 0) h₂⟩

end TranscendentalSyntax.MLL.LocatedOneClassOrientationExamples
