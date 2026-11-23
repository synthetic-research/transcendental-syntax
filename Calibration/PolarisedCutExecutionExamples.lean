import Calibration.CutPlacementTransportExamples
import TranscendentalSyntax.PolarisedCutExecution

/-!
# The polarised cut wiring, computed, and the polarised cut of `tensorAxioms` against the identity

A calibration of `PolarisedCutComposite` and `PolarisedCutExecution` (#58, C3, the (V0) cut
experiment). The polarised cut wiring `K^pol_A` (`oneCutWiring`) is a reconstruction: #312's `K_A`
(`cutWiring`, a leafwise elaboration motivated by ES2022 Def 4.17, not a proved translation of it)
with each star's sign flipped at its negative leaf, not ES2022's `Φ^cut_S`.

- **At an atom and at a negative atom** (`oneCutWiring_atom`, with the library's
  `oneCutWiring_negAtom`): `K^pol_{Xᵢ}` at `k ≠ m` is the one wire `[−(k, ε)(X), +(m, ε)(X)]`, and
  `K^pol_{Xᵢ^⊥}` the wire `[+(k, ε)(X), −(m, ε)(X)]`. Each is negative at its leaf of `Xᵢ` and
  positive at its leaf of `Xᵢ^⊥`.
- **At `X₀ ⊗ X₁^⊥`** (`Amixed`), at `0` and `1`, through `oneCutWiring_eq_flipAt`: #312's `K_A` has
  both rays of each star negative (`cutWiring_mixed`); flipped at the negative leaves, the leaf of
  `X₁^⊥` at `0·r` and that of `X₀^⊥` at `1·l` (`cutNegSites_mixed`), it has one wire of each kind,
  `[−(0·l)(X), +(1·l)(X)]` and `[+(0·r)(X), −(1·r)(X)]` (`oneCutWiring_mixed`).
- **Against the premises**, on `CutPlacementTransportExamples`' cut on `A = X₀ ⊗ X₁` of #329's
  `tensorAxioms` against the identity `idTensor`, `A` at `3` and `A^⊥` at `4`: `K^pol_A` is
  `[−(3·l)(X), +(4·l)(X)]`, `[−(3·r)(X), +(4·r)(X)]` (`oneCutWiring_Acut`). The polarised vehicle of
  `tensorAxioms` at `cutLeft` is positive at `3·l` and `3·r` (`left_oneVehicle`), and that of
  `idTensor` at `cutRight` is negative at `4·l` and `4·r` (`right_oneVehicle`): at each leaf of the
  interface, the ray of `K^pol_A` is dual to the premise's.
- **The theorems apply there** (`tensor_cut_execution`, `tensor_cut_execution_nets`): `Ex(P ⊎ K^pol_A
  ⊎ Q)` presents the polarised vehicle of a MIX-free derivation of `⊢ X₀^⊥, X₁^⊥, X₀ ⊗ X₁`, for the
  two derivations, and for their proof nets given with their pairs the other way round
  (`reversed`, `flipped`), which `cut_execution_nets` orients.

**Not claimed.** The execution is not computed here, only given by the theorems; nothing about
membership in an interpretation.
-/

namespace TranscendentalSyntax.MLL.PolarisedCutExecutionExamples

open SourceStellar ProofLikeStructure DerivationConnectednessExamples
  LocatedOneClassOrientationExamples CutPlacementTransportExamples

/-! ## The polarised cut wiring at an atom -/

/-- **At an atom**: one wire, negative at `A`'s leaf, the leaf of `Xᵢ`, and positive at `A^⊥`'s,
the leaf of `Xᵢ^⊥`. With `oneCutWiring_negAtom`, the two one-leaf cases. -/
theorem oneCutWiring_atom (i k m : Nat) (hkm : k ≠ m) :
    oneCutWiring (.atom i) k m = ofPairs [((false, .address (k, [])), (true, .address (m, [])))] := by
  have hk : ¬ cutNegSites (.atom i) k m (.address (k, [])) := by
    show ¬ (leafSign (.atom i) (k, []) (.address (k, [])) &&
      (leafSign (.negAtom i) (m, []) (.address (k, [])) && true)) = false
    simp [leafSign, isNegativeLeaf, hkm]
  have hm : cutNegSites (.atom i) k m (.address (m, [])) := by
    show (leafSign (.atom i) (k, []) (.address (m, [])) &&
      (leafSign (.negAtom i) (m, []) (.address (m, [])) && true)) = false
    simp [leafSign, isNegativeLeaf]
  unfold oneCutWiring cutPairs
  simp only [Formula.leafRoutes, List.map_cons, List.map_nil, cutPairAt]
  unfold flipPairAt
  rw [flipSiteAt_of_not_mem (y := (false, .address (k, []))) hk,
    flipSiteAt_of_mem (y := (false, .address (m, []))) hm]
  rfl

/-! ## The polarised cut wiring at `X₀ ⊗ X₁^⊥`, as the flip of #312's `K_A` -/

/-- `X₀ ⊗ X₁^⊥`: a leaf of each sign. -/
abbrev Amixed : Formula := .tensor (.atom 0) (.negAtom 1)

/-- **#312's `K_A` at `X₀ ⊗ X₁^⊥`**, at `0` and `1`: one star per leaf route, both rays negative. -/
theorem cutWiring_mixed :
    cutWiring Amixed 0 1 =
      ofPairs [((false, .address (0, [.left])), (false, .address (1, [.left]))),
        ((false, .address (0, [.right])), (false, .address (1, [.right])))] := by
  rw [cutWiring_eq_ofPairs]
  rfl

/-- **Its negative leaves**: `X₁^⊥` at `0·r` and `X₀^⊥` at `1·l` (`A^⊥ = X₀^⊥ ⅋ X₁` at `1`); not
`X₀` at `0·l` or `X₁` at `1·r`. By computation. -/
theorem cutNegSites_mixed :
    ¬ cutNegSites Amixed 0 1 (.address (0, [.left])) ∧
      cutNegSites Amixed 0 1 (.address (1, [.left])) ∧
      cutNegSites Amixed 0 1 (.address (0, [.right])) ∧
      ¬ cutNegSites Amixed 0 1 (.address (1, [.right])) := by
  unfold cutNegSites
  decide

/-- **`K^pol_A` at `X₀ ⊗ X₁^⊥`**: `K_A` flipped at those leaves (`oneCutWiring_eq_flipAt`), one wire
of each kind, `[−(0·l)(X), +(1·l)(X)]` at `X₀` and `[+(0·r)(X), −(1·r)(X)]` at `X₁^⊥`. -/
theorem oneCutWiring_mixed :
    oneCutWiring Amixed 0 1 =
      ofPairs [((false, .address (0, [.left])), (true, .address (1, [.left]))),
        ((true, .address (0, [.right])), (false, .address (1, [.right])))] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cutNegSites_mixed
  rw [oneCutWiring_eq_flipAt, cutWiring_mixed, flipAt_ofPairs]
  simp only [List.map_cons, List.map_nil, flipPairAt]
  rw [flipSiteAt_of_not_mem h₁, flipSiteAt_of_mem h₂, flipSiteAt_of_mem h₃,
    flipSiteAt_of_not_mem h₄]
  rfl

/-! ## Against the premises: `tensorAxioms` and the identity on `X₀ ⊗ X₁` -/

/-- **`K^pol_A` at the cut on `X₀ ⊗ X₁`**, `A` at `3`, `A^⊥ = X₀^⊥ ⅋ X₁^⊥` at `4`: negative at the
leaves of `A`, positive at those of `A^⊥`. -/
theorem oneCutWiring_Acut :
    oneCutWiring Acut 3 4 =
      ofPairs [((false, .address (3, [.left])), (true, .address (4, [.left]))),
        ((false, .address (3, [.right])), (true, .address (4, [.right])))] := by
  have h : ¬ cutNegSites Acut 3 4 (.address (3, [.left])) ∧
      cutNegSites Acut 3 4 (.address (4, [.left])) ∧
      ¬ cutNegSites Acut 3 4 (.address (3, [.right])) ∧
      cutNegSites Acut 3 4 (.address (4, [.right])) := by
    unfold cutNegSites
    decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold oneCutWiring cutPairs
  simp only [Formula.leafRoutes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    cutPairAt, flipPairAt]
  rw [flipSiteAt_of_not_mem h₁, flipSiteAt_of_mem h₂, flipSiteAt_of_not_mem h₃,
    flipSiteAt_of_mem h₄]
  rfl

/-- **The left premise's polarised vehicle at `cutLeft`**: positive at the leaves `3·l` and `3·r`
of `A`, where `K^pol_A` is negative. -/
theorem left_oneVehicle :
    oneLinkingVehicle (tensorAxioms.links (cutLeft Γcut Δcut Acut)) =
      ofPairs [((true, .address (3, [.left])), (false, .address (0, []))),
        ((true, .address (3, [.right])), (false, .address (1, [])))] := by
  rw [oneLinkingVehicle_eq_ofPairs, left_links]
  rfl

/-- **The right premise's polarised vehicle at `cutRight`**: negative at the leaves `4·l` and `4·r`
of `A^⊥`, where `K^pol_A` is positive. -/
theorem right_oneVehicle :
    oneLinkingVehicle (idTensor.links (cutRight Γcut Δcut Acut)) =
      ofPairs [((true, .address (2, [.left])), (false, .address (4, [.left]))),
        ((true, .address (2, [.right])), (false, .address (4, [.right])))] := by
  rw [oneLinkingVehicle_eq_ofPairs, right_links]
  rfl

/-! ## The theorems at this cut -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`cut_execution` at the cut on `X₀ ⊗ X₁`**: `Ex(P ⊎ K^pol_A ⊎ Q)` presents the polarised
vehicle of a MIX-free derivation of `⊢ X₀^⊥, X₁^⊥, X₀ ⊗ X₁`. -/
theorem tensor_cut_execution :
    ∃ d₀ : Derivation (Γcut ++ Δcut), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU
        (compose (oneLinkingVehicle (tensorAxioms.links (cutLeft Γcut Δcut Acut)))
          (oneCutWiring Acut 3 4) (oneLinkingVehicle (idTensor.links (cutRight Γcut Δcut Acut))))
        selectStable).PresentationEquivalent d₀.oneVehicle :=
  cut_execution hMGU tensorAxioms ⟨trivial, trivial⟩ idTensor ⟨trivial, trivial⟩

/-- **`cut_execution_nets` at the same cut, for the proof nets given the other way round**:
`tensorAxioms`' net with its pairs reversed (`reversed`) and the identity's with `Xᵢ^⊥` first
(`flipped`), both `CorrectMLL` as `LinkEquiv` to a MIX-free derivation's linking, and oriented by
the theorem. -/
theorem tensor_cut_execution_nets :
    ∃ d₀ : Derivation (Γcut ++ Δcut), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU
        (compose (oneLinkingVehicle (moveLeft Γcut Δcut (orient (Acut :: Γcut) reversed)))
          (oneCutWiring Acut 3 4)
          (oneLinkingVehicle (moveRight Γcut Δcut (orient (Acut.dual :: Δcut) flipped))))
        selectStable).PresentationEquivalent d₀.oneVehicle := by
  have hL₁ : IsLinking (Acut :: Γcut) reversed := by unfold IsLinking; decide
  have hd₁ : JoinsDual (Acut :: Γcut) reversed :=
    joinsDual_of_linkEquiv reversed_linkEquiv tensorAxioms.joinsDual
  have hL₂ : IsLinking (Acut.dual :: Δcut) flipped := by unfold IsLinking; decide
  have hd₂ : JoinsDual (Acut.dual :: Δcut) flipped :=
    joinsDual_of_linkEquiv flipped_linkEquiv idTensor.joinsDual
  exact cut_execution_nets hMGU hL₁ hd₁
    (tensorAxioms.correctMLL_of_linkEquiv ⟨trivial, trivial⟩ hL₁ hd₁ reversed_linkEquiv) hL₂ hd₂
    (idTensor.correctMLL_of_linkEquiv ⟨trivial, trivial⟩ hL₂ hd₂ flipped_linkEquiv)

end TranscendentalSyntax.MLL.PolarisedCutExecutionExamples
