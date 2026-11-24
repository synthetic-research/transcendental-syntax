import Probe.BlockDecomposition

/-!
# Probe (research only, #58 C3): track B's block facts fill the block-decomposition hypotheses

Stage A3 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`), its
bridge to track B. For a bracketing `b` of an apart placement whose block decomposition holds
(`placed b.placement = b.iterPar`, the induction hypothesis of the assembly), track B's
`block_member_test_tree`, `block_testSide`, `block_signNormalForm` and
`block_tests_starPartition_orth` (`Probe.BlockFacts`) are the fields of `PlacedBlockFacts`
(`placedBlockFacts_of_placed`). So the hypotheses of `block_decomposition` are exactly what track B
proves; the induction on the bracketing (stage A4) is not done here.

- **One formula** (`placedBlockFacts_leaf`): a leaf bracketing, whose block decomposition is
  `Bracketing.placed_leaf`, has the block facts.
- **Two formulas at apart addresses** (`placed_pair`): their placement is the local par of their
  interpretations, under `hMGU` alone, from the block decomposition at two leaves. A consistency
  check: at the roots the model has this without `hMGU` (`LocalisedStellar.sequent_two`, since the
  closure of one formula's tests is the tests themselves).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (Bracketing block_member_test_tree block_testSide
  block_signNormalForm block_tests_starPartition_orth)

/-! ## The bridge -/

section Bridge

/-- **Track B's block facts fill `PlacedBlockFacts`**, for a bracketing `b` of an apart placement
whose block decomposition holds. -/
theorem placedBlockFacts_of_placed (b : Bracketing) (hap : PlacedApart b.placement)
    (hb : placed b.placement = b.iterPar) : PlacedBlockFacts b.placement b where
  placement := rfl
  tree hΨ hu := block_member_test_tree rfl hap hb hΨ hu
  side hu := block_testSide rfl hap hb hu
  signNormalForm := block_signNormalForm rfl hap hb
  starPartition_orth hN _ hu := block_tests_starPartition_orth rfl hap hb hN hu

/-- **A leaf bracketing has the block facts** of its one-formula placement. -/
theorem placedBlockFacts_leaf (C : Formula) (w : SequentVertex) :
    PlacedBlockFacts [(C, w)] (Bracketing.leaf C w) :=
  placedBlockFacts_of_placed (.leaf C w) (List.pairwise_singleton _ _)
    (BlockFacts.Bracketing.placed_leaf C w)

end Bridge

/-! ## Two formulas -/

section Pair

/-- **Two formulas at apart addresses**: their placement is the local par of their
interpretations, under `hMGU`, from the block decomposition at two leaves. -/
theorem placed_pair (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {C₁ C₂ : Formula} {w₁ w₂ : SequentVertex} (h : PlacedApart [(C₁, w₁), (C₂, w₂)]) :
    placed [(C₁, w₁), (C₂, w₂)] =
      par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂) := by
  have e := block_decomposition hMGU (Θ₁ := [(C₁, w₁)]) (Θ₂ := [(C₂, w₂)]) h
    (placedBlockFacts_leaf C₁ w₁) (placedBlockFacts_leaf C₂ w₂)
  rw [BlockFacts.placedSites_singleton, BlockFacts.placedSites_singleton,
    BlockFacts.placed_singleton, BlockFacts.placed_singleton] at e
  exact e

end Pair

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
