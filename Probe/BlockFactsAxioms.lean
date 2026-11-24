import Probe.BlockFacts

/-!
# Probe (blocks, #58 C3): checks and the axiom audit of the block facts

The general bracketing objects agree, by definition, with the earlier root-placement instances of
track B (`rootPar`, `rootRight`, `rootLeft` and their witness families), and the identification
hypothesis of the block facts holds for a single formula (`placed_singleton`). Every main result
of `Probe/Bracketing.lean`, `Probe/BlockFactsRelocation.lean` and `Probe/BlockFacts.lean` depends
only on `propext`, `Classical.choice` and `Quot.sound`; `lake build Probe` prints the list for
each.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

open SitePartition.RelocPar (rootParWit rootRightWit rootRightWitDual)

variable (C₁ C₂ C₃ : Formula)

/-- **The par of `C₂` at `(1, [])` and `C₃` at `(2, [])` is `P₂₃`.** -/
example : (Bracketing.node (.leaf C₂ (1, [])) (.leaf C₃ (2, []))).iterPar = RelocPar.rootPar C₂ C₃ :=
  rfl

example : (Bracketing.node (.leaf C₂ (1, [])) (.leaf C₃ (2, []))).wit = rootParWit C₂ C₃ := rfl

/-- **The right bracketing of the root placement is `rootRight`, with its witness families.** -/
example : (Bracketing.node (.leaf C₁ (0, [])) (.node (.leaf C₂ (1, [])) (.leaf C₃ (2, [])))).iterPar =
    RelocPar.rootRight C₁ C₂ C₃ := rfl

example : (Bracketing.node (.leaf C₁ (0, [])) (.node (.leaf C₂ (1, [])) (.leaf C₃ (2, [])))).wit =
    rootRightWit C₁ C₂ C₃ := rfl

example : (Bracketing.node (.leaf C₁ (0, [])) (.node (.leaf C₂ (1, [])) (.leaf C₃ (2, [])))).witDual =
    rootRightWitDual C₁ C₂ C₃ := rfl

/-- **The left bracketing of the root placement is `rootLeft`.** -/
example : (Bracketing.node (.node (.leaf C₁ (0, [])) (.leaf C₂ (1, []))) (.leaf C₃ (2, []))).iterPar =
    RelocPar.rootLeft C₁ C₂ C₃ := rfl

/-- **Both bracketings have the root placement as their placement.** -/
example : (Bracketing.node (.leaf C₁ (0, [])) (.node (.leaf C₂ (1, [])) (.leaf C₃ (2, [])))).placement =
    rootPlacement [C₁, C₂, C₃] 0 := rfl

example : (Bracketing.node (.node (.leaf C₁ (0, [])) (.leaf C₂ (1, []))) (.leaf C₃ (2, []))).placement =
    rootPlacement [C₁, C₂, C₃] 0 := rfl

/-- **The identification hypothesis holds for a single formula.** -/
example (w : SequentVertex) :
    placed (Bracketing.leaf C₁ w).placement = (Bracketing.leaf C₁ w).iterPar :=
  Bracketing.placed_leaf C₁ w

end TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

open TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

-- Probe/Bracketing.lean
#print axioms placedSites_singleton
#print axioms placedSites_append
#print axioms Bracketing.sites_eq_placedSites
#print axioms Bracketing.sites_apart
#print axioms Bracketing.iterPar_sub
#print axioms Bracketing.placement_ne_nil
#print axioms placed_singleton
#print axioms Bracketing.placed_leaf
#print axioms placedSign_append
#print axioms Bracketing.leafSigns_placedSign
-- Probe/BlockFactsRelocation.lean
#print axioms swapAddr_swapAddr
#print axioms swapReloc_movesBelow
#print axioms swapReloc_fix
#print axioms Bracketing.reloc_fix
#print axioms Bracketing.reloc_region
#print axioms Bracketing.reloc_map_map
#print axioms Bracketing.movesLeaves_reloc
#print axioms Bracketing.fits_of_placedApart
#print axioms Bracketing.fits_source
#print axioms imageSites_formula
#print axioms image_interp_formula
#print axioms image_tests_formula
#print axioms placedSign_relocate
#print axioms Bracketing.iterPar_eq_image
#print axioms Bracketing.tests_eq_image
#print axioms Bracketing.imageSites_blockReloc
#print axioms Bracketing.placedSign_blockReloc
#print axioms Bracketing.blockReloc_map_map
-- Probe/BlockFacts.lean
#print axioms Bracketing.interface
#print axioms Bracketing.exists_witness_starPartition
#print axioms Bracketing.onSites_wit
#print axioms Bracketing.onSites_witDual
#print axioms Bracketing.keys_bounded
#print axioms Bracketing.member_test_tree
#print axioms Bracketing.testSide
#print axioms Bracketing.tests_holdsSite
#print axioms Bracketing.tests_starPartition_orth
#print axioms Bracketing.signNormalForm
#print axioms Bracketing.no_wrongSign_pair
#print axioms Bracketing.unifiable_rightSign_pair
#print axioms Bracketing.tests_starPartition_orth_node
#print axioms wit_comap_formula
#print axioms witDual_comap_formula
#print axioms Bracketing.partition_tree_node
#print axioms placedSites_eq_sites
#print axioms block_member_test_tree
#print axioms block_testSide
#print axioms block_testSide_of_leafSigns
#print axioms block_tests_holdsSite
#print axioms block_signNormalForm
#print axioms block_no_wrongSign_pair
#print axioms block_unifiable_rightSign_pair
#print axioms block_tests_starPartition_orth
#print axioms block_keys_bounded
#print axioms placedSign_append_left
#print axioms placedSign_append_right
