import Probe.RelocParLeft

/-!
# Probe: the axiom audit of track B's results

Every main result of `Probe/RelocParGluing.lean`, `Probe/RelocParRelocation.lean`,
`Probe/RelocParTransfer.lean`, `Probe/RelocParPartitions.lean` and `Probe/RelocParLeft.lean`
depends only on `propext`, `Classical.choice` and `Quot.sound`; `lake build Probe` prints the list
for each.
-/

open TranscendentalSyntax.MLL.SitePartition.RelocPar
open TranscendentalSyntax.MLL.LocalisedStellar.RelocPar

-- B1
#print axioms tree_fuse_union
#print axioms union_orth_fuseFamily
#print axioms union_orth_wit_par
#print axioms orth_wit_par_iff
#print axioms union_orth_rootPar
#print axioms union_orth_rootRight
#print axioms orth_empty_iff
#print axioms empty_orth_wit_literal
#print axioms empty_orth_wit_par_literals
#print axioms exists_site_of_orth_unionFamily
#print axioms partition_tree_par
#print axioms partition_tree_tensor
#print axioms not_tree_empty_empty
-- B2
#print axioms RouteCode.map_map
#print axioms RouteCode.movesBelow_to
#print axioms RouteCode.movesBelow_from
#print axioms image_par
#print axioms image_interp_par
#print axioms image_tests_par
#print axioms image_interp_parRight
#print axioms image_tests_parRight
#print axioms image_interp_parLeft
#print axioms image_tests_parLeft
#print axioms rootPar_eq_image
#print axioms rootParTests_eq_image
#print axioms rootRight_eq_image
#print axioms rootRightTests_eq_image
#print axioms rootLeftPar_eq_image
#print axioms rootLeftParTests_eq_image
#print axioms rootLeft_eq_image
#print axioms rootLeftTests_eq_image
#print axioms isNegativeLeaf_relocate
#print axioms rootParSign_relocate
-- B3
#print axioms rayRef_relocate_iff
#print axioms tree_relocate
#print axioms member_test_tree_image
#print axioms member_test_tree_rootPar
#print axioms member_test_tree_rootRight
#print axioms member_test_tree_rootLeft
#print axioms interface_tests_holdsSite
#print axioms interface_tests_starPartition_orth
#print axioms interface_rootPar
#print axioms interface_rootParDual
#print axioms testSide_rootPar
#print axioms tests_holdsSite_rootPar
#print axioms tests_starPartition_orth_rootPar
#print axioms member_facts_rootPar
#print axioms placedSign_eq_rootParSign
#print axioms signNormalForm_image
#print axioms signNormalForm_rootPar
#print axioms no_wrongSign_pair_rootPar
#print axioms unifiable_rightSign_pair_rootPar
#print axioms tests_starPartition_orth_rootRight
-- B3, partitions
#print axioms tree_comap
#print axioms wit_comap
#print axioms starPartition_relocate
#print axioms partition_tree_relocate
#print axioms partition_tree_rootRight
#print axioms partition_tree_rootLeft
-- L1–L3
#print axioms interface_pair
#print axioms interface_pairDual
#print axioms testSide_pair
#print axioms tests_holdsSite_pair
#print axioms tests_starPartition_orth_pair
#print axioms member_facts_pair
#print axioms member_test_tree_ofImage
#print axioms signNormalForm_ofImage
#print axioms no_wrongSign_pair_ofImage
#print axioms unifiable_rightSign_pair_ofImage
#print axioms placedSign_eq_rootLeftParSign
#print axioms rootLeftParSign_relocate
#print axioms interface_rootLeftPar
#print axioms interface_rootLeftParDual
#print axioms testSide_rootLeftPar
#print axioms tests_holdsSite_rootLeftPar
#print axioms tests_starPartition_orth_rootLeftPar
#print axioms member_facts_rootLeftPar
#print axioms member_test_tree_rootLeftPar
#print axioms signNormalForm_rootLeftPar
#print axioms no_wrongSign_pair_rootLeftPar
#print axioms unifiable_rightSign_pair_rootLeftPar
#print axioms tests_starPartition_orth_rootLeft
#print axioms tests_starPartition_orth_rootLeft_swap
#print axioms sequentSign_relocate_right
#print axioms sequentSign_relocate_left
#print axioms signNormalForm_rootRight
#print axioms signNormalForm_rootLeft
#print axioms no_wrongSign_pair_rootRight
#print axioms no_wrongSign_pair_rootLeft
#print axioms unifiable_rightSign_pair_rootRight
#print axioms unifiable_rightSign_pair_rootLeft
