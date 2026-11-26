import Probe.LinearCalculus
import Probe.ErasedSeparation

/-!
# Research probe (#58, C3): the axioms of the linear sector's headlines

**Never merged into main.** Each headline of the probe, with `#print axioms`: every one uses at most
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace TranscendentalSyntax.MLL.ProbeLinear

-- Item 1: the definitions, and closure under `~E`.
#print axioms LinClasses.of_presentationEquivalent
#print axioms LinMember.of_erasedEquivalent
#print axioms linNet_iff_linMember

-- Item 2: the colour trees (H9/H12), and M2.4.
#print axioms orthogonal_colourTreeTest_iff_split
#print axioms colourTreeTest_universe
#print axioms linMember_iff
#print axioms linMember_iff_neg
#print axioms linMember_eq_neg
#print axioms linMember_biorthogonal

-- Item 3: closure under the wired cut (M2.8), by the charge count.
#print axioms wire_signs_opposite
#print axioms compAll_balanced
#print axioms compAll_ends_balanced
#print axioms fusion_count_balanced
#print axioms no_output_class_of_all_ends
#print axioms linClasses_blockNet_of_balanced
#print axioms linMember_wiredCut

-- Item 4: the five composition entries on the linear sector, as restrictions of `NetP`'s.
#print axioms linNet_fuse
#print axioms linNet_act
#print axioms linNet_identity
#print axioms linClasses_of_wireShaped
#print axioms linP_rightStarUnits
#print axioms linE_netPToE
#print axioms linCompP_eq_netCompE

-- Item 5: the forgetful map from linear arrows to their pairings.
#print axioms forest_count_le
#print axioms connected_of_forest_count
#print axioms tree_iff_forest_count
#print axioms isPart_pairPart
#print axioms pairPart_le_starPartition
#print axioms pairPart_linking
#print axioms linMember_pairing_forest
#print axioms linMember_iff_forest_count
#print axioms starCount_eq_one_of_noTensor
#print axioms fusedStar_linMember
#print axioms pairPart_splitStars
#print axioms splitStars_not_placed
#print axioms review19_example

-- Item 6: the calculus G_lin, the static correspondence restricted to it, and its provability.
#print axioms linEntries_congr
#print axioms linClasses_blockNet_iff
#print axioms blocks_lin_iff_glin
#print axioms linNet_gnetStatic
#print axioms exists_glin_net
#print axioms gLinAxiom_fuse
#print axioms GLinProvCF.mix
#print axioms gLinProvCF_of_derivation
#print axioms dProv_of_linear
#print axioms dProv_of_glin
#print axioms gLinProvCF_iff

-- Item 7 (review 20): M2.9, `~E` is complete on the sign-tested sector.
#print axioms pairPart_presentationEquivalent
#print axioms presentationEquivalent_of_partitions
#print axioms erasedEquivalent_iff_partitions
#print axioms tree_tqPart
#print axioms LeafPart.orthogonal_colourTree
#print axioms LeafPart.frame_colourTree_not_finiteClasses
#print axioms LeafPart.not_orthogonal_colourTree
#print axioms exists_test_of_starPartition
#print axioms exists_test_of_pairPart
#print axioms erasedEquivalent_iff_orthogonal

end TranscendentalSyntax.MLL.ProbeLinear
