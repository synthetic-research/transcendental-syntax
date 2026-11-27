import Probe.LinearPairings
open TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.MLL.ProbeLinear
open TranscendentalSyntax.MLL.LocalisedStellar.SitePartition (Forest Tree Orth DualWitFamily blockCount edgeCount)
#check @forest_count_le
#check @connected_of_forest_count
#check @tree_iff_forest_count
#print pairPart
#check @isPart_pairPart
#check @pairPart_le_starPartition
#check @pairPart_linking
#check @linMember_pairing_forest
#check @linMember_iff_forest_count
#check @starCount_eq_one_of_noTensor
#check @review19_example
#print GShape
#print DualWitFamily
#print Forest
#print Tree
#print LinMember
#print fusedSequent
#print axioms forest_count_le
#print axioms connected_of_forest_count
#print axioms tree_iff_forest_count
#print axioms isPart_pairPart
#print axioms pairPart_le_starPartition
#print axioms pairPart_linking
#print axioms linMember_pairing_forest
#print axioms linMember_iff_forest_count
#print axioms starCount_eq_one_of_noTensor
#print axioms review19_example
#print axioms pairPart_splitStars
