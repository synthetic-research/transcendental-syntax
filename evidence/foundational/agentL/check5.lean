import Probe.LinearAxioms
open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.SourceStellar TranscendentalSyntax.MLL.SitePartition TranscendentalSyntax.MLL.LocalisedStellar.CompositionExecution TranscendentalSyntax.MLL.ProbeLinear
set_option pp.proofs false
#check @linNet_fuse
#check @linNet_act
#check @linNet_identity
#check @linP_rightStarUnits
#check @linE_netPToE
#check @linCompP_eq_netCompE
#check @forest_count_le
#check @tree_iff_forest_count
#check @pairPart_linking
#check @linMember_pairing_forest
#check @linMember_iff_forest_count
#check @starCount_eq_one_of_noTensor
#check @review19_example
#print pairPart
#print axioms connected_of_forest_count
#print axioms pairPart_le_starPartition
#print axioms linMember_pairing_forest
#print axioms linMember_iff_forest_count
#print axioms starCount_eq_one_of_noTensor
