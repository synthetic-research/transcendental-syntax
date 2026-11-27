import Probe.LinearAxioms
open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.SourceStellar TranscendentalSyntax.MLL.SitePartition TranscendentalSyntax.MLL.LocalisedStellar.CompositionExecution TranscendentalSyntax.MLL.ProbeLinear
set_option pp.proofs false
#check @wire_signs_opposite
#check @compAll_balanced
#check @compAll_ends_balanced
#check @fusion_count_balanced
#check @no_output_class_of_all_ends
#check @linClasses_blockNet_of_balanced
#check @linMember_wiredCut
#print compAll
