import Probe.LinearAxioms
open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.SourceStellar TranscendentalSyntax.MLL.SitePartition TranscendentalSyntax.MLL.LocalisedStellar.CompositionExecution TranscendentalSyntax.MLL.ProbeLinear
set_option pp.proofs false
#print LinEntries
#print GLinAxiom
#check @linClasses_blockNet_iff
#check @blocks_lin_iff_glin
#check @linNet_gnetStatic
#check @exists_glin_net
#check @gLinProvCF_iff
#print GLinProvCF
#print DProv
#print axioms linClasses_blockNet_iff
#print axioms gLinProvCF_of_derivation
