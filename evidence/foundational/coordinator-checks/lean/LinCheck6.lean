import Probe.LinearCalculus
open TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.MLL.ProbeLinear
set_option pp.fullNames true in
#print DProv
#print GLinAxiom
#print glin
#print GLinProvCF
#check @linClasses_blockNet_iff
#check @blocks_lin_iff_glin
#check @linNet_gnetStatic
#check @exists_glin_net
#check @gLinAxiom_fuse
#check @GLinProvCF.mix
#check @gLinProvCF_of_derivation
#check @dProv_of_glin
#check @gLinProvCF_iff
#print axioms linNet_gnetStatic
#print axioms exists_glin_net
#print axioms GLinProvCF.mix
#print axioms gLinProvCF_of_derivation
#print axioms dProv_of_glin
#print axioms gLinProvCF_iff
#print axioms blocks_lin_iff_glin
