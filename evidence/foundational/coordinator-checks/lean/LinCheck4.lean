import Probe.LinearComposition
open TranscendentalSyntax.MLL TranscendentalSyntax.MLL.LocalisedStellar TranscendentalSyntax.MLL.ProbeLinear
open TranscendentalSyntax.MLL.LocalisedStellar.GNetStaticComposition TranscendentalSyntax.MLL.LocalisedStellar.CompositionExecution
#check @linP
#check @linNet_fuse
#check @linNet_act
#check @linNet_identity
#check @linP_rightStarUnits
#check @linE_netPToE
#check @linCompP_eq_netCompE
#check @fuseClosed
#check @actClosed
example : RightStarPolycategoryUnits Formula.dual LinNetP (linActP actClosed) (linCompP ?m fuseClosed) linIdentP := linP_rightStarUnits ?m fuseClosed actClosed
#print axioms linNet_fuse
#print axioms linNet_act
#print axioms linNet_identity
#print axioms linP_rightStarUnits
#print axioms linE_netPToE
#print axioms linCompP_eq_netCompE
