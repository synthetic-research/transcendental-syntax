import Probe.LinearComposition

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

end TranscendentalSyntax.MLL.ProbeLinear
