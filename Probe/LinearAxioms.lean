import Probe.LinearTests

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

end TranscendentalSyntax.MLL.ProbeLinear
