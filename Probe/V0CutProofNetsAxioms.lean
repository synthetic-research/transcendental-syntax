import Probe.V0CutProofNets

/-! Axioms of the headline facts of `Probe.V0CutProofNets`: each depends on `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open TranscendentalSyntax.MLL

-- The premises at C1's placements
#print axioms ProbeV0CutProofNets.links_cutLeft
#print axioms ProbeV0CutProofNets.links_cutRight
#print axioms ProbeV0CutProofNets.perm_orient
#print axioms ProbeV0CutProofNets.perm_cutLeft
#print axioms ProbeV0CutProofNets.perm_cutRight

-- R1: the cut of two proof nets
#print axioms ProbeV0CutProofNets.cut_execution_nets
#print axioms ProbeV0CutProofNets.cut_osequent_nets
