import Probe.V0SequentSoundness

/-! Axioms of the headline facts of `Probe.V0SequentSoundness` and of the two `OU`-free modules it
uses, `Probe.MLLSequentPartitions` (G1) and `Probe.OrientedSolving` (G4): each depends on
`propext`, `Classical.choice` and `Quot.sound` only. -/

open TranscendentalSyntax.MLL

#print axioms ProbeMLLSequentPartitions.links_tree
#print axioms ProbeMLLSequentPartitions.linking_tree
#print axioms ProbeMLLSequentPartitions.tensor_step
#print axioms ProbeMLLSequentPartitions.par_orth_split
#print axioms ProbeMLLSequentPartitions.ax_tree
#print axioms ProbeOrientedSolving.solve_oriented
#print axioms ProbeOrientedSolving.not_feeds_upstream
#print axioms ProbeV0SequentSoundness.seqTest_facts
#print axioms ProbeV0SequentSoundness.vehicle_vside
#print axioms ProbeV0SequentSoundness.vehicle_blocks
#print axioms ProbeV0SequentSoundness.twoSided_vt
#print axioms ProbeV0SequentSoundness.free_seq
#print axioms ProbeV0SequentSoundness.wire_free
#print axioms ProbeV0SequentSoundness.test_free
#print axioms ProbeV0SequentSoundness.union_oneClass
#print axioms ProbeV0SequentSoundness.sequent_osequent
#print axioms ProbeV0SequentSoundness.osequent_of_equiv
#print axioms ProbeV0SequentSoundness.typed_osequent_seq
#print axioms ProbeV0SequentSoundness.nested_osequent_seq
#print axioms ProbeV0SequentSoundness.etaDer_links
#print axioms ProbeV0SequentSoundness.eta_vehicle
#print axioms ProbeV0SequentSoundness.identity_osequent_seq
#print axioms ProbeV0SequentSoundness.correctMLL_osequent
