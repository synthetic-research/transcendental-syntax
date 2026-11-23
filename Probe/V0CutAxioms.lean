import Probe.V0Cut

/-! Axioms of the headline facts of `Probe.V0Cut`: each depends on `propext`, `Classical.choice`
and `Quot.sound` at most. -/

open TranscendentalSyntax.MLL

-- C1: the polarised cut of two MIX-free derivations
#print axioms ProbeV0Cut.flipAt_ofPairs
#print axioms ProbeV0Cut.pairReduces_flipSP
#print axioms ProbeV0Cut.vertexEdges_map_flipSP
#print axioms ProbeV0Cut.oneCutWiring_eq_flipAt
#print axioms ProbeV0Cut.oneCompositePairs_eq
#print axioms ProbeV0Cut.mixFree_of_cut
#print axioms ProbeV0Cut.flipped_vehicle
#print axioms ProbeV0Cut.cut_execution
#print axioms ProbeV0Cut.cut_osequent

-- C1(b): what the library's semantic route asks, read in (V0)
#print axioms ProbeV0Cut.not_flipClosed_OΩ
#print axioms ProbeV0Cut.OΩ_not_located
#print axioms ProbeV0Cut.oneCutWiring_eta
#print axioms ProbeV0Cut.oneCutWiring_osequent
#print axioms ProbeV0Cut.oneComposite_atMostOnePartner

-- C2: the cut rule for arbitrary members fails as stated
#print axioms ProbeV0Cut.empty_oplaced_negAtom
#print axioms ProbeV0Cut.wire_oplaced
#print axioms ProbeV0Cut.oneCutWiring_negAtom
#print axioms ProbeV0Cut.naive_cut_fails

-- C3: the axiom–cut step as two wire fusions
#print axioms ProbeV0Cut.axIdent_X
#print axioms ProbeV0Cut.axCut_fusion₁
#print axioms ProbeV0Cut.axCut_fusion₂
#print axioms ProbeV0Cut.axCut_singleClass_iff
#print axioms ProbeV0Cut.axCut_fused_ref
#print axioms ProbeV0Cut.axCut_fusionK
#print axioms ProbeV0Cut.axCut_fusionAx
#print axioms ProbeV0Cut.axCut_orders_agree
