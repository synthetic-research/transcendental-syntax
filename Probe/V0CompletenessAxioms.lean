import Probe.V0Completeness

/-! Axioms of the headline facts of `Probe.V0Completeness`: each depends on `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open TranscendentalSyntax.MLL

-- A. The adapted switching tests are (V0) tests; one variable per star is not
#print axioms ProbeV0Completeness.wit_vtest
#print axioms ProbeV0Completeness.vtest_mem
#print axioms ProbeV0Completeness.vtestT_mem
#print axioms ProbeV0Completeness.vseq_mem
#print axioms ProbeV0Completeness.vseqT_mem
#print axioms ProbeV0Completeness.shared_not_test

-- B. Polarity is not recovered: `⊢ X₀^⊥ ⊗ X₀^⊥`
#print axioms ProbeV0Completeness.oneClass_addFree
#print axioms ProbeV0Completeness.osequent_Cnn
#print axioms ProbeV0Completeness.Lnn_linking
#print axioms ProbeV0Completeness.Lnn_not_joinsDual
#print axioms ProbeV0Completeness.Lnn_not_correctMLL

-- C–D. Typing under polarity (P2)
#print axioms ProbeV0Completeness.vehicle_preTest
#print axioms ProbeV0Completeness.vtestT_ray
#print axioms ProbeV0Completeness.joinsDual_of_osequent

-- E–F. The switching partition, from both tests
#print axioms ProbeV0Completeness.blocks_vtest
#print axioms ProbeV0Completeness.blocks_locatedTest
#print axioms ProbeV0Completeness.blocks_tests

-- G. Switching correctness under polarity (P1), and P3
#print axioms ProbeV0Completeness.strictOneP_of_osequent
#print axioms ProbeV0Completeness.correctMLL_of_osequent
#print axioms ProbeV0Completeness.completeness
#print axioms ProbeV0Completeness.osequent_iff
#print axioms ProbeV0Completeness.polarised_of_mixed
#print axioms ProbeV0Completeness.completeness_mixed

-- H. Balanced sequents: the polarity is recovered
#print axioms ProbeV0Completeness.formula_oneoff
#print axioms ProbeV0Completeness.seq_oneoff
#print axioms ProbeV0Completeness.no_neg_at_pos
#print axioms ProbeV0Completeness.polarised_of_balanced
#print axioms ProbeV0Completeness.balanced_of_joinsDual
#print axioms ProbeV0Completeness.completeness_balanced
#print axioms ProbeV0Completeness.Γp_balanced
#print axioms ProbeV0Completeness.Γp_rejected
