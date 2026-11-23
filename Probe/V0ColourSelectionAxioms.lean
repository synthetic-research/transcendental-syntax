import Probe.V0ColourSelection

/-! Axioms of the headline facts of `Probe.V0ColourSelection`: each depends on `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open TranscendentalSyntax.MLL

-- Q0: on `𝒰ᵒ`, all colours and the site colours give one semantics
#print axioms ProbeV0Colour.sameLinks_all
#print axioms ProbeV0Colour.OUall_eq
#print axioms ProbeV0Colour.OOneAll_eq
#print axioms ProbeV0Colour.onegAll_eq
#print axioms ProbeV0Colour.OΩall_eq
#print axioms ProbeV0Colour.ointerpAll_eq
#print axioms ProbeV0Colour.oitestsAll_eq
#print axioms ProbeV0Colour.osequentAll_eq
#print axioms ProbeV0Colour.oaxiomParAll_eq
#print axioms ProbeV0Colour.sequent_osequentAll
#print axioms ProbeV0Colour.identity_osequentAll
#print axioms ProbeV0Colour.typed_realisedAll
#print axioms ProbeV0Colour.mistyped_rejectedAll
-- Def 3.15, bracketed
#print axioms ProbeV0Colour.SharedStrict.weak
#print axioms ProbeV0Colour.Disjoint315.strict
#print axioms ProbeV0Colour.SharedStrict.mono
#print axioms ProbeV0Colour.SharedWeak.mono
#print axioms ProbeV0Colour.not_sharedWeak
#print axioms ProbeV0Colour.not_sharedWeak_none
-- in `𝒰ᵒ`, Def 5.14 holds at apart sites
#print axioms ProbeV0Colour.noLinkAcross_of_apart
#print axioms ProbeV0Colour.disjoint_of_apart
#print axioms ProbeV0Colour.tensor_operands_disjoint
#print axioms ProbeV0Colour.par_operands_disjoint
#print axioms ProbeV0Colour.conclusions_disjoint
#print axioms ProbeV0Colour.basis_disjoint
-- over all constellations, Def 5.14 fails at the axiom
#print axioms ProbeV0Colour.onegU_of_oneg
#print axioms ProbeV0Colour.junk_test
#print axioms ProbeV0Colour.junk_shares_member
#print axioms ProbeV0Colour.junk_shares_test
#print axioms ProbeV0Colour.member_shares_junk
#print axioms ProbeV0Colour.axiom_tests_not_disjoint
#print axioms ProbeV0Colour.axiom_members_not_disjoint
#print axioms ProbeV0Colour.atoms_tests_not_disjoint
#print axioms ProbeV0Colour.axiom_not_disjoint_all
#print axioms ProbeV0Colour.axiom_not_disjoint_sites
-- the joint universe of the axiom's two sites
#print axioms ProbeV0Colour.junk_joint_test
#print axioms ProbeV0Colour.freeTest_joint
#print axioms ProbeV0Colour.gen_joint
#print axioms ProbeV0Colour.freeTest_testU
#print axioms ProbeV0Colour.empty_testU
#print axioms ProbeV0Colour.wire_testU
#print axioms ProbeV0Colour.joint_axiom_not_disjoint
#print axioms ProbeV0Colour.wire_not_gpar
-- the selected-colour calibration
#print axioms ProbeV0Colour.selc_tests_not_disjoint
#print axioms ProbeV0Colour.selc_atoms_disjoint
-- Def 6.1's printed adapter
#print axioms ProbeV0Colour.printed_adapter_fails
-- address-disciplined colours
#print axioms ProbeV0Colour.addr_dual_site
#print axioms ProbeV0Colour.addr_noLinkAcross
#print axioms ProbeV0Colour.addr_disjoint
