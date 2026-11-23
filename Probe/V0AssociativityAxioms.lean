import Probe.V0Associativity

/-! Axioms of the headline facts of `Probe.V0Associativity`: each depends on `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open TranscendentalSyntax.MLL

-- The black hole
#print axioms ProbeV0Assoc.no_vertex_at_hole
#print axioms ProbeV0Assoc.hole_noClass
#print axioms ProbeV0Assoc.hole_side_noClass
#print axioms ProbeV0Assoc.hole_test

-- At the formula's own sites, every test is one star
#print axioms ProbeV0Assoc.test_one_star

-- Closure at a formula's sites does not extend
#print axioms ProbeV0Assoc.closure_not_extend
#print axioms ProbeV0Assoc.tensor_closure_not_local
#print axioms ProbeV0Assoc.tensor_closure_not_local_here
#print axioms ProbeV0Assoc.hBC_fails
#print axioms ProbeV0Assoc.extend_of_eliminable
#print axioms ProbeV0Assoc.not_eliminable
#print axioms ProbeV0Assoc.closure_extension_fails

-- What holds: the iterated local par lies in `osequent`
#print axioms ProbeV0Assoc.right_subset_osequent
#print axioms ProbeV0Assoc.left_subset_osequent
#print axioms ProbeV0Assoc.osequent_two

-- Associativity fails on behaviours at apart sites
#print axioms ProbeV0Assoc.emptyB_none
#print axioms ProbeV0Assoc.inner_tensor_sides
#print axioms ProbeV0Assoc.tensor_not_assoc
#print axioms ProbeV0Assoc.par_not_assoc
