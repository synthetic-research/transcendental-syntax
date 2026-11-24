import Probe.EmptyStar
import Probe.SequentTestSide
import Probe.SequentNoNegativeRay
import Probe.SequentLiteral
import Probe.SequentRightSignPairs
import Probe.SequentLinks
import Probe.SequentHoldsSite
import Probe.SequentStarPartition
import Probe.AssocBridges
import Probe.WeakSiteMatched
import Probe.ReflectionAcyclic
import Probe.PreservationTree
import Probe.ReflectionAcyclicLeft
import Probe.AssocCore
import Probe.AssocRight
import Probe.AssocLeft
import Probe.FormulaAssociativity
import Probe.TensorAssociativity
import Probe.BlockTrees
import Probe.ConnectivityLift
import Probe.BlockFactsBridge
import Probe.BlockAssociativity
import Probe.CutAcyclic
import Probe.CutOneClass
import Probe.CutClosure
import Probe.CutLinks
import Probe.PlacedPerm
import Probe.SignedSides
import Probe.ThreeMemberPartitions
import Probe.ThreeMembersAcyclic
import Probe.ThreeMembers
import Probe.TwoCutsClosure
import Probe.WiredCut
import Probe.WiredAssoc
import Probe.SemicategorySummary
import Probe.IdentityMorphismFails
import Probe.ExternalCoverage
import Probe.ExternalCoverageExamples
import Probe.NoIdentity
import Probe.AdmissibleMorphisms
import Probe.AdmissibleFixedPoints
import Probe.IdentityAdmissible
import Probe.AtomIdentities
import Probe.AdmissibleCategory
import Probe.CanonicalRetraction
import Probe.RetractionKernel
import Probe.MorphismDuality
import Probe.AdmissibleCuts
import Probe.CutDerivations
import Probe.CutDerivationVehicles
import Probe.CutDerivationExamples
import Probe.CutDerivationImage
import Probe.DefinableConditions
import Probe.ArrowNormalisation
import Probe.ArrowNormalisationLaws
import Probe.CutReductions

/-!
# Probe (research only, #58 C3): the axioms of the formula-associativity probes

`#print axioms` on every main result of the probes. Each should depend on `propext`,
`Classical.choice` and `Quot.sound` only: no `sorryAx` and no new axiom.
-/

open TranscendentalSyntax.MLL.ProbeFormulaAssociativity

/-! ## Stage 0: an empty star against the empty constellation -/

#print axioms emptyStar_singleClass
#print axioms empty_noClass
#print axioms not_emptyStar_presentationEquivalent_empty
#print axioms emptyStar_union_singleClass_iff
#print axioms empty_union_singleClass_iff
#print axioms execution_of_singleClass_of_linkable
#print axioms closedPair_execution
#print axioms closedPair_execution_XY
#print axioms closedPair_execution_union_singleClass_iff

/-! ## Stage 1: every member of a sequent is a test side -/

#print axioms placed_testSide
#print axioms sequent_testSide
#print axioms placed_memberSign_unique
#print axioms placed_memberSign_free

/-! ## Stage 2: no negative ray at a positive leaf, for every sequent member -/

#print axioms placed_no_negativeRay_at_atom
#print axioms sequent_no_negativeRay_at_atom
#print axioms no_negativeRay_at_atom_of_sequent

/-! ## Stage 3: (A4*), forcing at a leaf for every sequent member -/

#print axioms literalSign_dual_of_literalAt
#print axioms exists_payloadChange_tests_of_literalAt
#print axioms exists_placedPayloadChange
#print axioms exists_placedPayloadChange_of_literalAt
#print axioms placed_unifiable_of_literalAt
#print axioms sequent_unifiable_of_literalAt
#print axioms sequent_unifiable_of_isVertex
#print axioms sequent_unifiable_index_atom
#print axioms sequent_unifiable_index_negAtom

/-! ## Stage 4: (A4), right-sign pairs unify, for every sequent member -/

#print axioms eq_address_of_literalAt
#print axioms exists_tests_of_placedTests_rayRef
#print axioms placed_unifiable_index_negAtom
#print axioms placed_unifiable_rightSign_pair
#print axioms sequent_unifiable_rightSign_pair

/-! ## Stage 5: the links of a sequent member with a test of the sequent -/

#print axioms placed_no_negativeRay_of_placedSign
#print axioms placedTests_no_negativeRay
#print axioms placed_no_wrongSign_pair
#print axioms placed_links
#print axioms sequent_links
#print axioms placed_siteMatched
#print axioms sequent_siteMatched

/-! ## Stage 6: every star of a sequent member holds a site -/

#print axioms exists_placedSites_of_ne_nil
#print axioms rootPlacement_ne_nil
#print axioms placed_holdsSite
#print axioms sequent_holdsSite
#print axioms emptyStar_mem_sequent_nil
#print axioms not_empty_mem_sequent_nil
#print axioms sequent_nil_star_holds_no_site

/-! ## Stage 7: the star partition of a sequent member -/

#print axioms exists_dualWitFamily
#print axioms exists_placedTests_genericSide_of_dualWitFamily
#print axioms placed_starPartition_orth
#print axioms sequent_starPartition_orth
#print axioms not_orth_dualWitFamily_nil

/-! ## G1: bridges to track B's families at the root placement -/

#print axioms placedSites_rootPlacement_three
#print axioms placedSites_rootPlacement_three_left
#print axioms hasLeafSigns_rootPlacement_three
#print axioms dualWitFamily_rootPlacement_three
#print axioms dualWitFamily_rootPlacement_three_left
#print axioms orth_rootRightWitDual_of_dualWitFamily
#print axioms orth_rootLeftWitDual_of_dualWitFamily
#print axioms testFamily_rootPlacement_three
#print axioms orth_rootRightWit_of_testFamily
#print axioms orth_rootLeftWit_of_testFamily

/-! ## G2: site matching without duality -/

#print axioms weakSiteMatched_of_siteMatched
#print axioms WeakSiteMatched.side_of_dual
#print axioms WeakSiteMatched.dependencyAcyclic
#print axioms designated_links

/-! ## G3: the acyclicity of the reflection step -/

#print axioms testsRight_no_negativeRay
#print axioms reflection_dependencyAcyclic

/-! ## G4: the tree of the preservation step -/

#print axioms preservation_tree
#print axioms preservation_tree_left

/-! ## G3-left: the acyclicity of the reflection step, left bracketing -/

#print axioms dependencyAcyclic_of_tree
#print axioms no_negativeRay_disjointUnion
#print axioms rootLeftParTests_no_negativeRay
#print axioms thirdTests_no_negativeRay
#print axioms testsLeft_no_negativeRay
#print axioms testSide_testsLeft
#print axioms reflection_dependencyAcyclic_left
#print axioms reflection_dependencyAcyclic_left_swap

/-! ## The assembly: its generic core -/

#print axioms OneClassTree.of_presentationEquiv
#print axioms OneClassTree.supportBelow
#print axioms OneClassTree.solvable
#print axioms solvableForest_of_oneClassTree
#print axioms located_disjointUnion
#print axioms frozen_oneClassTree
#print axioms frozen_orthogonal
#print axioms frozen_universe
#print axioms frozen_mem
#print axioms orthogonal_of_frozen

/-! ## The assembly: the right bracketing (F1–F5) -/

#print axioms oneClassTree_member_placedTest
#print axioms rootPar_eq_neg
#print axioms rootRight_eq_neg
#print axioms located_right
#print axioms rootParTens_located
#print axioms noSelectedRay_right
#print axioms oneClassTree_right
#print axioms rootParTens_nonempty
#print axioms solvableForest_right
#print axioms frozen_mem_rootPar
#print axioms orthogonal_right
#print axioms sequent_subset_rootRight
#print axioms sequent_eq_rootRight

/-! ## The assembly: the left bracketing (F6) -/

#print axioms rootLeftPar_eq_neg
#print axioms rootLeft_eq_neg
#print axioms third_apart_rootLeftParSites
#print axioms located_left
#print axioms rootLeftParTens_located
#print axioms oneClassTree_left
#print axioms rootLeftParTens_nonempty
#print axioms solvableForest_left
#print axioms frozen_mem_rootLeftPar
#print axioms orthogonal_left
#print axioms sequent_subset_rootLeft
#print axioms sequent_eq_rootLeft

/-! ## The target (F7): the local par is associative on formulas -/

#print axioms rootRight_eq_rootLeft
#print axioms par_assoc
#print axioms rootRight_eq_sequent_eq_rootLeft

/-! ## The tensor, by duality -/

#print axioms neg_neg_tensor
#print axioms neg_neg_par
#print axioms tensor_eq_neg_par
#print axioms tensor_assoc

/-! ## The block decomposition: the placement partition theorem and the trees (A1) -/

open TranscendentalSyntax.MLL.ProbeBlockDecomposition

#print axioms dualWitFamily_basic
#print axioms exists_site_of_dualWitFamily
#print axioms exists_site_of_orth_dualWitFamily
#print axioms placed_partition_tree
#print axioms placed_partition_tree_append
#print axioms testFamily_union
#print axioms placedSites_append_apart
#print axioms placed_test_tree
#print axioms oneClassTree_placed
#print axioms PlacedBlockFacts.ne_nil
#print axioms dualWitFamily_union
#print axioms dualWitFamily_of_witDual
#print axioms dependencyAcyclic_blocks
#print axioms dependencyAcyclic_test_closure

/-! ## The block decomposition: the connectivity lift (A2) -/

#print axioms connected_of_contracted
#print axioms connected_of_frozen

/-! ## The block decomposition (A3), and its bridge to track B's block facts -/

#print axioms exists_placedTests_append
#print axioms placedTests_append_split
#print axioms placedTests_universe
#print axioms placedTests_inhabited
#print axioms par_placed_eq_neg
#print axioms par_subset_placed_append
#print axioms located_placed_append
#print axioms TranscendentalSyntax.MLL.ProbeBlockDecomposition.located_left
#print axioms TranscendentalSyntax.MLL.ProbeBlockDecomposition.located_right
#print axioms oneClassTree_blocks
#print axioms frozen_mem_left
#print axioms TranscendentalSyntax.MLL.ProbeBlockDecomposition.orthogonal_left
#print axioms oneClassTree_closure
#print axioms frozen_mem_right
#print axioms TranscendentalSyntax.MLL.ProbeBlockDecomposition.orthogonal_right
#print axioms placed_subset_par
#print axioms block_decomposition
#print axioms placedBlockFacts_of_placed
#print axioms placedBlockFacts_leaf
#print axioms placed_pair

/-! ## The block decomposition, for every bracketing (A4) -/

#print axioms placed_eq_iterPar
#print axioms iterPar_eq_of_placement_eq
#print axioms exists_bracketing
#print axioms sequent_eq_iterPar
#print axioms exists_sequent_eq_iterPar
#print axioms par_assoc_apart
#print axioms tensor_assoc_apart
#print axioms placedApart_root
#print axioms par_assoc_root
#print axioms tensor_assoc_root
#print axioms sequent_eq_rootRight'
#print axioms sequent_eq_rootLeft'

/-! ## The frozen cut: the cut union is acyclic (FC1) -/

open TranscendentalSyntax.MLL.ProbeFrozenCut

#print axioms forest_cut
#print axioms placed_partition_forest
#print axioms exists_dual_test_realising
#print axioms cut_tree_left
#print axioms cut_comp_orth
#print axioms cut_forest_right
#print axioms cut_dependencyAcyclic

/-! ## The frozen cut: the cut union is a one-class tree, and the closure (FC2, FC3, FC) -/

#print axioms TranscendentalSyntax.MLL.ProbeFrozenCut.oneClassTree_left
#print axioms cut_frozen_test
#print axioms cut_test_dual
#print axioms cut_contracted_oneClassTree
#print axioms cut_oneClassTree
#print axioms cut_closure
#print axioms cut_closure_nil
#print axioms cut_closure_left
#print axioms cut_closure_right

/-! ## The frozen cut: the designated pairs link (corollary) -/

#print axioms residual_ray
#print axioms cut_unifiable
#print axioms cut_linkedRefs

/-! ## The tree of three members with two cuts (T3) -/

#print axioms placedApart_of_snd_sublist
#print axioms placedApart_perm
#print axioms placedTests_perm
#print axioms placed_perm
#print axioms SignedSide.congr
#print axioms SignedSide.union
#print axioms signedSide_member
#print axioms signedSide_test
#print axioms signed_acyclic
#print axioms forest_cut_gen
#print axioms compose_right_object
#print axioms apart_of_snd_sublist
#print axioms cutInterface
#print axioms cut_comp_full
#print axioms wit_orth_dual
#print axioms three_members_forest
#print axioms three_members_acyclic
#print axioms residual_mem
#print axioms solvableForest_at
#print axioms three_members_lift
#print axioms three_members_oneClassTree
#print axioms three_members_oneClassTree'

/-! ## The closure of two cuts, and the wired cut (W) -/

#print axioms testSide_not_dual
#print axioms placed_not_dual
#print axioms rayRef_union_three
#print axioms three_members_linksAt
#print axioms two_cuts_staged
#print axioms two_cuts_coherent
#print axioms two_cuts_closure_contracted
#print axioms two_cuts_closure
#print axioms two_cuts_staged_equivalent
#print axioms wired_apart
#print axioms cutSites_eq
#print axioms wired_cut_closure
#print axioms wired_cut_staged
#print axioms wired_cut_staged_equivalent
#print axioms wired_cut_closure_nil
#print axioms wired_cut_naive
#print axioms naive_cut_repaired
#print axioms placed_links_reindex
#print axioms placed_links_cutLeft
#print axioms rightIndex_injective
#print axioms rightIndex_succ
#print axioms rootPlacement_rightIndex
#print axioms placed_links_cutRight
#print axioms cutSites_apart
#print axioms wired_cut_conservative
#print axioms wired_cut_vehicles

/-! ## The associativity of the wired cut -/

#print axioms frozenCut_congr
#print axioms placedApart_of_perm_sublist
#print axioms four_members_configurations
#print axioms four_members_assoc
#print axioms placed_wiring
#print axioms wiredCut_mem
#print axioms wiredCut_assoc
#print axioms wired_interfaces
#print axioms wiredCut_assoc_mem
#print axioms exWiredCut_equivalent
#print axioms exWiredCut_congr
#print axioms exWiredCut_assoc
#print axioms wiredCut_assoc_morphisms

/-! ## The semicategory of the wired cut, the summary (SC) -/

#print axioms IsMorphism.congr
#print axioms placedApart_of_snd_perm
#print axioms wiredCut_equivalent_simultaneous
#print axioms comp_closure
#print axioms comp_congr
#print axioms comp_assoc
#print axioms comp_independent_of_addresses
#print axioms semicategory_laws
#print axioms identity_law_fails
#print axioms identity_law_fails_sites
#print axioms relocation_law_fails
#print axioms relocation_law_fails_staged

/-! ## The identity law fails for morphisms (IC) -/

#print axioms twoVarStar_rayRef
#print axioms tensor_ne_child
#print axioms tensorPlacement_sites_iff
#print axioms tensorSign_a
#print axioms tensorSign_x
#print axioms tensorSign_y
#print axioms tensorTest_holds_both
#print axioms tensorTest_not_both
#print axioms twoVarStar_testSide
#print axioms twoVarStar_links
#print axioms twoVarStar_union_atMostOnePartner
#print axioms twoVarStar_union_acyclic
#print axioms twoVarStar_linked_a
#print axioms twoVarStar_linked_y
#print axioms twoVarStar_union_reach
#print axioms twoVarStar_union_solved
#print axioms twoVarStar_orthogonal
#print axioms twoVarStar_universe
#print axioms twoVarStar_mem
#print axioms TwoStars.of_presentationEquiv
#print axioms twoStars_mapRays_iff
#print axioms TwoStars.of_plainSite
#print axioms TwoStars.freeze_iff
#print axioms twoStars_of_classes
#print axioms identityComposite_rays
#print axioms identityComposite_linked_Y
#print axioms identityComposite_reach_Y
#print axioms identityComposite_not_reach
#print axioms identity_apart
#print axioms twoVarStar_isMorphism
#print axioms identityMorphism_isMorphism
#print axioms identityComposite_forest
#print axioms not_twoStars_twoVarStar
#print axioms twoStars_execution
#print axioms twoStars_composite
#print axioms twoStars_relocate_iff
#print axioms identity_law_fails_morphism
#print axioms identity_law_fails_morphism_self
#print axioms identity_law_fails_any_freezing

/-! ## External coverage (X1) -/

#print axioms HasSiteRay.mem
#print axioms hasSiteRay_disjointUnion
#print axioms hasSiteRay_freeze
#print axioms HasSiteRay.of_plainSite
#print axioms hasSiteRay_plainSite
#print axioms hasSiteRay_relocate
#print axioms HasSiteRay.of_contracted
#print axioms HasSiteRay.contracted
#print axioms hasSiteRay_frozenContraction
#print axioms hasSiteRay_frozenCut
#print axioms cut_solvableForest
#print axioms hasSiteRay_memberCut
#print axioms hasSiteRay_wiredCut
#print axioms hasSiteRay_exWiredCut
#print axioms hasSiteRay_wiredCut_left
#print axioms hasSiteRay_wiredCut_right
#print axioms leafSign_route
#print axioms leafCoverage_iff_starPartition
#print axioms leafCoverage_plainSite
#print axioms leafCoverage_relocate
#print axioms leafCoverage_output
#print axioms leafCoverage_input
#print axioms lost_rays
#print axioms lost_rayRef
#print axioms lost_star
#print axioms lost_links
#print axioms lost_partner
#print axioms lost_acyclic
#print axioms lost_no_class
#print axioms survival_needs_solvable

/-! ## Objects without identities (X2) -/

#print axioms wires_route
#print axioms hasSiteRay_ofPairs
#print axioms hasSiteRay_oneLinkingVehicle
#print axioms leafCoverage_etaWires_left
#print axioms leafCoverage_etaWires_right
#print axioms canonicalIdentity_isMorphism
#print axioms leafCoverage_canonicalIdentity_output
#print axioms leafCoverage_canonicalIdentity_input
#print axioms movesBelow_of_moves_pair
#print axioms leafCoverage_of_left_unit
#print axioms leafCoverage_of_right_unit
#print axioms exists_fresh_morphism
#print axioms IsLeftIdentity.leafCoverage_eq
#print axioms IsRightIdentity.leafCoverage_eq
#print axioms no_left_identity
#print axioms no_right_identity
#print axioms no_left_identity_of_missed
#print axioms no_right_identity_of_missed
#print axioms leafCoverage_twoVarStar
#print axioms no_left_identity_tensor
#print axioms twoVarStar_isMorphism_dual
#print axioms no_right_identity_par

/-! ## Admissible morphisms (I1) -/

#print axioms formulaSites_iff_route
#print axioms leafCoverage_iff_signProfile
#print axioms signProfile_plainSite
#print axioms signProfile_relocate
#print axioms signProfile_output
#print axioms signProfile_input
#print axioms admissibleAt_iff_signProfile
#print axioms admissibleAt_iff_leafSign
#print axioms admissibleAt_plainSite
#print axioms admissibleAt_relocate
#print axioms isAdmissible_iff_placedSign
#print axioms IsAdmissible.congr
#print axioms IsAdmissible.relocate
#print axioms admissibleAt_output
#print axioms admissibleAt_input
#print axioms isAdmissible_wiredCut_iff
#print axioms IsAdmissible.comp

/-! ## Fixed points of the canonical identities are admissible (I2) -/

#print axioms mem_wires_iff_route
#print axioms hasSiteRay_etaWires
#print axioms address_ne_of_apart
#print axioms route_eq_of_address
#print axioms admissibleAt_etaWires_left
#print axioms admissibleAt_etaWires_right
#print axioms canonicalIdentity_isAdmissible
#print axioms signProfile_of_left_unit
#print axioms signProfile_of_right_unit
#print axioms fixed_point_admissible_left
#print axioms fixed_point_admissible_right
#print axioms fixed_point_admissible
#print axioms IsLeftIdentity.signProfile_eq
#print axioms IsRightIdentity.signProfile_eq
#print axioms IsLeftIdentity.admissibleAt
#print axioms IsRightIdentity.admissibleAt
#print axioms AdmissibleAt.rays_unique

/-! ## The canonical identity on admissible morphisms (I3) -/

#print axioms rayRef_wiring
#print axioms exists_route_of_wiring
#print axioms dual_siteColours_iff
#print axioms exists_attached
#print axioms Attached.owner_even
#print axioms Attached.owner_odd
#print axioms rayRef_union_wiring
#print axioms siteRay_of_selected
#print axioms not_formulaSites_of_apart
#print axioms Attached.linked
#print axioms Attached.dual
#print axioms ofFamily_occurrences
#print axioms Attached.solution_even
#print axioms Attached.solution_odd
#print axioms Attached.solution_solves
#print axioms Attached.owner_eq_of_reach
#print axioms Attached.reach_owner
#print axioms Attached.star_variant
#print axioms Attached.owner_occurs
#print axioms Attached.contracted_equivalent
#print axioms map_eq_of_moves_self
#print axioms frozenCut_wiring_equivalent
#print axioms ofPairs_map_equivalent
#print axioms wires_eq_map
#print axioms etaWires_equivalent_wiring
#print axioms wiring_dual_equivalent
#print axioms canonicalIdentity_equivalent_wiring
#print axioms wiredCut_canonicalIdentity_left
#print axioms wiredCut_canonicalIdentity_right
#print axioms leftInvariant_iff
#print axioms rightInvariant_iff
#print axioms isAdmissible_iff_invariant
#print axioms canonicalIdentity_isLeftIdentity_iff
#print axioms canonicalIdentity_isRightIdentity_iff
#print axioms exists_isLeftIdentity_iff
#print axioms exists_isRightIdentity_iff

/-! ## Identities at the literals -/

#print axioms admissibleAt_atom
#print axioms admissibleAt_output_atom
#print axioms canonicalIdentity_isLeftIdentity_atom
#print axioms admissibleAt_input_negAtom
#print axioms canonicalIdentity_isRightIdentity_negAtom
#print axioms plainTerm_closedPayload
#print axioms subst_closedPayload
#print axioms unifiable_closedPayload_index
#print axioms not_unifiable_closedPayload_left
#print axioms closedTwoRay_mem
#print axioms inertStar_rayRef
#print axioms hasSiteRay_inertStar
#print axioms inertStar_unlinked
#print axioms inertStar_mem
#print axioms inertStar_isMorphism
#print axioms inertStar_isMorphism_dual
#print axioms not_admissibleAt_inertStar
#print axioms leafCoverage_inertStar
#print axioms no_left_identity_negAtom
#print axioms no_right_identity_atom

/-! ## The category of admissible morphisms (CAT) -/

#print axioms movesBelow_of_moves_four
#print axioms comp_relocate
#print axioms admissible_assoc
#print axioms admissible_unit_left
#print axioms admissible_unit_right
#print axioms addressed_laws
#print axioms tableIndex_of_getElem?
#print axioms tableIndex_injective
#print axioms tableReloc_movesBelow
#print axioms tableReloc_moves_two
#print axioms tableReloc_moves_four
#print axioms placedApart_roots
#print axioms relocate_eq_of_moves
#print axioms relocate_back
#print axioms rootOut_moves
#print axioms rootIn_moves
#print axioms rootComp_apart
#print axioms rootComp_mem
#print axioms rootComp_ident
#print axioms rootIdent_comp
#print axioms rootComp_congr
#print axioms rootComp_left_equivalent
#print axioms rootComp_right_equivalent
#print axioms rootComp_assoc
#print axioms admissible_category
#print axioms moves_comp_of_keeps
#print axioms exists_moves_apart
#print axioms exists_moves
#print axioms comp_root

/-! ## The canonical retraction -/

#print axioms admissibleAt_wiring
#print axioms wiring_wiring_equivalent
#print axioms frozenCut_wiring_wiring
#print axioms wiredCut_congr_equivalent
#print axioms wiredCut_canonicalIdentity_equivalent
#print axioms wiredCut_insert_identity
#print axioms identity_comp_isMorphism
#print axioms canonicalComposite_isMorphism
#print axioms canonicalComposite_isAdmissible
#print axioms canonicalComposite_congr
#print axioms canonicalComposite_equivalent
#print axioms canonicalComposite_fixed_iff
#print axioms canonicalComposite_idem
#print axioms canonicalComposite_comp
#print axioms rootComp_isMorphism
#print axioms isAdmissible_rootComp_iff
#print axioms rootIdent_isAdmissible
#print axioms rootComp_insert
#print axioms rootRetract_isAdmissible
#print axioms rootRetract_congr
#print axioms rootRetract_fixed_iff
#print axioms rootRetract_comp
#print axioms canonical_retraction

/-! ## What the canonical retraction forgets (K) -/

#print axioms rootComp_ident_comp
#print axioms rootComp_rootRetract_comp
#print axioms rootRetract_same_iff
#print axioms ident_comp_same_iff
#print axioms comp_ident_same_iff
#print axioms contextEquivalent_rootRetract
#print axioms same_rootRetract_of_contextEquivalent
#print axioms MapLaws.same_retract
#print axioms MapLaws.restrict
#print axioms MapLaws.factor_unique
#print axioms MapLaws.extend

/-! ## The duality of morphisms (D) -/

#print axioms isMorphism_dual_iff
#print axioms isAdmissible_dual_iff
#print axioms canonicalIdentity_dual_equivalent
#print axioms frozenCut_comm
#print axioms frozenCut_swap
#print axioms wiredCut_swap
#print axioms wiredCut_dual
#print axioms canonicalComposite_dual
#print axioms relocate_congr_of_moves
#print axioms rootSwap_moves
#print axioms rootDual_isMorphism
#print axioms rootDual_isAdmissible
#print axioms rootDual_rootDual
#print axioms rootDual_comp
#print axioms rootDual_ident
#print axioms rootDual_rootRetract
#print axioms morphism_duality
#print axioms admissible_duality

/-! ## The two cuts on an admissible interface (S) -/

#print axioms wiredCut_of_admissible_left
#print axioms wiredCut_of_admissible_right
#print axioms comp_of_admissible_output
#print axioms comp_of_admissible_input
#print axioms admissible_comp_cuts

/-! ## The interpretation of derivations with cut (E1) -/

open TranscendentalSyntax.MLL.ProbeDerivations

#print axioms admissibleAt_par_iff
#print axioms admissibleAt_tensor_iff
#print axioms admissibleAt_congr
#print axioms no_siteRay_of_apart
#print axioms admissibleAt_union_left
#print axioms admissibleAt_union_right
#print axioms placedApart_fresh
#print axioms placedApart_split
#print axioms admissibleAt_wiredCut_left
#print axioms admissibleAt_wiredCut_right
#print axioms CutDerivation.interp_sound
#print axioms moves_map_fst
#print axioms moves_take
#print axioms moves_drop
#print axioms moves_swapAt
#print axioms wiredCut_relocate_placed
#print axioms CutDerivation.interp_moves
#print axioms CutDerivation.interp_cut_independent

/-! ## The interpretations of derivations with cut are vehicles (E2) -/

#print axioms CutDerivation.toDerivation_mixFree
#print axioms CutDerivation.ofDerivation_cutFree
#print axioms CutDerivation.toDerivation_ofDerivation
#print axioms CutDerivation.ofDerivation_toDerivation
#print axioms oneLinkingVehicle_nil
#print axioms CutDerivation.interp_of_cutFree

/-! ## Cut-free forms (E3) -/

#print axioms links_moves
#print axioms relocate_links
#print axioms located_vehicle
#print axioms placed_links_vehicle
#print axioms execution_of_composes
#print axioms exists_composition
#print axioms mixFree_of_composes
#print axioms CutDerivation.CutFreeForm.mixFree
#print axioms CutDerivation.cutFreeForm_iff
#print axioms CutDerivation.exists_cutFreeForm
#print axioms wiredCut_vehicles
#print axioms CutDerivation.interp_of_cutFreeForm
#print axioms CutDerivation.exists_interp_vehicle
#print axioms CutDerivation.interp_equivalent_ofDerivation
#print axioms CutDerivation.interp_moves_equivalent
#print axioms CutDerivation.interp_cut_equivalent

/-! ## When two interpretations of derivations are equal (E4) -/

#print axioms plainSiteEquivalent_iff_of_not_plain
#print axioms vehicle_not_plain
#print axioms vehicles_plainSiteEquivalent_iff
#print axioms vehicles_equivalent_iff
#print axioms signedLinkEquiv_linking_iff
#print axioms CutDerivation.interp_same_iff
#print axioms CutDerivation.interp_equivalent_iff
#print axioms CutDerivation.interp_plainSiteEquivalent_iff
#print axioms CutDerivation.cutFreeForm_unique
#print axioms CutDerivation.interp_ofDerivation_same_iff

/-! ## Examples for the interpretation of derivations with cut (E4, E5) -/

#print axioms par_monotone
#print axioms iterPar_subset_placed
#print axioms exists_generic_placed
#print axioms admissibleAt_of_generic
#print axioms exists_admissible_placed
#print axioms exists_admissible_interp
#print axioms exists_admissible_morphism
#print axioms exists_admissible_arrow
#print axioms generic_not_vehicle
#print axioms generic_not_interp
#print axioms exists_admissible_not_interp
#print axioms CutDerivation.sequentBalance_eq_zero
#print axioms no_cutDerivation_atom
#print axioms oneRay_admissible_atom
#print axioms atom_admissible_not_derivable
#print axioms cutAxioms_cutFreeForm
#print axioms cutAxioms_interp_equivalent
#print axioms tensorOfAxioms_interp_not_same

/-! ## The image of the interpretation of derivations (E6) -/

#print axioms not_plain_of_plainSiteEquivalent
#print axioms plainSiteEquivalent_vehicle_iff
#print axioms linking_of_interp
#print axioms interp_of_linking
#print axioms interp_image_iff_of_balanced
#print axioms sequent_of_interp
#print axioms interp_iff_of_balanced
#print axioms CutDerivation.balanced
#print axioms interp_image_iff_of_derivable
#print axioms interp_image_iff_of_joinsDual
#print axioms no_cutDerivation_negAtomTensor
#print axioms interp_image_needs_balance

/-! ## The image, with admissibility, and the intrinsic form (E6) -/

#print axioms polarityOriented_of_admissible
#print axioms negLeavesLinking_not_admissible
#print axioms definable_iff
#print axioms wireShaped_of_vehicle
#print axioms exists_vehicle_of_wireShaped
#print axioms isLinking_of_admissible
#print axioms wireShaped_iff
#print axioms definable_iff_wireShaped
#print axioms negativePair_rayRef
#print axioms negativePair_mem
#print axioms negativePair_admissible
#print axioms sameSign_not_definable

/-! ## Normalisation of arrows (F) -/

open TranscendentalSyntax.MLL.ProbeNormalisation

#print axioms cutIdentity_isArrow
#print axioms cutIdentity_same
#print axioms normAt_isArrow
#print axioms admissibleAt_normAt
#print axioms hasSiteRay_normAt
#print axioms admissibleAt_normAt_iff
#print axioms normAt_equivalent
#print axioms normAt_same_iff
#print axioms normAt_idem
#print axioms normAt_congr
#print axioms normAt_congr_equivalent
#print axioms normAt_relocate
#print axioms normAt_level
#print axioms insert_identity_ctx
#print axioms normAt_wiredCut_left
#print axioms normAt_wiredCut_right
#print axioms wiredCut_normAt_left
#print axioms wiredCut_normAt_right
#print axioms normAt_comm
#print axioms normList_append
#print axioms normList_isArrow
#print axioms hasSiteRay_normList
#print axioms admissibleAt_normList_iff
#print axioms admissibleAt_normList
#print axioms normList_congr
#print axioms normList_congr_equivalent
#print axioms normList_equivalent
#print axioms normList_same_iff
#print axioms normList_idem
#print axioms normList_level
#print axioms normList_perm
#print axioms normList_relocate
#print axioms normList_wiredCut_left
#print axioms normList_wiredCut_right
#print axioms normList_same_norm
#print axioms norm_isArrow
#print axioms norm_isAdmissibleArrow
#print axioms norm_equivalent
#print axioms norm_same_iff
#print axioms norm_idem
#print axioms norm_congr
#print axioms norm_perm
#print axioms norm_relocate
#print axioms normList_cons_wiredCut_left
#print axioms normList_cons_wiredCut_right
#print axioms norm_wiredCut

/-! ## Normalisation of arrows: connectives, kernel, morphisms (F) -/

#print axioms cutIdentity_back
#print axioms frozenCut_bystander
#print axioms wiredCut_bystander
#print axioms normAt_union_left
#print axioms normAt_union_right
#print axioms three_children_apart
#print axioms placedApart_branch_three
#print axioms normAt_tensor
#print axioms placedApart_six
#print axioms normAt_par
#print axioms normList_union_left
#print axioms normList_union_right
#print axioms norm_tensor
#print axioms norm_par
#print axioms cutWith_congr
#print axioms cutWith_normList
#print axioms movesBelow_of_moves_self
#print axioms identityContexts_isContexts
#print axioms cutWith_identityContexts
#print axioms normList_same_iff_contexts
#print axioms norm_same_iff_contexts
#print axioms normAt_same_iff_contexts
#print axioms cutWith_norm
#print axioms same_norm_of_contexts
#print axioms identity_comp_same_normAt
#print axioms canonicalComposite_same_norm
#print axioms rootRetract_same_norm

/-! ## The three conditions of definability (E8) -/

#print axioms oneVehicle_admissible
#print axioms oneVehicle_iff_wireShaped
#print axioms definable_iff_oneVehicle
#print axioms CutDerivation.sequentIndexBalance_eq_zero
#print axioms no_cutDerivation_mistyped
#print axioms mistypedWire_admissible
#print axioms mistypedWire_wireShaped
#print axioms mistypedWire_not_mem
#print axioms generic_not_wireShaped
#print axioms membership_independent
#print axioms admissibility_independent
#print axioms wireShape_independent

/-! ## The cut reductions, on interpretations (E7) -/

#print axioms CutDerivation.interp_isArrow
#print axioms CutDerivation.interp_cut_at
#print axioms CutDerivation.interp_cast
#print axioms CutDerivation.interp_dualDual
#print axioms CutDerivation.interp_cut_comm
#print axioms CutDerivation.interp_cut_identity
#print axioms CutDerivation.interp_ax_exch
#print axioms CutDerivation.interp_ax
#print axioms CutDerivation.interp_cut_ax_atom
#print axioms CutDerivation.interp_cut_ax_negAtom
#print axioms CutDerivation.interp_ax_cut_atom
#print axioms CutDerivation.interp_ax_cut_negAtom
#print axioms CutDerivation.interp_cut_par_tensor
#print axioms CutDerivation.interp_cut_tensor_par
#print axioms CutDerivation.interp_front
#print axioms CutDerivation.interp_cut_par
#print axioms CutDerivation.interp_cut_exch
#print axioms CutDerivation.interp_cut_tensor_left
#print axioms CutDerivation.interp_cut_tensor_right
#print axioms CutDerivation.interp_cut_cut_left
#print axioms CutDerivation.interp_cut_cut_right
#print axioms CutDerivation.same_iff
#print axioms CutDerivation.Same.par
#print axioms CutDerivation.Same.tensor
#print axioms CutDerivation.Same.exch
#print axioms CutDerivation.Same.cut
