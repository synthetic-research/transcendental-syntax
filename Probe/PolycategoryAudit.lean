import Lean
import Probe.MultiplicativeRetraction
import Probe.PolycategoryClosed
import Probe.PolycategoryExamples
import Probe.PolycategoryLists
import Probe.PolycategoryNets
import Probe.PolycategoryQuotient
import Probe.PolycategoryStar
import Probe.PolycategoryCountExamples
import Probe.PolycategoryPairing
import Probe.PolycategoryKernelStar
import Probe.PolycategoryPaddedVehicle
import Probe.PolycategoryErasedCut
import Probe.PolycategoryUnsharedVehicle
import Probe.PolycategoryAtomicTests
import Probe.PolycategoryColourTests
import Probe.PolycategoryTensorTests
import Probe.PolycategorySignTest
import Probe.PolycategoryAdmissibleTests
import Probe.PolycategoryCoverageTests
import Probe.PolycategoryCutClosure
import Probe.PolycategoryGraded
import Probe.PolycategoryGradedStar
import Probe.PolycategoryVarMembers
import Probe.PolycategoryProfiles
import Probe.ConflictPreservation
import Probe.PolycategoryGenAxioms
import Probe.PolycategoryGenProvability
import Probe.PolycategoryFusedBlocks
import Probe.PolycategoryInterpStars
import Probe.PolycategoryTensorRule
import Probe.PolycategoryVarClasses
import Probe.PolycategoryErasedStar
import Probe.PolycategoryRepresentation
import Probe.PolycategoryGNetStar
import Probe.PolycategoryGNetFusion
import Probe.PolycategoryNetInterp
import Probe.PolycategoryEmergence
import Probe.PolycategorySwitching
import Probe.PolycategorySwitchingPartition
import Probe.PolycategoryCells
import Probe.PolycategoryCellNet
import Probe.PolycategorySequentialisation
import Probe.PolycategoryProofIdentity
import Probe.PolycategoryCorrespondence
import Probe.PolycategoryStaticNet
import Probe.PolycategoryStaticCorrectness
import Probe.PolycategoryAtomicMerge
import Probe.PolycategoryStaticFusionDefs
import Probe.PolycategoryCutReductionDefs
import Probe.PolycategoryCutReduction
import Probe.PolycategoryStaticFusion
import Probe.PolycategoryFusionExecution
import Probe.PolycategoryStaticNetCuts
import Probe.PolycategoryFusionClosure
import Probe.PolycategoryCompositionThreeWay

/-!
# Probe (research only, #58 C3): axiom audit of the polycategory probes (track P)

Building this module audits every declaration of the modules listed in `audited`: the axioms each
declaration depends on are read with `Lean.collectAxioms`, and the build fails if any is outside
`propext`, `Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both introduce such an
axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.MultiplicativeCut, `Probe.MultiplicativeRetraction,
    `Probe.PolycategoryArrows, `Probe.PolycategoryLaws, `Probe.PolycategoryLists,
    `Probe.PolycategoryTensor, `Probe.PolycategoryExamples, `Probe.PolycategoryStructural,
    `Probe.PolycategoryCategory, `Probe.PolycategoryClosed, `Probe.PolycategoryDefinable,
    `Probe.PolycategoryNets, `Probe.PolycategoryQuotient, `Probe.PolycategoryStarDef,
    `Probe.PolycategoryStar, `Probe.PolycategoryFusedWires, `Probe.PolycategoryTreeCount,
    `Probe.PolycategoryMemberCount, `Probe.PolycategoryCountExamples,
    `Probe.PolycategoryPairing, `Probe.PolycategoryKernelStar, `Probe.PolycategoryPaddedVehicle,
    `Probe.PolycategoryErasedCut, `Probe.PolycategoryUnsharedVehicle,
    `Probe.PolycategoryAtomicTests, `Probe.PolycategoryColourTests,
    `Probe.PolycategoryTensorTests, `Probe.PolycategorySignTest,
    `Probe.PolycategoryAdmissibleTests, `Probe.PolycategoryCoverageTests,
    `Probe.PolycategoryCutClosure, `Probe.PolycategoryGraded, `Probe.PolycategoryGradedStar,
    `Probe.PolycategoryVarMembers, `Probe.PolycategoryProfiles, `Probe.ConflictPreservation,
    `Probe.PolycategoryGenAxioms, `Probe.PolycategoryGenProvability,
    `Probe.PolycategoryFusedBlocks, `Probe.PolycategoryInterpStars,
    `Probe.PolycategoryTensorRule, `Probe.PolycategoryVarClasses,
    `Probe.PolycategoryErasedStar, `Probe.PolycategoryRepresentation,
    `Probe.PolycategoryGNetStar, `Probe.PolycategoryGNetFusion, `Probe.PolycategoryNetInterp,
    `Probe.PolycategoryEmergence, `Probe.PolycategorySwitching,
    `Probe.PolycategorySwitchingPartition, `Probe.PolycategoryCells,
    `Probe.PolycategoryCellNet, `Probe.PolycategorySequentialisation,
    `Probe.PolycategoryProofIdentity, `Probe.PolycategoryCorrespondence,
    `Probe.PolycategoryStaticNet, `Probe.PolycategoryStaticCorrectness,
    `Probe.PolycategoryAtomicMerge, `Probe.PolycategoryStaticFusionDefs,
    `Probe.PolycategoryCutReductionDefs, `Probe.PolycategoryCutReduction,
    `Probe.PolycategoryStaticFusion, `Probe.PolycategoryFusionExecution,
    `Probe.PolycategoryStaticNetCuts, `Probe.PolycategoryFusionClosure,
    `Probe.PolycategoryCompositionThreeWay]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    unless audited.contains names[i]! do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = audited.length do
    throwError m!"axiom audit found {modules} of the {audited.length} modules"
  logInfo m!"Audited {count} declarations in {modules} modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.ProbeMultiplicative

-- P1
#print axioms frozenCut_tensor
#print axioms wiredCut_tensor
#print axioms wiredCut_union
#print axioms tensor_interchange
#print axioms tensorMor_rootComp
#print axioms canonicalComposite_tensor
#print axioms rootRetract_tensorMor
-- P2
#print axioms IsArrow.perm
#print axioms IsArrow.relocate_self
#print axioms IsArrow.relocate_relocate
#print axioms IsArrow.relocate_congr
#print axioms IsArrow.comp
#print axioms isAdmissibleArrow_comp_iff
#print axioms comp_sequential
#print axioms comp_comm
#print axioms comp_parallel
#print axioms comp_equivariant
#print axioms comp_independent
#print axioms etaWires_dual
#print axioms etaWires_isAdmissibleArrow
#print axioms relocate_identity
#print axioms comp_identity
#print axioms identity_comp
#print axioms comp_identity_iff
-- P3
#print axioms CyclicOperadLaws.rename_independent
#print axioms CyclicOperadLaws.parallel
#print axioms CyclicOperadLaws.comp_independent
#print axioms CyclicOperadUnitLaws.unit_left
#print axioms ClosedClass.laws
#print axioms arrow_laws
#print axioms admissible_arrow_laws
-- P3b
#print axioms ListSame.trans
#print axioms listSame_iff
#print axioms exists_listSame
#print axioms ListSame.perm
#print axioms ListSame.comp
#print axioms ListSame.comp_at
#print axioms exists_composable
#print axioms listSame_ident
#print axioms exists_root_representative
-- P4
#print axioms isCotensor_iff
#print axioms IsTensor.natural
#print axioms IsTensor.natural_rename
#print axioms IsTensor.rename
#print axioms isArrow_par_iff
#print axioms isAdmissibleArrow_par_iff
#print axioms tensorWires_isAdmissibleArrow
#print axioms tensorWires_comp
#print axioms tensorWires_comp_iff
#print axioms tensorWires_comp_admissible
#print axioms tensorWires_comp_injective
#print axioms tensorWires_comp_surjective
#print axioms tensorWires_comp_completion
#print axioms tensorArrow_isTensor
#print axioms tensorArrow_isCotensor
#print axioms inertStar_not_composite
#print axioms exists_same_composite
#print axioms tensorWires_not_isTensor
-- P5
#print axioms tensorMor_bifunctor
#print axioms tensorMor_bifunctor_admissible
#print axioms parMor_bifunctor
#print axioms parMor_bifunctor_admissible
#print axioms IsArrow.tensor_symm
#print axioms IsArrow.tensor_assoc
#print axioms IsArrow.curry
#print axioms IsArrow.uncurry
#print axioms tensor_symm_natural
#print axioms tensor_assoc_natural
#print axioms rootComp_tree
#print axioms rootSymm_laws
#print axioms rootAssoc_laws
#print axioms wiredCut_par_union
#print axioms rootCurry_natural_left
#print axioms rootCurry_natural_right
#print axioms rootCurry_laws
-- P6
#print axioms plainSiteEquivalent_iff_of_wireShaped
#print axioms wireShaped_plainSite
#print axioms wireShaped_relocate
#print axioms wireShaped_disjointUnion
#print axioms wireShaped_etaWires
#print axioms definable_placed_iff
#print axioms definable_placed_iff_equivalent
#print axioms exists_admissible_not_definable
#print axioms wiredCut_interp_equivalent
#print axioms IsDefinableArrow.comp
#print axioms definable_arrow_laws
#print axioms tensorWires_comp_wireShaped_iff
#print axioms tensorArrow_isTensor_definable
#print axioms tensorArrow_isCotensor_definable
#print axioms vehicle_isDefinableArrow
#print axioms exists_correctLinking
#print axioms not_isDefinableArrow_nil
#print axioms vehicle_plainSiteEquivalent_iff
#print axioms etaWires_eq_vehicle
#print axioms exists_composedLinking
#print axioms IsComposedLinking.isCorrectLinking
#print axioms IsComposedLinking.unique
#print axioms wiredCut_presents_composed
-- P7
#print axioms CyclicOperadLaws.cls_eq_iff
#print axioms CyclicOperadLaws.renameQ_id
#print axioms CyclicOperadLaws.renameQ_renameQ
#print axioms CyclicOperadLaws.renameQ_eq
#print axioms CyclicOperadLaws.permQ_permQ
#print axioms CyclicOperadLaws.renameQ_permQ
#print axioms CyclicOperadLaws.compQ_permQ
#print axioms CyclicOperadLaws.compQ_assoc
#print axioms CyclicOperadLaws.compQ_parallel
#print axioms CyclicOperadLaws.compQ_comm
#print axioms CyclicOperadLaws.compQ_renameQ
#print axioms CyclicOperadLaws.compQ_independent
#print axioms CyclicOperadUnitLaws.compQ_identQ
#print axioms CyclicOperadUnitLaws.identQ_compQ
#print axioms CyclicOperadUnitLaws.renameQ_identQ
#print axioms CyclicOperadUnitLaws.permQ_identQ
#print axioms inclQ_injective
#print axioms inclQ_compQ
#print axioms definableInclQ_injective
#print axioms mem_definableInclQ_iff
#print axioms vehicleQ_injective
#print axioms vehicleQ_surjective
-- P8
#print axioms ListIso.map_renameBy_cut
#print axioms RightStarPolycategoryUnits.unit_left_last
#print axioms RightStarPolycategoryUnits.unit_right_first
#print axioms named_named
#print axioms named_compRep
#print axioms homAct_refl
#print axioms homAct_trans
#print axioms compRep_composites
#print axioms compRep_assoc_after
#print axioms compRep_assoc_before
#print axioms comp_parallel_out
#print axioms compRep_parallel_out_ba
#print axioms compRep_parallel_out_ab
#print axioms compRep_parallel_in_ab
#print axioms compRep_parallel_in_ba
#print axioms compRep_equivariance
#print axioms compRep_unit_left
#print axioms compRep_unit_right
#print axioms ClosedClass.rightStar
#print axioms ClosedClass.rightStarUnits
#print axioms arrows_rightStar
#print axioms admissibleArrows_rightStarUnits
#print axioms definableArrows_rightStarUnits
-- P9
#print axioms fusedStar_mem
#print axioms fusedStar_isAdmissibleArrow
#print axioms fusedStar_not_definable
#print axioms forest_of_singletons
#print axioms siteMatched_of_varPayloads
#print axioms fused_free
#print axioms blockCount_fuse
#print axioms forest_mono
#print axioms connected_reroute
#print axioms not_forest_of_leafless
#print axioms tree_count
#print axioms blockCount_wit
#print axioms dualWitFamily_facts
#print axioms blockCount_starPartition
#print axioms member_count
#print axioms missingCount_eq_zero
#print axioms admissible_starCount
#print axioms count_examples
#print axioms blockCount_two
#print axioms variablePairing_of_wireShaped
#print axioms sign_of_admissible
#print axioms wireShaped_of_pairing
#print axioms pairing_count_of_wireShaped
#print axioms isDefinableArrow_iff_pairing
#print axioms interp_iff_pairing
#print axioms oneVehicle_missingCount
#print axioms mixFree_linking_length
#print axioms fusedSequent_not_mixFree
-- P10
#print axioms RightStarPolycategory.of_surjective
#print axioms StarIsoUnits.inv_comp
#print axioms norm_named
#print axioms kerNorm_compRep
#print axioms norm_compRep
#print axioms kerNorm_unit_moved
#print axioms kerNorm_compRep_unit_left
#print axioms kerNorm_compRep_unit_right
#print axioms kernelArrows_rightStar
#print axioms kernelArrows_rightStarUnits
#print axioms kernelArrows_unit_left_last
#print axioms kernelArrows_unit_right_first
#print axioms norm_act
#print axioms norm_comp
#print axioms kernelIso
#print axioms admissibleToKernel_eq_iff
#print axioms clsN_nil_eq_iff
#print axioms kernelIso_nil
#print axioms kernelIso_tensor
#print axioms kernelIso_comp_tensor
#print axioms kernelIso_cotensor
#print axioms kernelIso_comp_cotensor
-- P9 (d′)
#print axioms admissibleAt_erasePlain_iff
#print axioms isAdmissibleArrow_erasePlain_iff
#print axioms axiomVehicle_mem
#print axioms axiomVehicle_definable
#print axioms erasePlain_paddedVehicle
#print axioms paddedVehicle_mem
#print axioms paddedVehicle_isAdmissibleArrow
#print axioms paddedVehicle_not_wireShaped
#print axioms paddedVehicle_not_definable
#print axioms paddedVehicle_plainSite_not_definable
#print axioms paddedVehicle_not_plainSite
#print axioms orthogonal_paddedVehicle_iff
#print axioms orthogonal_paddedVehicle_iff_left
#print axioms axiomSequent_provable
#print axioms not_separatesDefinable
-- P9 (d′), contexts
#print axioms starKeep_contractedStar_classUp
#print axioms erasePlain_contracted
#print axioms erasePlain_frozenContraction
#print axioms erasePlain_frozenCut
#print axioms sameErased_wiredCut
#print axioms sameErased_relocate
#print axioms sameErased_compRep
#print axioms sameErased_norm
#print axioms orthogonal_sameErased_iff
#print axioms sameErased_context
#print axioms orthogonal_context_iff
#print axioms paddedVehicle_context_iff
#print axioms unshared_mem
#print axioms unshared_isAdmissibleArrow
#print axioms unshared_not_wireShaped
#print axioms unshared_plainSite_not_definable
#print axioms unshared_not_sameErased_wire
#print axioms closedTwoRay_isAdmissibleArrow
#print axioms closedTwoRay_not_wireShaped
#print axioms closedTwoRay_not_definable
-- P9 (d′), the atomic sequent and its tests
#print axioms exists_star
#print axioms testSep_star_iff
#print axioms sameErased_wire_iff_testSep
#print axioms sameErased_wire_iff
#print axioms unshared_testL_testR_not_testSep
#print axioms sameErased_wire_of_definable
#print axioms definable_upToErased_iff
#print axioms definable_upToErased_iff_three
-- P9 (d′), step 1: colour tests, counted star by star, and the tensor sequent
#print axioms colour_noClass_iff
#print axioms orthogonal_colourTest_iff
#print axioms orthogonal_placedTest_iff
#print axioms tensor_not_same_star
#print axioms tensor_sameErased_wires_iff
#print axioms tensor_sameErased_crossed_iff
#print axioms tensor_definable
#print axioms tensor_definable_upToErased_iff
#print axioms tensor_definable_upToErased_iff_of_ne
#print axioms crossColour_passes_iff
#print axioms tensorSequent_wires_isAdmissibleArrow
#print axioms tensorSequent_crossed_isAdmissibleArrow_iff
#print axioms placedTest_tensor
-- P9 (d′), step 2: one test for definability up to erasing
#print axioms no_three_leaves
#print axioms wireShaped_of_conflict
#print axioms orthogonal_signTest_of_definable
#print axioms signTest_iff_erasePlain_definable
#print axioms signTest_iff_definable
#print axioms signTest_atomic_iff
#print axioms signTest_tensor_iff
#print axioms signTest_atomic_equiv
#print axioms fused_no_definable
#print axioms fusedStar_signTest
#print axioms signTest_count_needed
-- P9 (d′), step 3 (a): members that pass the sign test
#print axioms deaden_correspondence
#print axioms covered_of_colourNoClass
#print axioms unifiable_and_conflict_of_testSide
#print axioms isAdmissibleArrow_of_placedTest
#print axioms orthogonal_placedTest_iff_of_placed
#print axioms isAdmissibleArrow_of_signTest
#print axioms signTest_iff_definable_of_placed
#print axioms placed_signTest_biorthogonal
#print axioms definableUpToErased_iff
#print axioms definable_biorthogonal
-- P9 (d′), step 3 (b): admissibility is not cut out by tests
#print axioms linkReach_dropStar
#print axioms singleClass_dropStar
#print axioms orthogonal_dropStar
#print axioms not_exists_tests_of_oneRay
#print axioms coverB_isAdmissibleArrow
#print axioms coverMiss_mem
#print axioms coverMiss_not_isAdmissibleArrow
#print axioms orthogonal_coverMiss
#print axioms not_exists_tests
#print axioms admissible_biorthogonal_ne
-- P9 (d′), step 4: closure under cut
#print axioms count_cut
#print axioms wiredCut_signTest_of_definable
#print axioms exists_ofPairs
#print axioms finiteClasses_of_execution
#print axioms wireShaped_wiredCut
#print axioms wiredCut_stars
#print axioms erasePlain_wires_of_signTest
#print axioms wiredCut_signTest
-- P9 (d′), step 5: the graded structure of the sign-tested members
#print axioms defect_cut
#print axioms defect_eq_starSum
#print axioms defect_nonneg
#print axioms listDefect_of_derivation
#print axioms not_mixFree_of_listDefect
#print axioms fusedStar_cut_wire_no_derivation
#print axioms exists_good_star
#print axioms varPayloads_of_signTest
#print axioms signTest_of_polar
#print axioms polar_frozenContraction
#print axioms wiredCut_signTest_general
#print axioms signTestedAt_cut
#print axioms signTestedAt_zero_iff
#print axioms signTestedAt_nonneg
#print axioms signTestedAt_definable
#print axioms not_signTested_both
#print axioms fusedStar_cut_wire
#print axioms fusedStar_cut_fusedStar
#print axioms fusedStar_cut_wire_not_definable
-- P9 (d′), step 6: the sign-tested arrows, a graded ∗-polycategory
#print axioms signTest_iff_polar
#print axioms empty_polar_not_signTest
#print axioms signTest_relocate_of_polar
#print axioms signTest_relocate
#print axioms signTestedOver_sameErased
#print axioms signTestedOver_closed
#print axioms signTested_arrow_laws
#print axioms signTestedArrows_rightStar
#print axioms signTestedArrows_rightStarUnits
#print axioms inclQ_signTested_injective
#print axioms degree_comp
#print axioms degree_perm
#print axioms degree_moves
#print axioms degree_ident
#print axioms not_signTested_nil
#print axioms SignTestedOver.degree_nonneg
#print axioms signTestedOver_degree_zero_iff
#print axioms paddedVehicle_signTestedOver
#print axioms listDefect_homComp
#print axioms listDefect_listIso
#print axioms listDefect_nonneg_of_hom
#print axioms hom_nil_empty
#print axioms exists_hom_even_succ
#print axioms exists_hom_even
-- P9 (d′), step 7: members with variable payloads, and every degree
#print axioms varStar_free
#print axioms varSide_orthogonal
#print axioms placed_of_varSide_noPlain
#print axioms placed_of_varSide
#print axioms VarSide.isAdmissibleArrow
#print axioms signTested_of_varSide
#print axioms varSide_of_signTested
#print axioms signTested_iff_varSide
#print axioms dualWitFamily_singletons
#print axioms orth_of_literals
#print axioms oddStar_varSide
#print axioms oddStar_varClasses
#print axioms oddStar_signTestedOver
#print axioms oddStar_signTestedAt
#print axioms exists_hom_degree
#print axioms hom_degree_iff
-- P9 (d′), step 8: conflict preservation, an abstract principle
#print axioms goodCell_of_countForest
#print axioms no_agreeing_colouring
#print axioms exists_free_pair
#print axioms exists_free_pair_ident
#print axioms polar_free_pair
#print axioms goodCell_of_dependencyAcyclic
#print axioms cycle_counterexample
#print axioms sameSign_counterexample
#print axioms unpolar_counterexample
-- P9 (d′), step 9: generalised axioms, and soundness of their calculus
#print axioms gStar_varSide
#print axioms gStar_varClasses
#print axioms gStar_polar
#print axioms gStar_signTestedOver
#print axioms GDeriv.degree_eq
#print axioms GDeriv.degree_ofDerivation
#print axioms signTestedOver_par
#print axioms tensorArrow_signTestedOver
#print axioms GDeriv.interp
#print axioms GDeriv.sound
-- P9 (d′), step 10: G and MLL + MIX + atomic weakening prove the same, with cut and without
#print axioms GDeriv.toM_free
#print axioms GDeriv.carry
#print axioms GDeriv.carryCF
#print axioms gAxiom_fuse
#print axioms MDeriv.toG
#print axioms MDeriv.toGCF
#print axioms gProv_iff
#print axioms gProv_iff_mixFree
#print axioms gProvCF_iff
#print axioms gProvCF_iff_mixFree
-- P9 (d′), step 11: the wired cut of two nets fuses their blocks
#print axioms theta_var
#print axioms theta_eq_iff_merged
#print axioms frozenContraction_free_ray
#print axioms frozenContraction_ray_origin
#print axioms wiredCut_contraction
#print axioms wiredCut_fusedBlocks
-- P9 (d′), step 12: a cut-free interpretation, star by star, from the tensor rule
#print axioms wiredCut_bystander_right
#print axioms wiredCut_bystander_left
#print axioms tensorIso_pos
#print axioms tensorHom_cls
#print axioms GDeriv.interp_axStars
-- P9 (d′), step 13: the tensor rule on representatives, and item 2 unconditionally
#print axioms tensorCut_left
#print axioms tensorCut_right
#print axioms tensorRule
#print axioms GDeriv.interp_eq_axStars
-- Track D: the excess profile
#print axioms TranscendentalSyntax.MLL.ProbeProfiles.defect_eq_excess_sum
#print axioms TranscendentalSyntax.MLL.ProbeProfiles.excessCount_sameErased
#print axioms TranscendentalSyntax.MLL.ProbeProfiles.excessCount_moves
#print axioms TranscendentalSyntax.MLL.ProbeProfiles.excess_sum_cut
-- Track D: the variable classes of a sign-tested member
#print axioms TranscendentalSyntax.MLL.ProbeVarClasses.exists_patternedTest
#print axioms TranscendentalSyntax.MLL.ProbeVarClasses.varClasses_of_signTested
#print axioms TranscendentalSyntax.MLL.ProbeVarClasses.signTested_iff_varSide_varClasses
-- Track D: the sign-tested arrows up to ~E, and degree 0
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.erasedArrows_rightStarUnits
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.clsE_not_injective
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.inclE_injective
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.inclE_surjective
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.inclE_comp
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.inclE_ident
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.degreeZeroIso
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.degreeZero_rightStarUnits
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.inclQ_not_surjective
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.linkingToErased_bijective
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.linkingToErased_comp
#print axioms TranscendentalSyntax.MLL.ProbeErasedStar.linkingToErased_eta
-- P9 (d′), step 14: Theorem A1, the representation theorem
#print axioms gnet_represents
#print axioms GNet.comp_sameErased
#print axioms GNet.ident_sameErased
-- Track D: the transport of Theorem A1 along HomE
#print axioms TranscendentalSyntax.MLL.ProbeGNetStar.gnetIso
#print axioms TranscendentalSyntax.MLL.ProbeGNetStar.gnetArrows_rightStarUnits
-- Track D: coverage, and the composite of G-nets as the fusion of blocks
#print axioms TranscendentalSyntax.MLL.ProbeGNetFusion.gnet_coverage
#print axioms TranscendentalSyntax.MLL.ProbeGNetFusion.gnet_frozen_rays
#print axioms TranscendentalSyntax.MLL.ProbeGNetFusion.gnet_frozen_siteVar
#print axioms TranscendentalSyntax.MLL.ProbeGNetFusion.erasePlain_eq_of_noPlain
#print axioms TranscendentalSyntax.MLL.ProbeGNetFusion.gnetComp_fusedBlocks
-- Track D: the interpretation of a cut-free G-derivation is its net
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.blocks_lt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.axStars_equiv_net
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.interp_eq_net
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnet_stars
-- Track D: Theorem E, abstractly
#print axioms TranscendentalSyntax.MLL.ProbeEmergence.binary_emergence
#print axioms TranscendentalSyntax.MLL.ProbeEmergence.count_of_tree
#print axioms TranscendentalSyntax.MLL.ProbeEmergence.theoremE_binary
#print axioms TranscendentalSyntax.MLL.ProbeEmergence.theoremE_pairs
-- Track D: Lemma Sw, switching partitions are dual witnesses
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.switchPart_wit
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.switchPart_basic
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_switchPart
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.placedSwitchPart_dualWitFamily
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_placedSwitchPart
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.VarSide.tree_of_switching
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.tree_of_switching
-- Track D: the library's switching partitions are SwitchParts
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.switchPart_switchingPartition
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.placedSwitchPart_sequentSwitchingPartition
-- Track D: G's cells and derivations in layer 2's terms
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.vertexToAddr_toVertex
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.toVertex_vertexToAddr
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.toVertex_child
#print axioms TranscendentalSyntax.MLL.CellNets.CDeriv.toGDeriv_cutFree
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.toGDeriv_toCDeriv
#print axioms TranscendentalSyntax.MLL.CellNets.CDeriv.toCDeriv_toGDeriv
-- WP3: Track D's blocks are the cells placed at the roots
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.getElem?_cellSwapAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exchIso_pos_getElem?
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.blocks_toGDeriv_at
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.blocks_toGDeriv
-- WP3: a correct G-net as a cell net (section 4.2)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.ray_spec
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.gAxiom_starAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.presentationEquiv_ofList
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.mem_leaves_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.cells_cover
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.toCNet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.toCNet_stars
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.CNet.addrs_nodup
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.holdsSite_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.starPartition_iff
-- WP3: the library's switching partitions are layer 2's components (section 4.4)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.rootSites_iff_comps
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.restPartition_iff_comps
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.switchingPartition_iff_comps
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.sequentSwitchingPartition_iff
-- WP3: correctness of the cell net of a G-net, and A2-onto from layer 2 (sections 4.6 and 4.7)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.kernelGraph_eq_incidence
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.incidence_isTree
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.toCNet_correct
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.zip_rootAddrs_apart
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.exists_gderiv_of
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.exists_gderiv
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.exists_gderiv_net_of
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.exists_gderiv_net
-- WP-G: A2's kernel for G (proof identity, design sections 3.1 and 4.4)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.presentationEquivalent_ofList_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.CellsVariant.presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDecor.cellsVariant
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.ax_decor_variant
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_gdecorX_cellsAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDecorX.toGEquiv
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GEquiv.presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GEquiv.of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_presentationEquivalent_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnet_sameErased_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E1.net_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E1.not_generic
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E1.not_rename
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E2.net_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E2.not_generic
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.E2.not_reindex
-- The compositional correspondence for G (design section 6)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_injective
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_surjective
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_staticCorrespondence
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_correspondence
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netToHom_derivToNet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.DerivE.mk_eq_iff_interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_wordIso
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.interp_exchWord
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cutSum_frontIso
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.interp_cutForm
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.exists_reconstruction
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.reconstruct_eq_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD_eq_cut_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD_eq_cut
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD_eq_cut_of_interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_compD_eq_cut
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.exists_compD_eq_cut_interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_compD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cut_reconstruction_unique
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cut_reconstruction_unique_of_interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.reconstruct_cutForm_congr
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compRep_plainSite_comp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.interpD_compD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.interpE_compD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netToHom_derivToNet_compD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD_net_wiredCut
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_compD_comp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compD_fusedBlocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_exch
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_exchWord
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnet_exchWord_sameErased
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actD_mk_eq
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_actD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.blocks_ofDerivation
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_ofDerivation
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.net_identDeriv
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNet_identD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivIso
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivHomIso
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivHomIso_mk
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivArrows_rightStarUnits
-- Static correctness (package B): presentation invariance and GShape (B4)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.presentationEquiv_refMap
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.starPartition_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.VarSide.of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.VarClasses.of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.PolarConflict.of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.erasePlain_eq_of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.gnetConditions_presentationEquivalent_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.ofPresentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.gnet_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.condSw_of_condE
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.of_presentationEquiv
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.CondE.of_presentationEquiv
-- Static correctness (package B): the cell net of a G-shaped constellation (B2)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.toCNet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.toCNet_stars
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.starPartition_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.incidence_isTree
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.toCNet_correct
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GShape.exists_gderiv_net
-- Static correctness (package B): static (iii) and the criterion (B1, B3)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cellNet_gShape
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.starPartition_cellNet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_gShape
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.dualWitFamily_eq
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnetOfTree
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_condE_of
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnetStatic_of
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.gnet_eq_gnetStatic
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.condE_of_condSw
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.condSw_iff_condE
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.condE_iff_correct
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.condE_iff_derivable
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.NetsCondE.exists_gnet_of_presentationEquivalent
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.net_correspondence_static
-- Static composition (P0): the atomic closure lemma
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.gAxiom_cutMerge
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.sequent_cutMerge
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.lit_dual_iff
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.entries_dual
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.gAxiom_cutMerge_of_dual
-- Static composition: the day-1 interfaces (definitions; the block-move word)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.swapWord_blockWord
-- Static composition (P2): the cut reductions, and weak normalisation
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.exch_eq_exchAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.cut_eq_cutAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.size_exchAt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Steps.cutAtL
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Steps.cutAtR
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.normalises_tensorPar
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.normalises_parTensor
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cutNormalisesBelow
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.cutAt_normalises
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.exists_cutFree_steps
-- Static composition (P1): the laws of static fusion, and the cut's wires
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fusionLaws
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.IsFusion.unique
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.IsFusion.exists_fusion
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.IsFusion.append
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.IsFusion.units
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.isFusion_fuseBlocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.isFusion_fuseCut
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cutWires_tensor
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cutWires_par
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.cutWires_dual
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.endsNodup_cutWires
-- Static composition (P5): static fusion presents the execution of the cut (C = E)
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_ax_plainSite_compRep
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compRep_ax_plainSite_blockMerge
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_blocks_plainSite_compRep
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_blocks_presents_compRep
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_plainSite_compRep
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_presents_compRep
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_presents_comp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_single_blocks_plainSite
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.fuseBlocks_presents_wiredCut
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.fuseBlocks_presents_comp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.exists_fusion_presents
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.isFusion_decode
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.cutUnion_dual
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.fuseBlocks_atomic
-- Static composition (P3): cut reduction keeps the static net, and S = C
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.sblocks_eq_blocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.sblocks_leaf
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.sblocks_lt
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.sblocks_exchWord
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.sblocks_cutForm
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.axAx_sblocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.sblocks_tensorPar
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.sblocks_parTensor
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.CutRed.sblocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Step.sblocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Steps.sblocks
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.normalForm_equiv
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.steps_cutForm_net
-- Static composition (P4): closure of static fusion, the static polycategory NetP, and compDS
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.fuseBlocks_gnet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseClosed
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.fuse_stars
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.actBlocks_gnet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actClosed
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actP
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.identP
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compDS
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compDS_mk
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.normalForm_equiv_cutForm
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNetS_compDS
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivToNetS_actD
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivIsoS
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_equivariance
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_composites
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_unit_left
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_unit_right
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_assoc_after
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_assoc_before
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_parallel_out_ba
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_parallel_out_ab
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_parallel_in_ab
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_parallel_in_ba
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netP_rightStarUnits
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivArrowsS_rightStarUnits
-- Static composition (P6): the discharged forms, the interpretation of derivations with cuts,
-- composition three ways, and the correspondence on the quotients
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.normalForm_equiv'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.steps_cutForm_net'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Steps.sblocks'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_plainSite_compRep'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseCut_blocks_plainSite_compRep'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.FusionExecution.fuseBlocks_presents_wiredCut'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.fuseClosedW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actClosedW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compPW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actPW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compDS_mk'
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivIsoSW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netP_rightStarUnitsW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.derivArrowsS_rightStarUnitsW
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.exists_cutFree_interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.interp_eq_snet
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Step.interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GDeriv.Steps.interp
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.composition_static
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.composition_execution
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.GNet.presentationEquivalent_iff_sameErased
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compP_eq_compN
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.actP_eq_actN
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.identP_eq_identN
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netPToE_derivToNetS
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.netIsoPE
#print axioms TranscendentalSyntax.MLL.ProbeMultiplicative.compDS_eq_compD
