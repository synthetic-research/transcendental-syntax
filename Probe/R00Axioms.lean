import Probe.R00LemmaS
import Probe.R00Fox
import Probe.R00FoxModel
import Probe.R00NoTerminal
import Probe.R00TypedTerms
import Probe.R00Objects
import Probe.R00TypedArrows
import Probe.R00UnaryK3
import Probe.R00K3Fam
import Probe.R00GeneralK3
import Probe.R00Bridge
import Probe.R00ExplicitRepFinal

/-!
# Research probe (#58, C3): the axioms of the headline theorems of review 29's R00 probe

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`. Each `#print axioms` below is expected to report a subset
of `propext`, `Classical.choice` and `Quot.sound`.
-/

open TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

-- Lemma S
#print axioms lemmaS
#print axioms placed_literal_star_holds_other
#print axioms placed_input_exists
#print axioms placed_negPar_input_unique

-- the category C
#print axioms PresDelta.ucomp
#print axioms PresEps.ucomp
#print axioms presDelta_idt
#print axioms presEps_idt
#print axioms StarPoly.ucomp_assoc
#print axioms medial

-- Fox's theorem, abstractly
#print axioms Cotensor.fox
#print axioms Cotensor.fox_eps
#print axioms Cotensor.fox_delta
#print axioms Cotensor.parObj
#print axioms Cotensor.pair_eq_parArrow
#print axioms Cotensor.parArrow_idt
#print axioms Cotensor.parArrow_ucomp

-- Fox's theorem in R00
#print axioms admCotensor
#print axioms fox_R00

-- Theorem T
#print axioms Cotensor.no_terminal
#print axioms proj_ne_R00
#print axioms noTerminal_R00

-- K3, the term level
#print axioms inM_substX
#print axioms unifiable_of_inM
#print axioms FamHom.comp_assoc
#print axioms FamHom.id_comp
#print axioms FamHom.comp_id
#print axioms FamHom.pair_fst_snd
#print axioms FamHom.fst_pair
#print axioms FamHom.snd_pair

-- the objects of C, from L1's reusable objects (after the merge of ff46274)
#print axioms isNegPar_iff_L1
#print axioms isComonoid_of_commParComonoid
#print axioms exists_commParComonoid_of_isComonoid
#print axioms negParObj
#print axioms cobj_nonempty
#print axioms fox_negPar
#print axioms fox_literals
#print axioms proj_ne_literal
#print axioms noTerminal_generated
#print axioms noTerminal_C
#print axioms structure_eq_of_D4Unique
#print axioms eq_negParObj_of_D4Unique
#print axioms parObj_negParObj_of_D4Unique
#print axioms fox_negPar_canonical_of_D4Unique

-- unconditionally, from L1's d4 (after the merge of 7d5beff)
#print axioms d4Unique
#print axioms structure_eq_negParObj
#print axioms eq_negParObj
#print axioms parObj_negParObj
#print axioms fox_negPar_canonical
#print axioms isReusable_iff
#print axioms Generated.isReusable
#print axioms noTerminal_negPar

-- Lemma M
#print axioms inM_of_ground
#print axioms inM_of_typed
#print axioms inM_iff

-- K3's unary arrows in the model
#print axioms solvable_of_class_varsAtZero
#print axioms typedStar_placed
#print axioms inM_of_typedStar_placed
#print axioms typedStar_placed_iff
#print axioms typedArrow_isAdmissibleArrow_iff
#print axioms typedClass
#print axioms typedClass_X
#print axioms typedClass_X_isCMor
#print axioms typedClass_inj
#print axioms literal_arrow_one_star

-- the one-star composite and K3 on the literals
#print axioms wiredCut_oneStar
#print axioms repComp_oneStar_of
#print axioms typedClass_presEps
#print axioms typedClass_presDelta
#print axioms typedClass_isCMor
#print axioms typedClass_comp
#print axioms eq_typedClass_of_isCMor
#print axioms unaryK3
#print axioms unaryF_injective
#print axioms unaryF_surjective
#print axioms unaryF_functor

-- K3 for families with one input
#print axioms famProj_injective
#print axioms famProj_surjective
#print axioms famObj_isProduct
#print axioms oneInputF_eq_iff
#print axioms oneInputK3_bijective
#print axioms oneInputK3_id
#print axioms oneInputK3_comp
#print axioms oneInputK3_comp_unary
#print axioms oneInputK3_nil_fails

-- K3 for many inputs
#print axioms wiredCut_multi
#print axioms famProj_eq_cls_of
#print axioms decompF_eq_cls_of
#print axioms famCMor_eq_cls_of
#print axioms inM_of_rays_admissible
#print axioms decomposition
#print axioms decompF_bijective
#print axioms famK3F_id
#print axioms famK3F_comp
#print axioms famK3F_singleton
#print axioms famK3F_injective
#print axioms famK3F_surjective
#print axioms generalK3

-- the bridge from Fam_x(M) to R00's C
#print axioms mIffInM
#print axioms homFamHom_bijection
#print axioms homFamHom_functor
#print axioms everyObjectReusable
#print axioms negParIsoFamObj
#print axioms reusableIsoFamObj
#print axioms carrable_transfer_R00
#print axioms carrable_iff_injective_X_R00
#print axioms carrable_iff_projection_R00
#print axioms sliceCarrable_iff_projection_R00
#print axioms not_carrable_of_ground_R00
#print axioms no_weak_pullback_of_ground_R00
#print axioms not_carrable_indexDotX_R00
#print axioms indexDotX_pullback_or_noCone_R00

-- K3's explicit representative
#print axioms wiredCut_genMulti
#print axioms explicitRaysOneOutput
#print axioms explicitRays_isAdmissibleArrow
#print axioms explicitRep_of
#print axioms explicitRepCMor_of
#print axioms explicitRep
#print axioms explicitRepCMor
