import Experiments.LocalisedStellar.Completeness
import Experiments.LocalisedStellar.Examples
import Experiments.LocalisedStellar.MemberCount

open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.SourceStellar
open TranscendentalSyntax.MLL.LocalisedStellar

#check @RawConstellation.disjointUnion_empty_right
#check @RawConstellation.disjointUnion_empty_left
#check @RawConstellation.disjointUnion_comm
#check @mem_neg_neg
#check @Universe.of_equiv
#check @oneRay_universe
#check @oneRay_test
#check @LocalisedStellarExamples.empty_mem_tests_atom
#check @adaptedTest_mem_tests
#check @placedAdaptedTest_mem_placedTests
#check @member_count
#check @placed_testSide
#check @placed_holdsSite
#check @RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions
#check @RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions
#check @RawConstellation.not_finiteClasses_of_onCycle
#print RawConstellation.AtMostOnePartner
#print RawConstellation.LinksSolvedBySubstitutions
#print RayInjectiveSaturated
#print RayInjectiveExtension
#print SourceExtension
