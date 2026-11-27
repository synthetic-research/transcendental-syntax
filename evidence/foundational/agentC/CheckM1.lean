import TranscendentalSyntax.PartitionOrthogonality
import TranscendentalSyntax.SwitchingPartitionWitnesses
import TranscendentalSyntax.PartitionTreeCount
import TranscendentalSyntax.PartitionGluing
import Experiments.LocalisedStellar.GStaticCorrectness
import Experiments.LocalisedStellar.DefectGrading
import Experiments.LocalisedStellar.MemberCount
import Experiments.LocalisedStellar.AdmissibilityTests

open TranscendentalSyntax.MLL

#check @SitePartition.partition_tree
#print axioms SitePartition.partition_tree
#check @SitePartition.tree_compose
#print axioms SitePartition.tree_compose
#check @SitePartition.tree_of_compose
#print axioms SitePartition.tree_of_compose
#check @SitePartition.switchPart_wit
#print axioms SitePartition.switchPart_wit
#check @SitePartition.tree_count
#print axioms SitePartition.tree_count
#check @SitePartition.blockCount_two
#print axioms SitePartition.blockCount_two
#check @SitePartition.tree_fuse_union
#print axioms SitePartition.tree_fuse_union
#check @LocalisedStellar.switchingTreeCondition_iff_treeCondition
#print axioms LocalisedStellar.switchingTreeCondition_iff_treeCondition
#check @LocalisedStellar.defect_eq_starSum
#print axioms LocalisedStellar.defect_eq_starSum
#check @LocalisedStellar.defect_nonneg
#print axioms LocalisedStellar.defect_nonneg
#check @LocalisedStellar.member_count
#print axioms LocalisedStellar.member_count
#check @LocalisedStellar.coveringArrow_isAdmissibleArrow
#print axioms LocalisedStellar.coveringArrow_isAdmissibleArrow
