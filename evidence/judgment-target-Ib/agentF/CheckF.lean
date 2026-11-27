import Experiments.LocalisedStellar.WiredCut
import Experiments.LocalisedStellar.UnitLaws
import Experiments.LocalisedStellar.AdmissibleCategory
import Experiments.LocalisedStellar.ArrowStarPolycategory
import Experiments.LocalisedStellar.Admissibility
import Experiments.LocalisedStellar.MemberCount
import Experiments.LocalisedStellar.SequentStarPartitions
import Experiments.LocalisedStellar.EmptySequent
import Experiments.LocalisedStellar.ErasureCongruence
import Experiments.LocalisedStellar.Core

-- Agent F: the names cited in the B3 report (statements only; no proofs).
open TranscendentalSyntax.MLL.LocalisedStellar

#check @wiredCut_mem
#check @wiredCut_assoc
#check @wiredCut_assoc_mem
#check @comp_identity_iff
#check @identity_comp
#check @admissible_category
#check @admissibleArrows_rightStarUnits
#check @isAdmissibleArrow_comp_iff
#check @admissibleAt_wiredCut_right
#check @admissible_starCount
#check @member_count
#check @placed_starPartition_orth
#check @emptyStar_mem_sequent_nil
#check @erasedEquivalent_wiredCut
#check @indexTerm_injective
#check @indexTerm
