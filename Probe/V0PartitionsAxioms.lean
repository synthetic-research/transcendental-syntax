import Probe.V0Partitions

/-! Axioms of the headline facts of `Probe.MLLPartitions` and `Probe.V0Partitions`: each depends on
`propext`, `Classical.choice` and `Quot.sound` only. -/

open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms partition_tree
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms forest_compose
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms tree_compose
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms tree_of_compose
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms par_split
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms glue
open TranscendentalSyntax.MLL.ProbeMLLPartitions in
#print axioms thm_literal

open TranscendentalSyntax.MLL.ProbeV0Partitions

#print axioms TwoSided.acyclic
#print axioms TwoSided.forest
#print axioms TwoSided.reach
#print axioms TwoSided.conn
#print axioms realise
#print axioms test_orth
#print axioms member_facts
#print axioms mt_links
#print axioms tree_glue
#print axioms jointlySolved_all
#print axioms identity_osequent_all
#print axioms nested_osequent_of_trees
