import Probe.EmptyStar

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
