import Lean
import Probe.FrozenCutCoherence
import Probe.FrozenCutCoherenceExamples
import Probe.FrozenCutSelection
import Probe.FrozenCutStages

/-!
# Probe (#58, C3): axiom audit of the frozen cut probes

Research probe, never merged. Building this module audits every declaration of the modules
`Probe.FrozenCutSelection`, `Probe.FrozenCutStages`, `Probe.FrozenCutCoherence` and
`Probe.FrozenCutCoherenceExamples`: the axioms each declaration depends on are read with
`Lean.collectAxioms`, and the build fails if any is outside `propext`, `Classical.choice` and
`Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). The `#print axioms` lines
below show the headline results of C5, C6 and C7.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    let n := names[i]!
    unless n == `Probe.FrozenCutSelection || n == `Probe.FrozenCutStages ||
      n == `Probe.FrozenCutCoherence || n == `Probe.FrozenCutCoherenceExamples do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = 4 do
    throwError m!"axiom audit found {modules} of the 4 frozen cut modules"
  logInfo m!"Audited {count} declarations in {modules} frozen cut modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutSelection
open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutStages
open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence

-- C5
#print axioms execution_selectStable_equiv_contracted
#print axioms execution_selectStable_equiv_of_located
#print axioms selection_not_equivalent
-- C6
#print axioms rawStar_variant_of_mutual
#print axioms phi_linked
#print axioms comp_solves
#print axioms comp_principal
#print axioms star_variant
#print axioms stages_core
#print axioms contracted_stages
#print axioms contracted_stages_frozen
#print axioms contracted_stages_frozen_both
#print axioms contracted_stages_of_tree
#print axioms contracted_stages_frozen_of_tree
-- C7a
#print axioms contracted_disjointUnion
#print axioms frozenContraction_disjointUnion
#print axioms frozenContraction_equivalent_self_iff
-- C7b
#print axioms exists_second_forest
#print axioms frozenContraction_stages
#print axioms frozenCut_left
#print axioms frozenCut_right
#print axioms two_cuts_of_forest
#print axioms two_cuts_of_tree
#print axioms two_wired_cuts_of_tree
#print axioms two_executed_cuts_of_tree
#print axioms plain_ray_carried
#print axioms ex_frozen_ray
#print axioms ex_instantiated
#print axioms left_needs_noSelectedRay
#print axioms solvability_needed
-- any number of cuts
#print axioms CutTree.eval_equivalent
#print axioms CutTree.eval_equivalent_of_tree
#print axioms CutTree.coherence
