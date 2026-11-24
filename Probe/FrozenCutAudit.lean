import Lean
import Probe.FrozenCutSelection
import Probe.FrozenCutStages

/-!
# Probe (#58, C3): axiom audit of the frozen cut probes

Research probe, never merged. Building this module audits every declaration of the modules
`Probe.FrozenCutSelection` and `Probe.FrozenCutStages`: the axioms each declaration depends on are
read with `Lean.collectAxioms`, and the build fails if any is outside `propext`, `Classical.choice`
and `Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). The `#print axioms`
lines below show the headline results of C5 and C6.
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
    unless n == `Probe.FrozenCutSelection || n == `Probe.FrozenCutStages do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = 2 do
    throwError m!"axiom audit found {modules} of the 2 frozen cut modules"
  logInfo m!"Audited {count} declarations in {modules} frozen cut modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutSelection
open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutStages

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
