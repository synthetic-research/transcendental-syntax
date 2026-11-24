import Lean
import Probe.TreeExecutionClasses
import Probe.TreeExecutionContracted
import Probe.TreeExecutionStructure
import Probe.TreeExecutionContraction
import Probe.TreeExecutionPreservation
import Probe.TreeExecutionReflection
import Probe.TreeExecutionFreeze

/-!
# Probe (#58, C3, track C): axiom audit of the `TreeExecution` probes

Research probe, never merged. Building this module audits every declaration of every module
`Probe.TreeExecution*` that it imports, as the library's `.github/scripts/CheckAxioms.lean` audits
the libraries: the axioms each declaration depends on are read with `Lean.collectAxioms`, and the
build fails if any is outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and
`native_decide` both introduce such an axiom). The `#print axioms` lines below show the headline
results of C1–C4.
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
    unless (names[i]!).toString.startsWith "Probe.TreeExecution" do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  if modules < 7 then
    throwError m!"axiom audit found only {modules} TreeExecution modules"
  logInfo m!"Audited {count} declarations in {modules} TreeExecution modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

-- C1
#print axioms execution_presentationEquivalent
#print axioms execution_one_star_per_component
#print axioms contracted_star_rays
#print axioms portRef_inj
#print axioms vertexSubst_solves
#print axioms exists_factor
#print axioms execution_closed_component
#print axioms emptyStar_class
#print axioms singleClass_of_single_emptyStar
#print axioms not_singleClass_emptyConstellation
#print axioms not_singleClass_of_emptyStar
#print axioms execution_leftover_noPartner
-- C2
#print axioms preservation_links
#print axioms preservation_contracted
#print axioms preservation
-- C3
#print axioms linkedRefs_of_connected_of_acyclic
#print axioms reflection_contracted
#print axioms reflection
#print axioms reflection_of_brief
-- C4
#print axioms linkCorrespondence_freeze
#print axioms freeze_linkCorrespondence
#print axioms freeze_transfer
#print axioms freeze_located
#print axioms freeze_contracted
#print axioms freeze_execution
#print axioms freeze_linear
#print axioms freeze_universe
#print axioms freeze_contracted_universe
