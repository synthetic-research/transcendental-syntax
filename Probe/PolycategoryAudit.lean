import Lean
import Probe.MultiplicativeRetraction
import Probe.PolycategoryArrows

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
    `Probe.PolycategoryArrows]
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
