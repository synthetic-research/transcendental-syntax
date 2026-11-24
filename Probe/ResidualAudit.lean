import Lean
import Probe.ResidualDeletion

/-!
# Probe (research only, #58 C3): axiom audit of the residual-policy probes

Building this module audits every declaration of the modules listed in `audited`: the axioms each
declaration depends on are read with `Lean.collectAxioms`, and the build fails if any is outside
`propext`, `Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both introduce such an
axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.ResidualDeletion]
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

open TranscendentalSyntax.MLL.ProbeResidual

-- R0
#print axioms raysAmong_keepStars
#print axioms raysAmong_keepRays
#print axioms hasSiteRay_keepRays_notPlain
#print axioms identity_output_rightSigns
#print axioms identity_input_rightSigns
#print axioms wrongSign_output_not_restored
#print axioms wrongSign_input_not_restored
#print axioms not_rightSigns_not_restored
#print axioms inertStar_not_restored
-- R1 (b), the missing leaf
#print axioms missingLeaf_output_not_restored
#print axioms missingLeaf_input_not_restored
#print axioms missingLeaf_not_restored_keepRays
-- R1 (a) and (b), the empty sequent
#print axioms hasSiteRay_dropRaysAt
#print axioms dropStarsAt_eq_empty
#print axioms dropRaysAt_mem_sequent_nil
#print axioms starDeletion_not_closed
#print axioms rayDeletion_empty_sequent
