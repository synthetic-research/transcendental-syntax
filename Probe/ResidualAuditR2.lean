import Lean
import Probe.ResidualErasure
import Probe.ResidualStarDeletion
import Probe.ResidualKernel

/-!
# Probe (research only, #58 C3): axiom audit of the R2 residual-policy probes

Building this module audits every declaration of the modules listed in `audited`, as
`Probe/ResidualAudit.lean` does for R0 and R1: the axioms each declaration depends on are read with
`Lean.collectAxioms`, and the build fails if any is outside `propext`, `Classical.choice` and
`Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). The `#print axioms` lines
show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name :=
    [`Probe.ResidualErasure, `Probe.ResidualStarDeletion, `Probe.ResidualKernel]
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

-- step 1, plain-ray erasure
#print axioms Truncation.classBijection
#print axioms classBijection_union_erasePlain
#print axioms universe_erasePlain_iff
#print axioms orthogonal_erasePlain_iff
#print axioms orthogonal_erasePlain_iff_left
#print axioms placed_erasePlain_iff
#print axioms erasePlain_dropRaysAt
#print axioms dropRays_cut_closure
#print axioms dropRays_two_cuts_staged
#print axioms dropRays_wiredCut_mem
-- step 2, star deletion with a context
#print axioms gluing_universe_singleClass_of_sides
#print axioms posPair_mem
#print axioms empty_tests_atom
#print axioms not_empty_placed_atom
#print axioms dropStarsAt_posPair
#print axioms starDeletion_not_closed_context
#print axioms starDeletion_not_closed_sequent
-- step 3, the kernel of N
#print axioms kerN_unitalCongruence
#print axioms rel_rootRetract
#print axioms kerN_le
#print axioms kerN_least
#print axioms kerN_iff_contextEquivalent
#print axioms kerNorm_of_same
#print axioms kerNorm_wiredCut
