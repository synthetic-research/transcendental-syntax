import Lean
import Probe.ResidualAgreement
import Probe.ResidualStructure

/-!
# Probe (research only, #58 C3): axiom audit of R2 steps 5 and 6

Building this module audits every declaration of the modules listed in `audited`, as
`Probe/ResidualAudit.lean` and `Probe/ResidualAuditR2.lean` do for the earlier steps: the axioms
each declaration depends on are read with `Lean.collectAxioms`, and the build fails if any is
outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both introduce
such an axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.ResidualAgreement, `Probe.ResidualStructure]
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

-- step 6, the policies on admissible cut interfaces
#print axioms cut_unifiable
#print axioms cut_partner
#print axioms noSelectedRay_contracted_of_partner
#print axioms dropRaysAt_eq_self
#print axioms dropStarsAt_eq_self
#print axioms policies_agree_of_admissible
#print axioms wiredPolicies_agree_of_admissible
-- step 5, the structural form of N
#print axioms exists_covering
#print axioms Covering.linked
#print axioms Covering.star_variant
#print axioms Covering.wire_variant
#print axioms Covering.contracted_equivalent
#print axioms frozenCut_wiring_structural
#print axioms normAt_structural
#print axioms normList_structural
#print axioms norm_structural
#print axioms norm_same_iff_structural
#print axioms occurrence_normAt
#print axioms covered_structAt
#print axioms occurrence_norm
