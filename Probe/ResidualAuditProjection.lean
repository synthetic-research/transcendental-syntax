import Lean
import Probe.ResidualProjection

/-!
# Probe (research only, #58 C3): axiom audit of the R2 step-4 witnesses

Building this module audits every declaration of `Probe/ResidualProjection.lean`, as the other
residual audits do: the axioms each declaration depends on are read with `Lean.collectAxioms`, and
the build fails if any is outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and
`native_decide` both introduce such an axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.ResidualProjection]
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

#print axioms hasPlainRay_of_plainSite
#print axioms occurs_of_plainSite
#print axioms sameP_not_kerNorm_plain
#print axioms sameP_not_kerNorm_frozen
#print axioms kerNorm_not_sameP_missing
#print axioms kerNorm_iff_of_admissible
