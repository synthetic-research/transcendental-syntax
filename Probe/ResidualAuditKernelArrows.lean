import Lean
import Probe.ResidualKernelArrows

/-!
# Probe (research only, #58 C3): axiom audit of the kernel of `N` on arrows (R2, §6.1–2)

Building this module audits every declaration of `Probe/ResidualKernelArrows.lean`, as the other
residual audits do: the axioms each declaration depends on are read with `Lean.collectAxioms`, and
the build fails if any is outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and
`native_decide` both introduce such an axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.ResidualKernelArrows]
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

-- item 1, the unit laws
#print axioms kerNorm_normAt
#print axioms kerNorm_unit
#print axioms kerNorm_unit_left
-- item 2, minimality
#print axioms ArrowUnitalCongruence.unit_left
#print axioms kerNorm_arrowUnitalCongruence
#print axioms rel_norm
#print axioms kerNorm_le
#print axioms kerNorm_least
