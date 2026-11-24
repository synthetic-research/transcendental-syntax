import Lean
import Probe.ResidualRepresentable

/-!
# Probe (research only, #58 C3): axiom audit of representability up to `~N` (R2, §6.3)

Building this module audits every declaration of `Probe/ResidualRepresentable.lean`, as the other
residual audits do: the axioms each declaration depends on are read with `Lean.collectAxioms`, and
the build fails if any is outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and
`native_decide` both introduce such an axiom). The `#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.ResidualRepresentable]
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

#print axioms isCotensorN_iff
#print axioms norm_wiredCut_admissible
#print axioms isTensorN_of_isTensor
#print axioms isCotensorN_of_isCotensor
#print axioms tensorWires_isTensorN
#print axioms tensorArrow_isTensorN
#print axioms tensorArrow_isCotensorN
#print axioms inertStar_composite_kerNorm
