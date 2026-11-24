import Lean
import Probe.RawCutExamples

/-!
# Probe (research only, #58 C3): axiom audit of the raw cut against the wired cut

Building this module audits every declaration of `Probe/PendantStars.lean`, `Probe/RawCut.lean` and
`Probe/RawCutExamples.lean`, as the other audits do: the axioms each declaration depends on are read
with `Lean.collectAxioms`, and the build fails if any is outside `propext`, `Classical.choice` and
`Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). The `#print axioms` lines
show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`Probe.PendantStars, `Probe.RawCut, `Probe.RawCutExamples]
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

open TranscendentalSyntax.MLL.ProbeRawCut

#print axioms Pendants.frozenContraction_equivalent
#print axioms frozenCut_structAt_left
#print axioms frozenCut_structAt_right
#print axioms structAt_relocate
#print axioms wiredCut_same_frozenCut
#print axioms wiredCut_same_frozenCut_right
#print axioms frozenCut_same_wiredCut
#print axioms frozenCut_address
#print axioms frozenCut_insert_identity
#print axioms frozenCut_normAt_left
#print axioms frozenCut_normAt_right
#print axioms norm_frozenCut
#print axioms normAt_frozenCut_left
#print axioms normAt_frozenCut_right
#print axioms raw_wired_not_equivalent
#print axioms raw_wired_not_same_empty
#print axioms posPair_raw_wired
