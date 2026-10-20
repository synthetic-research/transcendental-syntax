import Lean

/-!
# CI check: axioms of the bridge

The axiom audit run by `lean-action` imports only the root library
`TranscendentalSyntax`, which does not import the bridge
`TranscendentalSyntax.BinaryUnifierCorrespondence`. This check audits
every declaration of the bridge, and through `collectAxioms` everything
those declarations use, including the `FiniteModel` modules the bridge
imports. It fails if any of them depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`; `sorry` and
`native_decide` both introduce such axioms.

Run from the repository root after
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/CheckAxioms.lean

Extra module names on the command line are imported and audited too. CI
uses this to check that the audit reports a planted `sorry`.
-/

open Lean

def bridge : Name := `TranscendentalSyntax.BinaryUnifierCorrespondence

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `collectAxioms` only reads the environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let audited := bridge :: args.map String.toName
  let env ← importModules (audited.toArray.map fun m => ({ module := m } : Import)) {} 0
  let names := env.header.moduleNames
  let mut count := 0
  let mut failures := 0
  for i in [0:names.size] do
    unless audited.contains names[i]! do continue
    for c in env.header.moduleData[i]!.constNames do
      count := count + 1
      let axs := ((collectAxioms c : StateM Environment (Array Name)).run' env).filter
        (!allowed.contains ·)
      unless axs.isEmpty do
        IO.eprintln s!"{c} depends on {axs.toList}"
        failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"{failures} declaration(s) depend on disallowed axioms."
    return 1
  IO.println s!"Audited {count} declarations: all within propext, Classical.choice, Quot.sound."
  return 0
