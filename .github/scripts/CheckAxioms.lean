import Lean

/-!
# CI check: axioms outside the root library

The axiom audit run by `lean-action` imports only the root library
`TranscendentalSyntax`. This check covers the rest: every declaration of
the `Calibration` and `Experiments` libraries and of the bridge family
`TranscendentalSyntax.BinaryUnifier*`, and through
`collectAxioms` everything those declarations use, including the
`FiniteModel` modules the bridge imports. It fails if any of them depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`; `sorry` and
`native_decide` both introduce such axioms.

Run from the repository root after `lake build` and
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/CheckAxioms.lean

Extra module names on the command line are imported and audited too. CI
uses this to check that the audit reports a planted `sorry`.
-/

open Lean

def bridge : Name := `TranscendentalSyntax.BinaryUnifierCorrespondence

/-- The bridge family: `TranscendentalSyntax.BinaryUnifier*`. Importing `bridge`
loads all of it. -/
def inBridge (n : Name) : Bool :=
  "TranscendentalSyntax.BinaryUnifier".isPrefixOf n.toString

/-- Modules this check audits, besides any named on the command line. -/
def audited (n : Name) : Bool :=
  (`Calibration).isPrefixOf n || (`Experiments).isPrefixOf n || inBridge n

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `collectAxioms` only reads the environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let extra := args.map String.toName
  let roots := [`Calibration, `Experiments, bridge] ++ extra
  let env ← importModules (roots.toArray.map fun m => ({ module := m } : Import)) {} 0
  let names := env.header.moduleNames
  let mut count := 0
  let mut failures := 0
  for i in [0:names.size] do
    unless audited names[i]! || extra.contains names[i]! do continue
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
