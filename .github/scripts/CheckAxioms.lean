import Lean

/-!
# CI check: axioms outside the root library

The axiom audit run by `lean-action` covers the root library
`TranscendentalSyntax` only. This check covers the rest: the `Calibration` and
`Experiments` libraries, and the `TranscendentalSyntax.Correspondence` bridge,
which the root does not import. It fails if any of their declarations depends
on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; `sorry`
and `native_decide` both introduce such axioms.

Run from the repository root after `lake build` and
`lake build TranscendentalSyntax.Correspondence`:

    lake env lean --run .github/scripts/CheckAxioms.lean

Extra module names on the command line are imported and audited too, if they
lie in an audited library. CI uses this to check that the audit reports a
planted `sorry`.
-/

open Lean

/-- Modules whose declarations this check audits. -/
def audited (n : Name) : Bool :=
  (`Calibration).isPrefixOf n || (`Experiments).isPrefixOf n ||
    n == `TranscendentalSyntax.Correspondence

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `collectAxioms` only reads the environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let extra := args.toArray.map fun a => ({ module := a.toName } : Import)
  let env ← importModules (#[{ module := `Calibration }, { module := `Experiments },
    { module := `TranscendentalSyntax.Correspondence }] ++ extra) {} 0
  let names := env.header.moduleNames
  let mut count := 0
  let mut failures := 0
  for i in [0:names.size] do
    unless audited names[i]! do continue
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
