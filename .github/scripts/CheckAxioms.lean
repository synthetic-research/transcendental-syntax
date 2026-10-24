import Lean

/-!
# CI check: the axioms of every project declaration

Audits every declaration of the three libraries `TranscendentalSyntax`,
`Calibration` and `Experiments`, including the bridge family
`TranscendentalSyntax.BinaryUnifier*` and the `FiniteModel` modules it
imports. It fails if any of them depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`; `sorry` and `native_decide` both
introduce such axioms.

The modules are found in the source tree: each library's aggregate root
(`TranscendentalSyntax.lean`, `Calibration.lean`, `Experiments.lean`) and
every `.lean` file under its directory. The audit therefore depends neither on
what the roots import nor on the order of the libraries in `lakefile.toml`. A
module that has not been built makes the check fail.

Each declaration's axioms are read from the sets that Lean records when it
compiles a module, which `#print axioms` also reads. Within a cycle of
declarations, such as an inductive type and its constructors, one member's set
can miss an axiom that reaches it only through another member, but every axiom
is in the set of each declaration that uses it directly. Since every project
declaration is audited, a `sorry`, `native_decide` or `axiom` in the project is
reported, though not necessarily at every declaration that depends on it.

Run from the repository root after `lake build` and
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/CheckAxioms.lean

Extra module names on the command line are imported and audited too. CI checks
that the audit, run as above, reports a `sorry` planted in a new module of
each library, and, in the main library's, a `native_decide`, a project `axiom`,
a use of it and a use of that use.
-/

open Lean

/-- The project's libraries. Each has an aggregate root `L.lean` and its
modules under `L/`; the bridge and `FiniteModel/` are under
`TranscendentalSyntax/`. -/
def libraries : List Name := [`TranscendentalSyntax, `Calibration, `Experiments]

/-- The modules whose source files are under `dir`, at any depth. -/
partial def modulesUnder (dir : System.FilePath) : IO (Array Name) := do
  let mut found := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      found := found ++ (← modulesUnder entry.path)
    else if entry.path.extension == some "lean" then
      found := found.push
        ((entry.path.withExtension "").components.foldl Name.mkStr .anonymous)
  return found

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `collectAxioms` only reads the environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

-- `unsafe` for `enableInitializersExecution`: the recorded axiom sets are
-- environment-extension data, which `importModules` loads only after it.
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let extra := args.map String.toName
  let mut modules := extra.toArray
  for lib in libraries do
    modules := (modules.push lib) ++ (← modulesUnder ⟨lib.toString⟩)
  let env ← importModules (modules.map ({ module := · })) {} 0 (loadExts := true)
  let names := env.header.moduleNames
  let mut audited := 0
  let mut count := 0
  let mut failures := 0
  for i in [0:names.size] do
    unless libraries.any (·.isPrefixOf names[i]!) || extra.contains names[i]! do continue
    audited := audited + 1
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
  IO.println s!"Audited {count} declarations in {audited} modules: all within propext, \
    Classical.choice, Quot.sound."
  return 0
