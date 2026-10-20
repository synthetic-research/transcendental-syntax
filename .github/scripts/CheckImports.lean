import Lean

/-!
# CI check: every project import is used

Each import of a project module (`TranscendentalSyntax.…`, `Calibration.…`
or `Experiments.…`) in a project module must be used: the module must
reference at least one declaration defined in the imported module.
FiniteModel modules are not checked. An import kept only for what it brings
in transitively is reported,
so the import graph keeps reflecting real dependencies instead of the order
in which modules were written.

Run from the repository root after `lake build`, which builds all three
libraries, and `lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/CheckImports.lean

An import needed for a reason this check cannot see, such as notation, can be
kept by ending its line with `-- import-check: keep`.
-/

open Lean

/-- Modules of the project's three libraries. -/
def inProject (n : Name) : Bool :=
  (`TranscendentalSyntax).isPrefixOf n || (`Calibration).isPrefixOf n ||
    (`Experiments).isPrefixOf n

/-- Checked modules: every project module except the provisional finite model
and the three aggregate roots, whose job is to import everything. -/
def isChecked (n : Name) : Bool :=
  inProject n && !(`TranscendentalSyntax.FiniteModel).isPrefixOf n &&
    !([`TranscendentalSyntax, `Calibration, `Experiments].contains n)

/-- Equation and induction lemmas are generated in whichever module first needs
them, so a use of one counts as a use of its parent declaration. -/
def owner (env : Environment) : Name → Name
  | c@(.str p s) =>
    if (s.startsWith "eq_" || s == "induct" || s == "mutual_induct" ||
        s == "fun_cases" || s == "induct_unfolding") && env.contains p then p else c
  | c => c

/-- Imports whose line ends with the `-- import-check: keep` marker. -/
def keptImports (path : System.FilePath) : IO NameSet := do
  let mut kept : NameSet := {}
  for line in ← IO.FS.lines path do
    if line.startsWith "import " && (line.splitOn "-- import-check: keep").length > 1 then
      let module := ((line.drop 7).takeWhile (fun c => !c.isWhitespace)).toString
      kept := kept.insert module.toName
  return kept

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TranscendentalSyntax }, { module := `Calibration },
    { module := `Experiments }, { module := `TranscendentalSyntax.BinaryUnifierCorrespondence }] {} 0
  let names := env.header.moduleNames
  let mut failures := 0
  for i in [0:names.size] do
    let m := names[i]!
    unless isChecked m do continue
    let data := env.header.moduleData[i]!
    let mut used : NameSet := {}
    for ci in data.constants do
      let refs := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for c in refs do
        if let some j := env.getModuleIdxFor? (owner env c) then
          used := used.insert names[j.toNat]!
    let path : System.FilePath := (m.toString.replace "." "/") ++ ".lean"
    let kept ← keptImports path
    for imp in data.imports do
      let n := imp.module
      if inProject n && !used.contains n && !kept.contains n then
        IO.eprintln s!"{path}: imports {n} but uses nothing it defines"
        failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"{failures} unused import(s). Import the modules whose declarations you use \
      directly; if an import was needed only for what it brings in transitively, import those \
      modules instead."
    return 1
  IO.println "Every project import is used."
  return 0
