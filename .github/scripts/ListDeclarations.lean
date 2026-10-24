import Lean

/-!
# Declarations of the project, for the blueprint ledger check

Prints every module of the project's three libraries (`TranscendentalSyntax.…`,
`Calibration.…` and `Experiments.…`, the bridge and the FiniteModel modules it
imports included) on a line of its own, followed by one line
`module<TAB>declaration` for each declaration the module adds. A private
declaration is listed under its user-facing name, with a third field
`private`. `check_blueprint_ledger.py` reads this list.

Run from the repository root after `lake build` and
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/ListDeclarations.lean > declarations.tsv
-/

open Lean

/-- Modules of the project's three libraries. -/
def inProject (n : Name) : Bool :=
  (`TranscendentalSyntax).isPrefixOf n || (`Calibration).isPrefixOf n ||
    (`Experiments).isPrefixOf n

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TranscendentalSyntax }, { module := `Calibration },
    { module := `Experiments }, { module := `TranscendentalSyntax.BinaryUnifierCorrespondence }] {} 0
  let names := env.header.moduleNames
  let out ← IO.getStdout
  for i in [0:names.size] do
    let m := names[i]!
    unless inProject m do continue
    out.putStrLn s!"{m}"
    for c in env.header.moduleData[i]!.constNames do
      match privateToUserName? c with
      | some user => out.putStrLn s!"{m}\t{user}\tprivate"
      | none => out.putStrLn s!"{m}\t{c}"
  return 0
