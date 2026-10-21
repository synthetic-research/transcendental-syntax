import Lean

/-!
# Per-declaration transitive axiom dependency census

Read-only companion to `CheckAxioms.lean` (issue #170). Unlike that CI gate,
this reports *all* transitive dependencies returned by Lean's `collectAxioms`,
including the three currently permitted axioms. It does not relax the gate,
make claims about computability, or infer axioms from source-text keywords.

Run after building the three libraries and the certified unifier bridge:

    lake build
    lake build TranscendentalSyntax.BinaryUnifierCorrespondence
    lake env lean --run .github/scripts/ReportAxioms.lean > axiom-dependencies.tsv

The TSV has one row per declaration with columns
`module<TAB>declaration<TAB>axioms`; the last cell is a comma-separated
set of axiom names, or empty if there are none. Project modules include
primary/supporting theory, Calibration, Experiments, the bridge, and the
retained FiniteModel modules imported by the bridge. Standard Lean imports
are traversed as dependencies, but do not produce their own rows.

Generated helper names can occur in multiple imported module tables;
only the first occurrence is emitted. The `module` column gives that
first table (usually, but not necessarily, the defining module), not
which dependency introduced the axioms. A separate
dependency-path analysis is needed for that question.
-/

open Lean

/-- `collectAxioms` reads the imported environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- Only report declarations owned by this repository, including the
retained `TranscendentalSyntax.FiniteModel` dependencies. -/
def inProject (n : Name) : Bool :=
  (`TranscendentalSyntax).isPrefixOf n ||
    (`Calibration).isPrefixOf n ||
    (`Experiments).isPrefixOf n

def main (_args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let roots := #[`TranscendentalSyntax, `Calibration, `Experiments,
    `TranscendentalSyntax.BinaryUnifierCorrespondence]
  let env ← importModules (roots.map fun m => ({ module := m } : Import)) {} 0
  let names := env.header.moduleNames
  let mut count := 0
  let mut dependent := 0
  let mut duplicates := 0
  let mut seen : NameHashSet := {}
  IO.println "module\tdeclaration\taxioms"
  for i in [0:names.size] do
    let modName := names[i]!
    unless inProject modName do continue
    for c in env.header.moduleData[i]!.constNames do
      if seen.contains c then
        duplicates := duplicates + 1
        continue
      seen := seen.insert c
      let axs := (collectAxioms c : StateM Environment (Array Name)).run' env
      let axiomNames := String.intercalate "," (axs.toList.map fun a => a.toString)
      IO.println s!"{modName}\t{c}\t{axiomNames}"
      count := count + 1
      unless axs.isEmpty do
        dependent := dependent + 1
  if count == 0 then
    IO.eprintln "ReportAxioms: no project declarations found."
    return 1
  IO.eprintln s!"Reported {count} distinct project declarations; {dependent} have axiom dependencies ({duplicates} repeated module-table entries skipped)."
  return 0
