import Lean

/-!
Issue #170, Experiment B: enforce **zero transitive axioms** on
specific substantive declarations in the witness-carrying one-link
experiment. This is stricter than the repository-wide three-axiom
allowlist and does not modify that existing audit.
-/

open Lean

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Experiments.ConstructiveOneLink }] {} 0
  let declarations : List Name := [
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.Linkable.reverse".toName,
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.Output.observes_iff".toName,
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.reverse_preserves_observation".toName,
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.output_distinct_occurrences".toName,
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.concrete_link".toName,
    "TranscendentalSyntax.SourceStellar.ConstructiveOneLink.concrete_equal_residuals_distinct_occurrences".toName
  ]
  let mut failures := 0
  for c in declarations do
    unless env.contains c do
      IO.eprintln s!"Missing constructive experiment declaration: {c}"
      failures := failures + 1
      continue
    let axioms := (collectAxioms c : StateM Environment (Array Name)).run' env
    if axioms.isEmpty then
      IO.println s!"{c}: []"
    else
      IO.eprintln s!"{c} depends on {axioms.toList}"
      failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"{failures} zero-axiom check(s) failed."
    return 1
  IO.println s!"All {declarations.length} constructive experiment theorems have no recorded axioms."
  return 0
