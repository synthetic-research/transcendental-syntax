import Lean
import Mut.PermutationCount
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in [``TranscendentalSyntax.PermutationCount.factorial, `TranscendentalSyntax.PermutationCount.factorial.match_1] do
    match env.find? n with
    | some (.defnInfo v) => logInfo m!"{n} := {v.value}\n (all: {v.all})"
    | some ci => logInfo m!"{n}: not a definition: {ci.type}"
    | none => logInfo m!"{n} missing"
