import Lean
open Lean
/-! Print `name<TAB>hash of its elaborated type` for every public declaration of the
three libraries and the bridge. With a rename file (`old<TAB>new` full names), the
type's constants are renamed first, including auxiliary constants under a renamed
name, and the declaration is printed under its new name. -/
partial def renameName (m : Std.HashMap Name Name) : Name → Option Name
  | n => match m.get? n with
    | some n' => some n'
    | none => match n with
      | .str p s => (renameName m p).map (Name.str · s)
      | .num p k => (renameName m p).map (Name.num · k)
      | .anonymous => none
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TranscendentalSyntax }, { module := `Calibration },
    { module := `Experiments }, { module := `TranscendentalSyntax.BinaryUnifierCorrespondence }] {} 0
  let mut m : Std.HashMap Name Name := {}
  if h : 0 < args.length then
    for line in (← IO.FS.lines args[0]) do
      match line.splitOn "\t" with
      | [a, b] => m := m.insert a.toName b.toName
      | _ => pure ()
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`TranscendentalSyntax).isPrefixOf mod || (`Calibration).isPrefixOf mod || (`Experiments).isPrefixOf mod do continue
    if (`TranscendentalSyntax.FiniteModel).isPrefixOf mod then continue
    if n.isInternal then continue
    let ty := ci.type.replace fun e => match e with
      | .const c us => (renameName m c).map fun c' => .const c' us
      | _ => none
    IO.println s!"{(renameName m n).getD n}\t{hash ty}"
