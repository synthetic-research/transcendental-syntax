import Lean
import TranscendentalSyntax.CellSequentialisation

/-!
# Axiom audit of layer 2 (WP2, research only, #58 C3)

Running this file audits every declaration of the six modules of layer 2 listed in `audited`:
`CellNets`, `CellNetDesequentialisation`, `CellDerivationPermutation`, `CellNetColouring`,
`CellNetSplitting` and `CellSequentialisation`. The axioms each declaration depends on are read
with `Lean.collectAxioms`, private and auxiliary declarations included, and the run fails if any
is outside `propext`, `Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both
introduce such an axiom). It also fails if one of the six modules imports a project module whose
declarations it does not use, as the CI's import check would. The `#print axioms` lines then show
the two theorems and the design's internal statements W2.1–W2.7.

The file is outside the libraries, so that a later cut to main is a cut of whole library files.
Run it from the repository root after `lake build TranscendentalSyntax.CellSequentialisation`:

    lake env lean scripts/CellNetsAudit.lean
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`TranscendentalSyntax.CellNets,
    `TranscendentalSyntax.CellNetDesequentialisation,
    `TranscendentalSyntax.CellDerivationPermutation, `TranscendentalSyntax.CellNetColouring,
    `TranscendentalSyntax.CellNetSplitting, `TranscendentalSyntax.CellSequentialisation]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    unless audited.contains names[i]! do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    let mut used : NameSet := {}
    for c in data.constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
    for ci in data.constants do
      let refs := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for c in refs do
        if let some j := env.getModuleIdxFor? c then
          used := used.insert names[j.toNat]!
    for imp in data.imports do
      if (`TranscendentalSyntax).isPrefixOf imp.module && !used.contains imp.module then
        bad := bad.push s!"{names[i]!} imports {imp.module} but uses nothing it defines"
  unless bad.isEmpty do
    throwError m!"audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = audited.length do
    throwError m!"audit found {modules} of the {audited.length} modules"
  logInfo m!"Audited {count} declarations in {modules} modules: all within \
    propext, Classical.choice, Quot.sound; every project import is used."

open TranscendentalSyntax.MLL.CellNets

-- CellSequentialisation (P): the two theorems
#print axioms desequentialises
#print axioms sequentialises
#print axioms seq_plc
#print axioms seq_par
#print axioms seq_tensor
#print axioms seq_lits
#print axioms exists_head_splitting_tensor
-- CellNetDesequentialisation (S): W2.1
#print axioms cellsAt_covers_isTree
#print axioms desequentialises_cells
-- CellNetColouring (S): W2.2, W2.4
#print axioms noCuspFreeCycle
#print axioms exists_splitting_tensor
-- CellNetSplitting (S): W2.5, W2.6
#print axioms CNet.unpar_correct_connected
#print axioms split_tensor
-- CellDerivationPermutation (S): W2.7
#print axioms CDeriv.exists_perm
#print axioms CNet.ofPerm_correct
#print axioms CNet.ofPerm_connected
