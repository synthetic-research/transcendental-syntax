import Lean
import TranscendentalSyntax.CellDerivationCommutation

/-!
# Axiom audit of WP-K2 (research only, #58 C3)

Running this file audits every declaration of `CellDerivationCommutation`, the commutation layer
(Theorem K). The axioms each declaration depends on are read with `Lean.collectAxioms`, private
and auxiliary declarations included, and the run fails if any is outside `propext`,
`Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). It
also fails if the module imports a project module whose declarations it does not use, as the CI's
import check would. The `#print axioms` lines then show the statements of the design's §4.4
(`lit/proof-identity-design.md`, the WP-K2 block) and Theorem K.

The file is outside the libraries, so that a later cut to main is a cut of whole library files.
Run it from the repository root after `lake build TranscendentalSyntax.CellDerivationCommutation`:

    lake env lean scripts/CellDerivationCommutationAudit.lean
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`TranscendentalSyntax.CellDerivationCommutation]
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

-- §4.4, WP-K2: the inversions of `ODeriv.Of`, and the o-derivation facts
#print axioms ODeriv.Of.ax_inv
#print axioms ODeriv.Of.par_inv
#print axioms ODeriv.Of.tensor_inv
#print axioms ODeriv.Of.par_inv_of_apart
#print axioms ODeriv.Of.tensor_inv_of_apart
#print axioms ODeriv.exists_cderiv
#print axioms ODeriv.Of.net
#print axioms ODeriv.Of.perm_of_apart
#print axioms ODeriv.StepIn.of_iff
#print axioms ODeriv.StepIn.cells_perm
#print axioms ODeriv.Equiv.of_iff
#print axioms ODeriv.Equiv.cells_perm
-- L4⅋, L4⊗ and L2
#print axioms ODeriv.exists_par_last
#print axioms ODeriv.exists_tensor_last
#print axioms ODeriv.tensor_premises_eq
-- Theorem K
#print axioms ODeriv.equiv_of_cells_perm
#print axioms commutationLayer
