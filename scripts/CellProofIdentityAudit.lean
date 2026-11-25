import Lean
import TranscendentalSyntax.CellProofIdentity
import TranscendentalSyntax.CellDerivationExchange
import TranscendentalSyntax.CellDerivationCommutation

/-!
# Axiom audit of the proof identity for cell derivations (research only, #58 C3)

Running this file audits every declaration of the eight modules of the proof identity, listed in
`audited`:
- the interfaces `CoxeterWords` and `CellDerivationMoves` (WP-I);
- Fact C, `CoxeterPresentation` (WP-C);
- the o-derivation facts shared by both layers, `ODerivations`;
- the exchange layer, `CellDerivationExchange` (WP-X);
- the graph lemmas `CellNetSides` (WP-K1) and the commutation layer `CellDerivationCommutation`
  (WP-K2);
- the assembly, `CellProofIdentity` (WP-P).

The axioms each declaration depends on are read with `Lean.collectAxioms`, private and auxiliary
declarations included, and the run fails if any is outside `propext`, `Classical.choice` and
`Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). It also fails if one of
the modules imports a project module whose declarations it does not use, as the CI's import check
would. The `#print axioms` lines then show the cast lemmas of the interface, the statements of the
design's §4.4 (`lit/proof-identity-design.md`, the WP-X block), Theorem X, and the assembly of
§4.3. `CellNetSidesAudit` and `CellDerivationCommutationAudit` show the other packages' statements.

The file is outside the libraries, so that a later cut to main is a cut of whole library files.
Run it from the repository root after `lake build TranscendentalSyntax.CellProofIdentity
TranscendentalSyntax.CellDerivationExchange TranscendentalSyntax.CellDerivationCommutation`:

    lake env lean scripts/CellProofIdentityAudit.lean
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`TranscendentalSyntax.CoxeterWords,
    `TranscendentalSyntax.CellDerivationMoves, `TranscendentalSyntax.CoxeterPresentation,
    `TranscendentalSyntax.ODerivations, `TranscendentalSyntax.CellDerivationExchange,
    `TranscendentalSyntax.CellNetSides, `TranscendentalSyntax.CellDerivationCommutation,
    `TranscendentalSyntax.CellProofIdentity]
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

open TranscendentalSyntax TranscendentalSyntax.MLL.CellNets

-- WP-I: the cast lemmas of the interface
#print axioms Coxeter.swapAt_swapAt
#print axioms Coxeter.swapAt_braid
#print axioms Coxeter.swapAt_far
#print axioms Coxeter.swapAt_tensorL
#print axioms Coxeter.swapAt_tensorR
#print axioms Coxeter.take_append_getElem
#print axioms Coxeter.swapAt_eq_take_append
#print axioms Coxeter.swapAt_of_length_le
#print axioms swapAt_eq_coxeter
-- §4.4, WP-X: the statements
#print axioms CDeriv.cellsAt_exchAt
#print axioms CDeriv.erase_exchAt
#print axioms CDeriv.erase_exchWord
#print axioms CDeriv.cells_erase
#print axioms CDeriv.erase_of
#print axioms CDeriv.XEquiv.erase_eq
#print axioms CDeriv.exchWord_congr
#print axioms CDeriv.exchWord_congr_of_action
#print axioms CDeriv.par_exchWord
#print axioms CDeriv.tensor_exchWord_left
#print axioms CDeriv.tensor_exchWord_right
#print axioms CDeriv.xequiv_of_erase
-- Theorem X: with Fact C as an argument, and with Fact C
#print axioms exchangeLayer
#print axioms CDeriv.erase_eq_iff_xequiv
-- §4.3, WP-P: the assembly
#print axioms proofIdentity_of
-- The theorem: Fact C, Theorem K, and proof identity
#print axioms Coxeter.presentation
#print axioms commutationLayer
#print axioms proofIdentity
#print axioms CDeriv.cellsAt_perm_iff
