import Lean
import Probe.MultiplicativeExamples

/-!
# Probe (research only, #58 C3): axiom audit of the multiplicative probes (M0, M1)

Building this module audits every declaration of `Probe.MultiplicativePar`,
`Probe.MultiplicativeTensor` and `Probe.MultiplicativeExamples`: the axioms each declaration depends
on are read with `Lean.collectAxioms`, and the build fails if any is outside `propext`,
`Classical.choice` and `Quot.sound` (`sorry` and `native_decide` both introduce such an axiom). The
`#print axioms` lines show the headline results.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    let n := names[i]!
    unless n == `Probe.MultiplicativePar || n == `Probe.MultiplicativeTensor ||
      n == `Probe.MultiplicativeExamples do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = 3 do
    throwError m!"axiom audit found {modules} of the 3 multiplicative modules"
  logInfo m!"Audited {count} declarations in {modules} multiplicative modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.ProbeMultiplicative

-- M0
#print axioms placed_pair
#print axioms tests_tensor_eq_placed
#print axioms placed_par_cons
#print axioms placed_par_middle
#print axioms image_placed_par
#print axioms placed_par_iff
#print axioms image_neg_placed_par
-- M1
#print axioms placed_tensor
#print axioms tensor_isMorphism
#print axioms par_isMorphism
#print axioms tensor_isAdmissible_iff
#print axioms par_isAdmissible_iff
#print axioms placed_tensorWires
#print axioms tensorCut_mem
#print axioms tensorCut_equivalent
#print axioms tensorCut_equivalent_union
#print axioms tensorCut_isMorphism
#print axioms tensorCut_isAdmissible_iff
#print axioms tensorCut_plainSite_union_iff
#print axioms tensorMor_isMorphism
#print axioms tensorMor_isAdmissible_iff
#print axioms tensorMor_rootIdent
#print axioms tensorCut_equivalent_tensorMor
-- examples
#print axioms genericPairAt_not_par
#print axioms tensorCut_inertStar_not_union
