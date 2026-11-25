import Lean
import TranscendentalSyntax.LocalYeo
import TranscendentalSyntax.LocalYeoPerm

/-!
# Axiom audit of layer 1 (WP1, research only, #58 C3)

Running this file audits every declaration of the five modules of layer 1 that are listed in
`audited`: `LocalYeoGraphs`, `LocalYeoPaths`, `LocalYeoCusps`, `LocalYeo` and `LocalYeoPerm`. The axioms each
declaration depends on are read with `Lean.collectAxioms`, private and auxiliary declarations
included, and the run fails if any is outside `propext`, `Classical.choice` and `Quot.sound`
(`sorry` and `native_decide` both introduce such an axiom). The `#print axioms` lines then show
every declaration named in the five sources, `principle` first.

The file is outside the libraries, so that a later cut to main is a cut of whole library files.
Run it from the repository root after
`lake build TranscendentalSyntax.LocalYeo TranscendentalSyntax.LocalYeoPerm`:

    lake env lean scripts/LocalYeoAudit.lean
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [`TranscendentalSyntax.LocalYeoGraphs,
    `TranscendentalSyntax.LocalYeoPaths, `TranscendentalSyntax.LocalYeoCusps,
    `TranscendentalSyntax.LocalYeo, `TranscendentalSyntax.LocalYeoPerm]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    unless audited.contains names[i]! do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = audited.length do
    throwError m!"axiom audit found {modules} of the {audited.length} modules"
  logInfo m!"Audited {count} declarations in {modules} modules: all within \
    propext, Classical.choice, Quot.sound."

open TranscendentalSyntax.MLL.LocalYeo

-- LocalYeo (P): SplitsAt and the principle
#print axioms principle
#print axioms CGraph.ReachAvoid.exists_path
#print axioms CGraph.Splitting.splitsAt
-- LocalYeoPerm (S): the order of the edges does not matter
#print axioms exists_index_map_of_perm
#print axioms CGraph.moveDart
#print axioms CGraph.tail_moveDart
#print axioms CGraph.head_moveDart
#print axioms CGraph.tailColour_moveDart
#print axioms CGraph.headColour_moveDart
#print axioms CGraph.ReachAvoid.move
#print axioms CGraph.reachAvoid_of_perm
#print axioms CGraph.splitsAt_of_perm
-- LocalYeoCusps (S): Lemma 2.5 to Lemma 3.7
#print axioms CGraph.IsCycleAt.last_ne_first
#print axioms CGraph.IsCycleAt.endColour_ne
#print axioms CGraph.IsCycleAt.fact_2_3
#print axioms CGraph.IsCycleAt.prefix_path
#print axioms CGraph.cuspMinimisation_oriented
#print axioms CGraph.cuspMinimisation
#print axioms CGraph.MinCycle
#print axioms CGraph.HasCuspAt
#print axioms CGraph.Splitting
#print axioms CGraph.splitting_iff
#print axioms CGraph.exists_minCycle_iff
#print axioms CGraph.MinCycle.reverse
#print axioms CGraph.MinCycle.cuspCycling
#print axioms CGraph.reachesVia_append
#print axioms CGraph.before_irrefl
#print axioms CGraph.before_trans
#print axioms CGraph.exists_cuspPoint_before
#print axioms CGraph.splitting_of_maximal
#print axioms CGraph.lemma_3_7
#print axioms CGraph.before_along
-- LocalYeoPaths (S): walks, paths, cycles, counting cusps
#print axioms CGraph.back
#print axioms CGraph.IsWalk
#print axioms CGraph.vlist
#print axioms CGraph.IsPath
#print axioms CGraph.reversePath
#print axioms CGraph.IsCycleAt
#print axioms CGraph.startColour
#print axioms CGraph.endColour
#print axioms CGraph.cuspNum
#print axioms CGraph.cusps
#print axioms CGraph.junc
#print axioms CGraph.closedCusps
#print axioms CGraph.back_fst
#print axioms CGraph.tail_back
#print axioms CGraph.head_back
#print axioms CGraph.tailColour_back
#print axioms CGraph.headColour_back
#print axioms CGraph.back_back
#print axioms CGraph.back_injective
#print axioms CGraph.tail_ne_head
#print axioms CGraph.eq_or_eq_back
#print axioms CGraph.eq_of_fst_eq_of_tail_eq
#print axioms CGraph.eq_of_fst_eq_of_head_eq
#print axioms CGraph.ends_of_fst_eq
#print axioms CGraph.isWalk_nil
#print axioms CGraph.isWalk_cons
#print axioms CGraph.isWalk_append
#print axioms CGraph.IsWalk.append
#print axioms CGraph.IsWalk.unique
#print axioms CGraph.IsWalk.start
#print axioms CGraph.vlist_nil
#print axioms CGraph.vlist_cons
#print axioms CGraph.vlist_append
#print axioms CGraph.mem_vlist
#print axioms CGraph.start_mem_vlist
#print axioms CGraph.head_mem_vlist
#print axioms CGraph.IsWalk.vlist_eq
#print axioms CGraph.IsWalk.end_mem
#print axioms CGraph.IsWalk.tail_mem
#print axioms CGraph.IsWalk.head_getLast
#print axioms CGraph.IsWalk.end_mem_map_head
#print axioms CGraph.reversePath_nil
#print axioms CGraph.reversePath_cons
#print axioms CGraph.reversePath_append
#print axioms CGraph.reversePath_reversePath
#print axioms CGraph.reversePath_eq_nil
#print axioms CGraph.map_fst_reversePath
#print axioms CGraph.map_head_reversePath
#print axioms CGraph.map_tail_reversePath
#print axioms CGraph.mem_reversePath
#print axioms CGraph.head?_reversePath
#print axioms CGraph.getLast?_reversePath
#print axioms CGraph.IsWalk.reverse
#print axioms CGraph.IsWalk.vlist_reverse
#print axioms CGraph.mem_vlist_reverse
#print axioms CGraph.IsPath.walk
#print axioms CGraph.IsPath.nodup
#print axioms CGraph.isPath_nil
#print axioms CGraph.IsPath.reverse
#print axioms CGraph.IsPath.cons_iff
#print axioms CGraph.IsPath.ne
#print axioms CGraph.IsPath.edges_nodup
#print axioms CGraph.IsPath.append
#print axioms CGraph.IsPath.touch_start
#print axioms CGraph.IsPath.touch_end
#print axioms CGraph.IsWalk.split_at_head
#print axioms CGraph.IsWalk.split_at_vlist
#print axioms CGraph.IsWalk.first_hit
#print axioms CGraph.IsPath.prefix
#print axioms CGraph.IsPath.suffix
#print axioms CGraph.IsWalk.exists_path
#print axioms CGraph.IsCycleAt.ne_nil
#print axioms CGraph.IsCycleAt.walk
#print axioms CGraph.IsCycleAt.edges
#print axioms CGraph.IsCycleAt.heads
#print axioms CGraph.IsWalk.perm_tail_head
#print axioms CGraph.IsCycleAt.tails
#print axioms CGraph.IsCycleAt.source_mem_heads
#print axioms CGraph.IsCycleAt.exists_cons_cons
#print axioms CGraph.isCycleAt_append
#print axioms CGraph.IsCycleAt.reverse
#print axioms CGraph.IsCycleAt.rotate
#print axioms CGraph.startColour_nil
#print axioms CGraph.endColour_nil
#print axioms CGraph.startColour_cons
#print axioms CGraph.startColour_append
#print axioms CGraph.endColour_append
#print axioms CGraph.startColour_reversePath
#print axioms CGraph.endColour_reversePath
#print axioms CGraph.startColour_eq
#print axioms CGraph.endColour_eq
#print axioms CGraph.cuspNum_le_one
#print axioms CGraph.cuspNum_eq_zero_iff
#print axioms CGraph.cuspNum_eq_one_iff
#print axioms CGraph.cuspNum_back
#print axioms CGraph.cusps_nil
#print axioms CGraph.cusps_singleton
#print axioms CGraph.cusps_cons_cons
#print axioms CGraph.junc_eq
#print axioms CGraph.junc_nil_left
#print axioms CGraph.junc_nil_right
#print axioms CGraph.junc_le_one
#print axioms CGraph.junc_append_left
#print axioms CGraph.junc_append_right
#print axioms CGraph.junc_cons_left_of_ne_nil
#print axioms CGraph.junc_reversePath
#print axioms CGraph.junc_eq_zero_of_colour
#print axioms CGraph.colour_eq_of_junc_eq_one
#print axioms CGraph.junc_eq_one_iff
#print axioms CGraph.colour_ne_of_junc_eq_zero
#print axioms CGraph.cusps_append
#print axioms CGraph.cusps_reversePath
#print axioms CGraph.closedCusps_reversePath
#print axioms CGraph.cusps_le_append_left
#print axioms CGraph.exists_first_cusp
#print axioms CGraph.dartChain_false_iff
#print axioms CGraph.dartChain_cusp_iff
#print axioms CGraph.verts_eq
#print axioms CGraph.isCycle_iff
#print axioms CGraph.cuspFreeCycle_iff
#print axioms CGraph.IsCycleAt.cuspFreeCycle
#print axioms CGraph.simpleOpen_iff
#print axioms CGraph.reachesVia_iff
-- LocalYeoGraphs (P): the interface, definitions only
#print axioms CEdge
#print axioms CGraph
#print axioms CGraph.Dart
#print axioms CGraph.tail
#print axioms CGraph.head
#print axioms CGraph.tailColour
#print axioms CGraph.headColour
#print axioms CGraph.vertices
#print axioms CGraph.Cusp
#print axioms CGraph.Trail
#print axioms CGraph.verts
#print axioms CGraph.SimpleOpen
#print axioms CGraph.IsCycle
#print axioms CGraph.CuspFree
#print axioms CGraph.CuspFreeCycle
#print axioms CGraph.NoCuspFreeCycle
#print axioms CGraph.CuspPoint
#print axioms CGraph.ReachesVia
#print axioms CGraph.Before
#print axioms CGraph.Reach
#print axioms CGraph.ReachAvoid
#print axioms CGraph.SplitsAt
#print axioms CGraph.Acyclic
#print axioms CGraph.Connected
#print axioms CGraph.IsTree
#print axioms Principle
