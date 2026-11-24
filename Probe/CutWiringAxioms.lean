import Lean
import Probe.CutWiringMembership
import Probe.FrozenCutRelocation

/-!
# Probe (W0 and R0, #58 C3): checks and the axiom audits of the cut wiring's membership and of the
# frozen cut's relocation

`placed_oneCutWiring` is the membership of the polarised cut wiring in the interpretation of the
sequent `⊢ A^⊥, A` placed with `A^⊥` at `(n, [])` and `A` at `(m, [])`. The checks below restate it at
two examples. Every main result of `Probe/CutWiringMembership.lean` depends only on `propext`,
`Classical.choice` and `Quot.sound`; `lake build Probe` prints the list for each.

For R0 (`Probe/FrozenCutRelocation.lean`), building this file also audits every declaration of that
module: it fails if any depends on an axiom outside those three (`sorry` and `native_decide` both
introduce one). The `#print axioms` lines at the end show its main results.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.CutWiring

/-- **The statement, as asked, for `n ≠ m`.** -/
example (A : Formula) (n m : Nat) (h : n ≠ m) :
    placed [(A.dual, (n, [])), (A, (m, []))] (oneCutWiring A n m) :=
  placed_oneCutWiring A h

/-- **The atom: one wire, `[−(n, [])(X), +(m, [])(X)]`.** -/
example (i n m : Nat) (h : n ≠ m) :
    placed [(.negAtom i, (n, [])), (.atom i, (m, []))]
      (ofPairs [((false, .address (n, [])), (true, .address (m, [])))]) :=
  (oneCutWiring_eq_ofPairs (.atom i) h) ▸ placed_oneCutWiring (.atom i) h

end TranscendentalSyntax.MLL.LocalisedStellar.CutWiring

open TranscendentalSyntax.MLL.LocalisedStellar.CutWiring

#print axioms links_etaExpansion
#print axioms oneVehicle_etaExpansion
#print axioms placed_etaWires_root
#print axioms image_tests_moves
#print axioms image_placedTests
#print axioms imageSites_placedSites
#print axioms image_placed
#print axioms exists_reloc_pair
#print axioms wires_relocate
#print axioms relocate_etaWires
#print axioms placed_etaWires
#print axioms isNegativeLeaf_route
#print axioms litNeg_dual
#print axioms cutWirePairs_eq_map
#print axioms cutNegSites_first
#print axioms cutNegSites_second
#print axioms flipPairAt_cutPairAt
#print axioms oneCutWiring_eq_ofPairs
#print axioms ofPairs_reoriented
#print axioms reoriented_wires
#print axioms oneCutWiring_presentationEquivalent
#print axioms placed_cutWires
#print axioms placed_oneCutWiring

/-! ## R0: the frozen cut and relocation -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:names.size] do
    unless names[i]! == `Probe.FrozenCutRelocation do continue
    modules := modules + 1
    for c in (env.header.moduleData[i]!).constNames do
      count := count + 1
      let axs ← collectAxioms c
      let disallowed := axs.filter (!allowed.contains ·)
      unless disallowed.isEmpty do
        bad := bad.push s!"{c} depends on {disallowed.toList}"
  unless bad.isEmpty do
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  unless modules = 1 do
    throwError m!"axiom audit did not find Probe.FrozenCutRelocation"
  logInfo m!"Audited {count} declarations of Probe.FrozenCutRelocation: all within \
    propext, Classical.choice, Quot.sound."

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation

open SourceStellar TreeExecution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The commutation asked, refuted**: up to the choice of presentation alone, the frozen
contraction does not commute with relocation. -/
example : ¬ ∀ (ρ : SiteRelocation) (L M : StableSite → Prop) (X : RawConstellation signature),
    Located M X →
      (freeze (ρ.imageSites L) (contracted hMGU (ρ.relocate X)
        (siteColours (ρ.imageSites L)))).PresentationEquivalent
        (ρ.relocate (freeze L (contracted hMGU X (siteColours L)))) := fun h => by
  refine not_frozenContraction_relocate hMGU
    (ρ := SiteRelocation.swap (.address (0, [])) (.address (1, []))) (ℓ := .address (0, [])) ?_ true
    (h _ _ (fun _ => True) _ ?_)
  · rw [SiteRelocation.swap_map_left]
    decide
  · exact (oneRay_universe plainTerm_X).2.mono fun _ _ => trivial

/-- **And as it holds**: up to the choice of presentation and the sites of plain rays. -/
example (ρ : SiteRelocation) (L M : StableSite → Prop) (X : RawConstellation signature)
    (hX : Located M X) :
    PlainSiteEquivalent
      (freeze (ρ.imageSites L) (contracted hMGU (ρ.relocate X) (siteColours (ρ.imageSites L))))
      (ρ.relocate (freeze L (contracted hMGU X (siteColours L)))) :=
  frozenContraction_relocate_sites hMGU hX

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation

open TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutRelocation

-- contraction and relocation
#print axioms contracted_across
#print axioms contracted_relocate
#print axioms execution_relocate
-- the frozen contraction, exactly
#print axioms frozenContraction_relocate
#print axioms frozenContraction_relocate_of_fixed
#print axioms frozenContraction_relocate_of_noSelectedRay
#print axioms frozenContraction_relocate_of_located
#print axioms frozenContraction_fullRelocate
#print axioms frozenContraction_relocate_full
-- the equivalence up to the sites of plain rays
#print axioms plainSiteEquivalent_iff
#print axioms PlainSiteEquivalent.disjointUnion
#print axioms PlainSiteEquivalent.relocate
#print axioms PlainSiteEquivalent.freeze
#print axioms PlainSiteEquivalent.contracted
#print axioms PlainSiteEquivalent.frozenContraction
#print axioms PlainSiteEquivalent.frozenCut
#print axioms PlainSiteEquivalent.wiredCut
#print axioms PlainSiteEquivalent.orthogonal_iff
#print axioms PlainSiteEquivalent.neg_iff
#print axioms PlainSiteEquivalent.placed_iff
#print axioms PlainSiteEquivalent.interp_iff
-- R0
#print axioms frozenContraction_relocate_sites
#print axioms frozenCut_relocate_sites
#print axioms frozenExecution_relocate_sites
#print axioms forget_frozenContraction_relocate
-- members
#print axioms Moves.image_placed
#print axioms Moves.placed_iff
#print axioms cut_relocate
#print axioms cut_relocate_sites
#print axioms wiredCut_relocate
#print axioms wiredCut_relocate_members
-- the choice of the addresses
#print axioms exists_reloc_moving
#print axioms exists_moves_head
#print axioms cut_independent
#print axioms wiredCut_independent
#print axioms wiredCut_independent_of_noSelectedRay
#print axioms wiredCut_mem_independent
#print axioms comp_independent
-- the counterexamples
#print axioms not_frozenContraction_relocate
#print axioms cut_address_dependent
#print axioms not_cut_relocate
#print axioms wiredCut_address_dependent
