import Probe.CutWiringMembership

/-!
# Probe (W0, #58 C3): checks and the axiom audit of the cut wiring's membership

`placed_oneCutWiring` is the membership of the polarised cut wiring in the interpretation of the
sequent `⊢ A^⊥, A` placed with `A^⊥` at `(n, [])` and `A` at `(m, [])`. The checks below restate it at
two examples. Every main result of `Probe/CutWiringMembership.lean` depends only on `propext`,
`Classical.choice` and `Quot.sound`; `lake build Probe` prints the list for each.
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
