import TranscendentalSyntax.CellNetDesequentialisation

/-!
# The sequentialisation of cell nets

The two theorems of `CellNets`, for nets whose axioms are cells of any arity.

- **Desequentialisation** (`desequentialises`): the cells of a derivation, placed at an apart
  placement of its conclusion, cover the placement and form a correct, connected net. For every
  switching the incidence multigraph is a tree (`cellsAt_covers_isTree`), by induction on the
  derivation: an axiom gives a star, ⅋ renames the kept premise's component, ⊗ glues the two
  premises' trees at the merged component, and exchange permutes the placement.
-/

namespace TranscendentalSyntax.MLL.CellNets

/-- **Derivations give correct, connected nets** (desequentialisation). -/
theorem desequentialises : Desequentialises := desequentialises_cells

end TranscendentalSyntax.MLL.CellNets
