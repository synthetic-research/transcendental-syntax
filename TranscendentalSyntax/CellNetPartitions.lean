import TranscendentalSyntax.CellNets
import TranscendentalSyntax.DerivationPartitions

/-!
# Cell nets and partitions of sites: the statement of Theorem W

The definitions that relate cell nets (`CellNets`) to the orthogonality of partitions of sites
(`PartitionOrthogonality`, `DerivationPartitions`), and Theorem W as a proposition
(`CellNets.WitnessOrthogonal`). The module has definitions only; `CellNetWitnesses` proves the
theorem (`CellNets.witnessOrthogonal`).

- **Addresses and placements** (`CellNets.Side.toBranch`, `CellNets.Addr.toVertex`,
  `CellNets.Plc.toPlacement`). An address of cell nets is a sequent address of the library, with
  the same root index and the sides of its path read as branches. A placement is read formula by
  formula.
- **The cell partition** (`CellNets.PCell.sites`, `CellNets.cellPart`). The leaf sites of a placed
  cell are the address sites of its addresses. Two sites lie in one block when they are leaf sites
  of one cell.
- **The dual witness family** (`SitePartition.DualWitFamily`). For a placement, the unions
  `⋃ᵢ Wᵢ` of one witness partition `Wᵢ ∈ W(Cᵢ^⊥)` at `wᵢ` for each of its formulas `(Cᵢ, wᵢ)`,
  ending with the empty partition.
- **Theorem W** (`CellNets.WitnessOrthogonal`). Take any cell signature, any derivation, any apart
  placement of its conclusion, and any `N` bounding the keys of the placement's sites. Then the
  cell partition of the derivation's cells is orthogonal (`SitePartition.Tree N`) to every member
  of the placement's dual witness family.

**Its place.** Public theory (role P) in the main library, for its own significance. These are
the definitions in which the partition form of the soundness of cell nets is stated: they read a
net's cells as a partition of its leaf sites, and a placement as a family of partitions of the
same sites, the unions of witness partitions of the duals. `WitnessOrthogonal` is the statement of
Theorem W. It is kept apart from its proof so that work which depends on the theorem can take it
as a hypothesis (#58, C3).

**The degenerate cases.**
- On the empty placement the dual witness family is the empty partition alone, and the cell
  partition of no cell is empty too. Two empty partitions are not orthogonal, for want of a
  vertex: this is the net with no cell of `CellNets`' header. `WitnessOrthogonal` never meets it,
  since no derivation concludes the empty sequent.
- Cells of arity 1 are allowed. Such a cell is a block with one site.
- The definitions do not ask for apartness. The cell partition is a partition when the cells'
  addresses are pairwise distinct, as when the cells cover an apart placement
  (`CellNets.isPart_cellPart`), and a union of witness partitions is one when their domains are
  apart (`isPart_union`). So `WitnessOrthogonal` assumes `Plc.Apart`, as the theorems about cell
  nets do.

**Imports.** The module imports `CellNets` and `DerivationPartitions` only.

**Copies.**
- `SitePartition.DualWitFamily` has the definition of `LocalisedStellar.DualWitFamily`
  (`Experiments`, `SequentStarPartitions`), a family of the localised stellar model, role X. The
  main library cannot import `Experiments`, so the family is defined again here, in the namespace
  of the partitions. This is a known duplication, for a later consolidation.
- `CellNets.Side.toBranch` and `CellNets.Addr.toVertex` have the definitions of the research module
  `Probe/PolycategoryCells.lean` of branch `research/c3-v0-multiplicative` (a25d4e4).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-- **A side, as a branch.** -/
def CellNets.Side.toBranch : CellNets.Side → Branch
  | .l => .left
  | .r => .right

/-- **An address, as a sequent vertex**: the same root index, and the sides of the path as
branches. -/
def CellNets.Addr.toVertex (a : CellNets.Addr) : SequentVertex :=
  (a.1, a.2.map CellNets.Side.toBranch)

/-- **A placement, as a library placement**: each formula at its address read as a sequent
vertex. -/
def CellNets.Plc.toPlacement (Θ : CellNets.Plc) : Placement :=
  Θ.map fun c => (c.1, c.2.toVertex)

/-- **The leaf sites of a placed cell**: the address sites of its addresses, in order. -/
def CellNets.PCell.sites {S : CellNets.CellSig} (c : CellNets.PCell S) : List StableSite :=
  c.addrs.map fun a => .address a.toVertex

/-- **The cell partition**: two sites lie in one block when they are leaf sites of one cell. -/
def CellNets.cellPart {S : CellNets.CellSig} (cells : List (CellNets.PCell S)) :
    SitePartition.Part :=
  fun x y => ∃ c ∈ cells, x ∈ c.sites ∧ y ∈ c.sites

/-- **The unions of witness partitions of the duals of a placement's formulas**: one partition
`Wᵢ ∈ W(Cᵢ^⊥)` at `wᵢ` for each formula `(Cᵢ, wᵢ)`, ending with the empty partition. The
definition of `LocalisedStellar.DualWitFamily` (`Experiments`), for the main library. -/
def SitePartition.DualWitFamily : Placement → SitePartition.Part → Prop
  | [] => fun W => W = SitePartition.empty
  | (C, w) :: Θ => fun W =>
      ∃ W₁ W₂, SitePartition.Wit C.dual w W₁ ∧ DualWitFamily Θ W₂ ∧ W = SitePartition.union W₁ W₂

/-- **Theorem W, as a proposition.** For every cell signature `S`, derivation `d` of `⊢ Γ`, and
apart placement of `Γ` at `ws`, and for every `N` bounding the keys of the placement's sites, the
cell partition of `d`'s cells is orthogonal to every union of witness partitions of the duals of
the placement's formulas. `CellNetWitnesses` proves it (`CellNets.witnessOrthogonal`). -/
def CellNets.WitnessOrthogonal : Prop :=
  ∀ (S : CellNets.CellSig) (Γ : List Formula) (d : CellNets.CDeriv S Γ) (ws : List CellNets.Addr),
    ws.length = Γ.length → CellNets.Plc.Apart (Γ.zip ws) →
      ∀ N : Nat, (∀ ℓ, placedSites (CellNets.Plc.toPlacement (Γ.zip ws)) ℓ → ℓ.key < N) →
        SitePartition.Orth N (SitePartition.DualWitFamily (CellNets.Plc.toPlacement (Γ.zip ws)))
          (CellNets.cellPart (d.cellsAt ws))

end TranscendentalSyntax.MLL
