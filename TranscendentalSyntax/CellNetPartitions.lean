import TranscendentalSyntax.CellNets
import TranscendentalSyntax.DerivationPartitions

/-!
# Cell nets and partitions of sites: the statement of Theorem W

The definitions that relate cell nets (`CellNets`) to the orthogonality of partitions of sites
(`PartitionOrthogonality`, `DerivationPartitions`), Theorem W as a proposition
(`CellNets.WitnessOrthogonal`), and the basic facts of the definitions. `CellNetWitnesses` proves
the theorem (`CellNets.witnessOrthogonal`).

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
- **Basic facts.** `Side.toBranch` and `Addr.toVertex` are injective
  (`CellNets.Side.toBranch_injective`, `CellNets.Addr.toVertex_injective`), and `toVertex` commutes
  with `child` (`CellNets.Addr.toVertex_child`). A sequent placed at the roots `k`, … reads as the
  library's root placement (`CellNets.rootAddrs_succ`, `CellNets.toPlacement_rootAddrs`). The dual
  witness family is inhabited for every placement (`SitePartition.exists_dualWitFamily`), and at an
  apart placement its members are partitions of exactly the placement's sites
  (`SitePartition.dualWitFamily_basic`).

**Its place.** Public theory (role P) in the main library, for its own significance. These are
the definitions in which the partition form of the soundness of cell nets is stated: they read a
net's cells as a partition of its leaf sites, and a placement as a family of partitions of the
same sites, the unions of witness partitions of the duals. `WitnessOrthogonal` is the statement of
Theorem W. It is kept apart from its proof so that work which depends on the theorem can take it
as a hypothesis (#58, C3). The basic facts are here, not with the proof in `CellNetWitnesses`,
because the localised stellar model (`Experiments`) uses them with the family: so the model does
not import Theorem W's proof, nor, through its corollary for nets, the sequentialisation of cell
nets.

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

**Provenance.**
- The localised stellar model (`Experiments`, role X) first defined the dual witness family, in
  `SequentStarPartitions`. It now uses `SitePartition.DualWitFamily` and the basic facts here, and
  has no copy of them.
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
localised stellar model (`Experiments`) uses it too. -/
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

/-! ## Basic facts -/

namespace CellNets

theorem Side.toBranch_injective : Function.Injective Side.toBranch := by
  intro s s' h
  cases s <;> cases s' <;> first | rfl | cases h

theorem Addr.toVertex_injective : Function.Injective Addr.toVertex := by
  intro a a' h
  obtain ⟨k, p⟩ := a
  obtain ⟨k', p'⟩ := a'
  simp only [Addr.toVertex, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [(List.map_inj_right fun _ _ e => Side.toBranch_injective e).mp h]

/-- **`toVertex` commutes with `child`.** -/
theorem Addr.toVertex_child (a : Addr) (s : Side) :
    (a.child s).toVertex = MLL.child a.toVertex s.toBranch := by
  simp [Addr.child, Addr.toVertex, MLL.child]

theorem rootAddrs_succ (k n : Nat) : rootAddrs k (n + 1) = (k, []) :: rootAddrs (k + 1) n := by
  unfold rootAddrs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by
    show ((k + (j + 1), []) : Addr) = (k + 1 + j, [])
    rw [Nat.add_comm j 1, Nat.add_assoc]

/-- **At the roots `k`, …, the placement is the library's root placement.** -/
theorem toPlacement_rootAddrs : ∀ (Γ : List Formula) (k : Nat),
    Plc.toPlacement (Γ.zip (rootAddrs k Γ.length)) = rootPlacement Γ k
  | [], _ => rfl
  | A :: Γ, k => by
      rw [List.length_cons, rootAddrs_succ, List.zip_cons_cons]
      show (A, Addr.toVertex (k, [])) :: Plc.toPlacement (Γ.zip (rootAddrs (k + 1) Γ.length)) =
        (A, (k, [])) :: rootPlacement Γ (k + 1)
      rw [toPlacement_rootAddrs Γ (k + 1)]
      rfl

end CellNets

namespace SitePartition

/-- **The family is inhabited**, for every placement: every formula has a witness partition
(`wit_nonempty`). So orthogonality to the family is not vacuous. -/
theorem exists_dualWitFamily : ∀ Θ : Placement, ∃ W, DualWitFamily Θ W
  | [] => ⟨empty, rfl⟩
  | (C, w) :: Θ => by
      obtain ⟨W₁, h₁⟩ := wit_nonempty C.dual w
      obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
      exact ⟨_, W₁, W₂, h₁, h₂, rfl⟩

/-- **A member of the family is a partition of exactly the placement's sites**, for a placement
at apart addresses. -/
theorem dualWitFamily_basic : ∀ {Θ : Placement}, PlacedApart Θ → ∀ {W : Part},
    DualWitFamily Θ W → IsPart W ∧ (∀ ℓ, W ℓ ℓ → placedSites Θ ℓ) ∧
      ∀ ℓ, placedSites Θ ℓ → W ℓ ℓ
  | [], _, _, h => by
      change _ = empty at h
      subst h
      exact ⟨isPart_empty, fun _ h => h.elim, fun _ ⟨_, hc, _⟩ => by cases hc⟩
  | (C, w) :: Θ, hΘ, _, ⟨W₁, W₂, h₁, h₂, e⟩ => by
      subst e
      obtain ⟨p₁, d₁, c₁⟩ := wit_basic h₁
      rw [sites_dual] at d₁ c₁
      obtain ⟨p₂, d₂, c₂⟩ := dualWitFamily_basic hΘ.tail h₂
      refine ⟨isPart_union p₁ p₂ fun ℓ h h' =>
          formulaSites_apart_placed hΘ.head ℓ (d₁ ℓ h) (d₂ ℓ h'), fun ℓ h => ?_, fun ℓ h => ?_⟩
      · rw [placedSites_cons]
        exact h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr (d₂ ℓ h))
      · rw [placedSites_cons] at h
        exact h.elim (fun h => .inl (c₁ ℓ h)) (fun h => .inr (c₂ ℓ h))

end SitePartition

end TranscendentalSyntax.MLL
