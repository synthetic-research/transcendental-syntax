import TranscendentalSyntax.CellNetPartitions
import TranscendentalSyntax.PartitionGluing
import TranscendentalSyntax.CellNetDesequentialisation
import TranscendentalSyntax.CellSequentialisation

/-!
# Theorem W: the cell partition of a derivation is orthogonal to the dual witnesses

**Theorem W** (`CellNets.cellsAt_orth`; `CellNets.witnessOrthogonal` proves the proposition
`CellNets.WitnessOrthogonal` of `CellNetPartitions`). Take a cell signature `S`, a derivation `d`
of `⊢ Γ` (`CDeriv S Γ`), an apart placement of `Γ` at the addresses `ws`, and `N` bounding the keys
of the placement's sites. Then the cell partition of `d`'s cells, `cellPart (d.cellsAt ws)`, is
orthogonal (`SitePartition.Tree N`) to every union of witness partitions of the duals of the
placement's formulas (`SitePartition.DualWitFamily`). Syntax and combinatorics only: no execution,
behaviour or basis.

**The induction on the derivation** (`cellsAt_orth`), at every apart placement:
- **ax** (`orth_single_cell`): the formulas are literals, so the family's blocks are single sites
  (`dualWitFamily_literals`), and the cell is one block holding every site. The graph is a star
  around that block, a forest by `forest_of_singletons`.
- **⅋** (`orth_cons_par`): the cells do not change. A member of the family of `A ⅋ B, Θ` is one of
  `A, B, Θ`, with `A` and `B` at the children of `A ⅋ B`'s address, since
  `(A ⅋ B)^⊥ = A^⊥ ⊗ B^⊥` (`dualWitFamily_cons_par`).
- **⊗** (`orth_cons_tensor`): the cells are those of the two premises, so the cell partition is the
  union of theirs (`cellPart_append`). A member of the family is a fusion `fuse U₁ U₂ a b` of
  members of the premises' families (`dualWitFamily_cons_tensor`, by `fuse_union_union`), and
  `PartitionGluing`'s `tree_fuse_union` glues the premises' two trees at the fused block.
- **exchange** (`orth_perm`): the placement is permuted, and its family does not change
  (`dualWitFamily_perm`).

The cell partition is a partition (`isPart_cellPart`) whose domain is the placement's sites
(`cellPart_dom`), from the covering that desequentialisation gives (`cellsAt_covers_isTree`). The
same `N` serves every premise, whose sites are among the conclusion's.

**Nets** (`CNet.cellPart_orth`). Every correct, connected cell net on a non-empty apart placement
has its cell partition in the same orthogonal. Sequentialisation (`sequentialisation`) makes its
cells a derivation's, up to order, and the cell partition does not see the order (`cellPart_perm`).

**Bookkeeping.** Lemmas relate the addresses and placements of cell nets to the library's
(`Addr.toVertex_child`, `formulaSites_toVertex`, `placedSites_toPlacement`,
`placedApart_toPlacement`, and `toPlacement_rootAddrs` at the roots), and give the dual witness
family's basic facts (`exists_dualWitFamily`, `dualWitFamily_basic`, `dualWitFamily_append`).

**Its place.** Public theory (role P) in the main library, for its own mathematical content: the
partition form of the soundness of cell nets, for cells of any arity, and with sequentialisation
for every correct, connected cell net. It is the counterpart of `DerivationPartitions`'
`links_tree`, which is for the axiom links of MLL derivations and against the test partitions;
here the cells are of any signature and the family is the unions of witness partitions of the
duals. It arose in #58's C3 as condition (e) of the static correctness of the localised stellar
model's G-nets, and it uses nothing about G.

**The degenerate cases.**
- **Cells of arity 1**, and the axiom case in general: the star graph has one edge per site of the
  cell, so at least one (`CellSig.concl_ne`).
- **The empty sequent.** No derivation concludes it, so `cellsAt_orth` never meets it. The
  corollary for nets asks for `Γ ≠ []`: on the empty placement the net with no cell is correct and
  connected vacuously, yet its cell partition, empty, is not orthogonal to the family's one member,
  the empty partition, for want of a vertex.
- **The key bound.** `N` bounds the keys of the placement's sites, as everywhere in
  `PartitionOrthogonality`: below the keys a ray has no position and its link is lost
  (`PartitionOrthogonalityExamples.double_tree_below_keys`), so `Tree N` has its intended meaning
  for a bounding `N` only. `placed_keys_bounded` gives one for every placement. The proof uses the
  bound through lemma 3.

**Scope.** The partitions are `PartitionOrthogonality`'s partial partitions of stable sites. Here
both partitions have as domain exactly the leaf sites of the placement (`cellPart_dom`,
`dualWitFamily_basic`), so they are total on those sites. The placements are at apart addresses
(`Plc.Apart`), and the derivations are `CellNets`' cut-free derivations without MIX, for any cell
signature. Partitions are relations, and membership of the family is an equality of relations, by
`funext` and `propext`, as in `DerivationPartitions`. Not here: MIX, cut, and any converse.

**Sources, and what is new.** Orthogonality of partitions is Danos and Regnier's (*The structure
of multiplicatives*, Arch. Math. Logic 28, 1989), as presented by Acclavio and Maieli
(*Generalized connectives for multiplicative linear logic*, CSL 2020). On total partitions of the
leaves, Theorem W is classical content. Read the sequent as the ⅋ `F` of its formulas: up to the
names of the sites, the family's members are the witness partitions of `F^⊥`, and the cell
partitions of the derivations are Acclavio–Maieli's organisations of `F`, the partitions given by
its derivations from premise sequents (Def 37), here the cells. Theorem W is then the inclusion of
the organisations of `F` in `W(F^⊥)^⊥`. That inclusion follows from two facts: `O_F = O_{F^⊥}^⊥`,
which Acclavio–Maieli cite from Maieli (APAL 2019), and every witness partition being an
organisation (by hand; see `PartitionOrthogonality`'s header). Neither Maieli's paper nor Danos
and Regnier's has been read for this module. New here: the derivation-indexed form, for cells of
any arity at every apart placement, its direct proof by induction on the derivation, and the Lean
proof.

**Imports.** `CellNetPartitions`, for the statement, `PartitionGluing`, for the gluing, and
`CellNetDesequentialisation`, for the covering. `CellSequentialisation` is imported for the
corollary for nets only.

**Copies.** Three lemmas are proved again, for the main library's copy of the family, from the
`Experiments` versions: `exists_dualWitFamily` and `dualWitFamily_basic` from
`LocalisedStellar.exists_dualWitFamily` and `LocalisedStellar.dualWitFamily_basic`
(`SequentStarPartitions`), and `dualWitFamily_literals` from
`LocalisedStellar.dualWitFamily_singletons` (`VariableMembers`). The axiom case follows
`LocalisedStellar.orth_of_literals` there. This is a known duplication, for a later consolidation.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## A. Addresses and placements -/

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

/-- A prefix of paths read as branches is a prefix of the paths. -/
theorem prefix_of_map_toBranch {l₁ l₂ : List Side}
    (h : l₁.map Side.toBranch <+: l₂.map Side.toBranch) : l₁ <+: l₂ := by
  have back : ∀ l : List Side,
      (l.map Side.toBranch).map (fun b : Branch => match b with | .left => Side.l | .right => .r) =
        l := fun l => by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun s _ => by cases s <;> rfl
  have := h.map (fun b : Branch => match b with | .left => Side.l | .right => .r)
  rwa [back, back] at this

/-- **The leaf sites of a formula at an address** are the address sites of its literal
occurrences. -/
theorem formulaSites_toVertex : ∀ (C : Formula) (a : Addr) (ℓ : StableSite),
    formulaSites C a.toVertex ℓ ↔ ∃ x ∈ litLeaves C a, ℓ = .address x.2.toVertex
  | .atom _, a, ℓ | .negAtom _, a, ℓ => by
      simp [formulaSites, addressSite, litLeaves]
  | .tensor A B, a, ℓ | .par A B, a, ℓ => by
      have hl := formulaSites_toVertex A (a.child .l) ℓ
      have hr := formulaSites_toVertex B (a.child .r) ℓ
      simp only [Addr.toVertex_child, Side.toBranch] at hl hr
      show formulaSites A (child a.toVertex .left) ℓ ∨ formulaSites B (child a.toVertex .right) ℓ ↔
        ∃ x ∈ litLeaves A (a.child .l) ++ litLeaves B (a.child .r), ℓ = .address x.2.toVertex
      rw [hl, hr]
      constructor
      · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
        · exact ⟨x, List.mem_append_left _ hx, e⟩
        · exact ⟨x, List.mem_append_right _ hx, e⟩
      · rintro ⟨x, hx, e⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl ⟨x, hx, e⟩
        · exact .inr ⟨x, hx, e⟩

/-- **The sites of a placement** are the address sites of its leaves. -/
theorem placedSites_toPlacement (Θ : Plc) (ℓ : StableSite) :
    placedSites Θ.toPlacement ℓ ↔ ℓ ∈ Θ.leaves.map fun x => StableSite.address x.2.toVertex := by
  constructor
  · rintro ⟨c', hc', h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨x, hx, rfl⟩ := (formulaSites_toVertex c.1 c.2 ℓ).mp h
    exact List.mem_map.mpr ⟨x, Plc.mem_leaves.mpr ⟨c, hc, hx⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨c, hc, hx⟩ := Plc.mem_leaves.mp hx
    exact ⟨(c.1, c.2.toVertex), List.mem_map.mpr ⟨c, hc, rfl⟩,
      (formulaSites_toVertex c.1 c.2 _).mpr ⟨x, hx, rfl⟩⟩

/-- **An apart placement is apart as a library placement.** -/
theorem placedApart_toPlacement {Θ : Plc} (h : Θ.Apart) : PlacedApart Θ.toPlacement := by
  unfold PlacedApart Plc.toPlacement
  rw [List.pairwise_map]
  refine h.imp fun {c d} hcd ℓ hc hd => ?_
  obtain ⟨ρ, rfl⟩ := hc
  obtain ⟨ρ', e⟩ := hd
  simp only [StableSite.address.injEq, Prod.mk.injEq, Addr.toVertex] at e
  obtain ⟨e₁, e₂⟩ := e
  rcases List.prefix_or_prefix_of_prefix ⟨ρ, rfl⟩ ⟨ρ', e₂.symm⟩ with h' | h'
  · exact hcd.1 ⟨e₁, prefix_of_map_toBranch h'⟩
  · exact hcd.2 ⟨e₁.symm, prefix_of_map_toBranch h'⟩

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

/-! ## B. The cell partition -/

variable {S : CellSig}

theorem PCell.mem_sites {c : PCell S} {ℓ : StableSite} :
    ℓ ∈ c.sites ↔ ∃ a ∈ c.addrs, ℓ = .address a.toVertex := by
  unfold PCell.sites
  rw [List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩

/-- **Two cells sharing an address are one**, when the cells' addresses are pairwise distinct. -/
theorem eq_of_mem_addrs {cells : List (PCell S)} (hnd : (cells.flatMap PCell.addrs).Nodup)
    {c c' : PCell S} (hc : c ∈ cells) (hc' : c' ∈ cells) {a : Addr} (ha : a ∈ c.addrs)
    (ha' : a ∈ c'.addrs) : c = c' := by
  induction cells with
  | nil => simp at hc
  | cons d cells ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases List.mem_cons.1 hc with rfl | hc₁ <;> rcases List.mem_cons.1 hc' with rfl | hc₂
      · rfl
      · exact absurd rfl (hnd.2.2 a ha a (List.mem_flatMap.2 ⟨c', hc₂, ha'⟩))
      · exact absurd rfl (hnd.2.2 a ha' a (List.mem_flatMap.2 ⟨c, hc₁, ha⟩))
      · exact ih hnd.2.1 hc₁ hc₂

/-- **The cell partition is a partition** when the cells' addresses are pairwise distinct. -/
theorem isPart_cellPart {cells : List (PCell S)} (h : (cells.flatMap PCell.addrs).Nodup) :
    SitePartition.IsPart (cellPart cells) := by
  refine ⟨fun ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩, ?_⟩
  rintro x y z ⟨c, hc, hx, hy⟩ ⟨c', hc', hy', hz⟩
  obtain ⟨a, ha, rfl⟩ := PCell.mem_sites.mp hy
  obtain ⟨a', ha', e⟩ := PCell.mem_sites.mp hy'
  obtain rfl := Addr.toVertex_injective (StableSite.address.inj e)
  obtain rfl := eq_of_mem_addrs h hc hc' ha ha'
  exact ⟨c, hc, hx, hz⟩

/-- The domain of the cell partition: the address sites of the cells' addresses. -/
theorem cellPart_self {cells : List (PCell S)} {ℓ : StableSite} :
    cellPart cells ℓ ℓ ↔ ∃ a ∈ cells.flatMap PCell.addrs, ℓ = .address a.toVertex := by
  constructor
  · rintro ⟨c, hc, h, -⟩
    obtain ⟨a, ha, e⟩ := PCell.mem_sites.mp h
    exact ⟨a, List.mem_flatMap.2 ⟨c, hc, ha⟩, e⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 ha
    have h : ℓ ∈ c.sites := PCell.mem_sites.mpr ⟨a, ha, e⟩
    exact ⟨c, hc, h, h⟩

/-- **The domain of the cell partition is the placement's sites**, when the cells cover the
placement. -/
theorem cellPart_dom {Θ : Plc} {cells : List (PCell S)} (h : Covers Θ cells) (ℓ : StableSite) :
    cellPart cells ℓ ℓ ↔ placedSites Θ.toPlacement ℓ := by
  rw [cellPart_self, placedSites_toPlacement]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.addrs_perm.subset ha)
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  · intro hℓ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hℓ
    exact ⟨x.2, h.addrs_perm.symm.subset (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩

theorem cellPart_append (cells₁ cells₂ : List (PCell S)) :
    cellPart (cells₁ ++ cells₂) = SitePartition.union (cellPart cells₁) (cellPart cells₂) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨c, hc, h⟩ => (List.mem_append.mp hc).elim (fun hc => .inl ⟨c, hc, h⟩)
        (fun hc => .inr ⟨c, hc, h⟩),
      fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩)
        (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩)⟩

/-- **The cell partition does not see the order of the cells.** -/
theorem cellPart_perm {cells cells' : List (PCell S)} (h : cells.Perm cells') :
    cellPart cells = cellPart cells' :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨c, hc, hxy⟩ => ⟨c, h.subset hc, hxy⟩, fun ⟨c, hc, hxy⟩ => ⟨c, h.symm.subset hc, hxy⟩⟩

end CellNets

/-! ## C. The dual witness family -/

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

/-- **A member of the family of `Θ₁ ++ Θ₂` is a union of members of the families of `Θ₁` and
`Θ₂`.** -/
theorem dualWitFamily_append : ∀ (Θ₁ Θ₂ : Placement) {W : Part}, DualWitFamily (Θ₁ ++ Θ₂) W →
    ∃ W₁ W₂, DualWitFamily Θ₁ W₁ ∧ DualWitFamily Θ₂ W₂ ∧ W = union W₁ W₂
  | [], _, W, h => ⟨empty, W, rfl, h, (empty_union W).symm⟩
  | (C, w) :: Θ₁, Θ₂, _, ⟨V, R, hV, hR, e⟩ => by
      subst e
      obtain ⟨R₁, R₂, h₁, h₂, rfl⟩ := dualWitFamily_append Θ₁ Θ₂ hR
      exact ⟨union V R₁, R₂, ⟨V, R₁, hV, h₁, rfl⟩, h₂, (union_assoc V R₁ R₂).symm⟩

/-- **The family does not change when the placement is permuted.** -/
theorem dualWitFamily_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') :
    ∀ {W : Part}, DualWitFamily Θ W → DualWitFamily Θ' W := by
  induction p with
  | nil => exact id
  | cons c _ ih =>
      obtain ⟨C, w⟩ := c
      rintro _ ⟨W₁, W₂, h₁, h₂, rfl⟩
      exact ⟨W₁, W₂, h₁, ih h₂, rfl⟩
  | swap c d l =>
      obtain ⟨C, w⟩ := c
      obtain ⟨D, v⟩ := d
      rintro _ ⟨W₁, _, h₁, ⟨W₂, R, h₂, hR, rfl⟩, rfl⟩
      exact ⟨W₂, union W₁ R, h₂, ⟨W₁, R, h₁, hR, rfl⟩, union_left_comm W₁ W₂ R⟩
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-- **A member of the family of `(A ⅋ B, w), Θ` is one of `(A, w·l), (B, w·r), Θ`**: the dual of a
`⅋` is the `⊗` of the duals, whose witness partitions are unions. -/
theorem dualWitFamily_cons_par {A B : Formula} {w : SequentVertex} {Θ : Placement} {W : Part}
    (h : DualWitFamily ((.par A B, w) :: Θ) W) :
    DualWitFamily ((A, child w .left) :: (B, child w .right) :: Θ) W := by
  obtain ⟨_, R, ⟨WA, WB, hA, hB, rfl⟩, hR, rfl⟩ := h
  exact ⟨WA, union WB R, hA, ⟨WB, R, hB, hR, rfl⟩, union_assoc WA WB R⟩

/-- **A member of the family of `(A ⊗ B, w), Θ₁, Θ₂` is a fusion `fuse U₁ U₂ a b` of members of
the families of `(A, w·l), Θ₁` and `(B, w·r), Θ₂`**, with `a` in `U₁`'s domain and `b` in `U₂`'s:
the dual of a `⊗` is the `⅋` of the duals, whose witness partitions fuse a block of each side, and
the rest of the placement splits between the premises (`dualWitFamily_append`,
`fuse_union_union`). -/
theorem dualWitFamily_cons_tensor {A B : Formula} {w : SequentVertex} {Θ₁ Θ₂ : Placement}
    (hΘ : PlacedApart ((.tensor A B, w) :: (Θ₁ ++ Θ₂))) {W : Part}
    (h : DualWitFamily ((.tensor A B, w) :: (Θ₁ ++ Θ₂)) W) :
    ∃ U₁ U₂ a b, DualWitFamily ((A, child w .left) :: Θ₁) U₁ ∧
      DualWitFamily ((B, child w .right) :: Θ₂) U₂ ∧ U₁ a a ∧ U₂ b b ∧ W = fuse U₁ U₂ a b := by
  obtain ⟨_, R, ⟨WA, WB, a, b, hA, hB, ha, hb, rfl⟩, hR, rfl⟩ := h
  obtain ⟨R₁, R₂, hR₁, hR₂, rfl⟩ := dualWitFamily_append Θ₁ Θ₂ hR
  have hT : PlacedApart (Θ₁ ++ Θ₂) := hΘ.tail
  obtain ⟨pR₁, dR₁, -⟩ := dualWitFamily_basic (hT.sublist (List.sublist_append_left _ _)) hR₁
  obtain ⟨pR₂, dR₂, -⟩ := dualWitFamily_basic (hT.sublist (List.sublist_append_right _ _)) hR₂
  have na : ¬ R₁ a a := fun h' => formulaSites_apart_placed (fun d hd ℓ h₁ h₂ =>
      hΘ.head d (List.mem_append_left _ hd) ℓ (below_of_child h₁) h₂) a
    ((wit_dual_basic hA).2 a ha) (dR₁ a h')
  have nb : ¬ R₂ b b := fun h' => formulaSites_apart_placed (fun d hd ℓ h₁ h₂ =>
      hΘ.head d (List.mem_append_right _ hd) ℓ (below_of_child h₁) h₂) b
    ((wit_dual_basic hB).2 b hb) (dR₂ b h')
  exact ⟨union WA R₁, union WB R₂, a, b, ⟨WA, R₁, hA, hR₁, rfl⟩, ⟨WB, R₂, hB, hR₂, rfl⟩,
    .inl ha, .inl hb, fuse_union_union pR₁ pR₂ na nb⟩

/-- **On a placement of literals the family's blocks are single sites.** -/
theorem dualWitFamily_literals : ∀ {Θ : Placement}, (∀ c ∈ Θ, CellNets.IsLit c.1) →
    ∀ {W : Part}, DualWitFamily Θ W → ∀ x y, W x y → x = y
  | [], _, _, h, _, _, hxy => by
      change _ = empty at h
      subst h
      exact hxy.elim
  | (C, w) :: Θ, hl, _, ⟨W₁, W₂, h₁, h₂, e⟩, x, y, hxy => by
      subst e
      rcases hxy with h | h
      · have hC := hl _ List.mem_cons_self
        cases C with
        | atom _ =>
            change W₁ = single (.address w) at h₁
            subst h₁
            exact h.1.trans h.2.symm
        | negAtom _ =>
            change W₁ = single (.address w) at h₁
            subst h₁
            exact h.1.trans h.2.symm
        | tensor _ _ => exact False.elim hC
        | par _ _ => exact False.elim hC
      · exact dualWitFamily_literals (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h₂ x y h

/-! ## D. The steps, on partitions -/

/-- **The sites of the two premises of a `⊗` are apart**, for a placement at apart addresses. -/
theorem placedSites_tensor_apart {A B C : Formula} {v : SequentVertex} {Θ₁ Θ₂ : Placement}
    (h : PlacedApart ((C, v) :: (Θ₁ ++ Θ₂))) :
    Apart (placedSites ((A, child v .left) :: Θ₁)) (placedSites ((B, child v .right) :: Θ₂)) := by
  have := tensor_sites_apart (A := A) (B := B) h Θ₁.length
  rwa [List.take_left' rfl, List.drop_left' rfl] at this

/-- **The sites of the two premises of a `⊗` are the conclusion's.** -/
theorem placedSites_tensor_premises {A B : Formula} {v : SequentVertex} {Θ₁ Θ₂ : Placement}
    (ℓ : StableSite) :
    placedSites ((A, child v .left) :: Θ₁) ℓ ∨ placedSites ((B, child v .right) :: Θ₂) ℓ ↔
      placedSites ((.tensor A B, v) :: (Θ₁ ++ Θ₂)) ℓ := by
  rw [placedSites_cons, placedSites_cons, placedSites_cons, placedSites_append]
  show (_ ∨ _) ∨ (_ ∨ _) ↔ (_ ∨ _) ∨ (_ ∨ _)
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

/-- **The `⅋` step**: a partition orthogonal to the family of `(A, v·l), (B, v·r), Θ` is orthogonal
to the family of `(A ⅋ B, v), Θ`. -/
theorem orth_cons_par {N : Nat} {A B : Formula} {v : SequentVertex} {Θ : Placement} {Q : Part}
    (h : Orth N (DualWitFamily ((A, child v .left) :: (B, child v .right) :: Θ)) Q) :
    Orth N (DualWitFamily ((.par A B, v) :: Θ)) Q :=
  fun W hW => h W (dualWitFamily_cons_par hW)

/-- **The exchange step**: the orthogonal of the family does not change when the placement is
permuted. -/
theorem orth_perm {N : Nat} {Θ Θ' : Placement} (p : Θ.Perm Θ') {Q : Part}
    (h : Orth N (DualWitFamily Θ) Q) : Orth N (DualWitFamily Θ') Q :=
  fun W hW => h W (dualWitFamily_perm p.symm hW)

/-- **The `⊗` step**: if `Q₁`, on the sites of `(A, v·l), Θ₁`, is orthogonal to that placement's
family, and `Q₂`, on the sites of `(B, v·r), Θ₂`, to that one's, then `Q₁ ∪ Q₂` is orthogonal to
the family of `(A ⊗ B, v), Θ₁, Θ₂`. A member of that family is a fusion of members of the
premises' families (`dualWitFamily_cons_tensor`), and the two trees glue at the fused block
(`tree_fuse_union`). -/
theorem orth_cons_tensor {N : Nat} {A B : Formula} {v : SequentVertex} {Θ₁ Θ₂ : Placement}
    {Q₁ Q₂ : Part} (hΘ : PlacedApart ((.tensor A B, v) :: (Θ₁ ++ Θ₂)))
    (hN : ∀ ℓ, placedSites ((.tensor A B, v) :: (Θ₁ ++ Θ₂)) ℓ → ℓ.key < N)
    (pQ₁ : IsPart Q₁) (dQ₁ : ∀ ℓ, Q₁ ℓ ℓ → placedSites ((A, child v .left) :: Θ₁) ℓ)
    (pQ₂ : IsPart Q₂) (dQ₂ : ∀ ℓ, Q₂ ℓ ℓ → placedSites ((B, child v .right) :: Θ₂) ℓ)
    (o₁ : Orth N (DualWitFamily ((A, child v .left) :: Θ₁)) Q₁)
    (o₂ : Orth N (DualWitFamily ((B, child v .right) :: Θ₂)) Q₂) :
    Orth N (DualWitFamily ((.tensor A B, v) :: (Θ₁ ++ Θ₂))) (union Q₁ Q₂) := by
  intro W hW
  obtain ⟨U₁, U₂, a, b, hU₁, hU₂, ha, hb, rfl⟩ := dualWitFamily_cons_tensor hΘ hW
  have hT : PlacedApart (Θ₁ ++ Θ₂) := hΘ.tail
  have h₁ : PlacedApart ((A, child v .left) :: Θ₁) :=
    hΘ.child .left A (fun _ => List.mem_append_left _) (hT.sublist (List.sublist_append_left _ _))
  have h₂ : PlacedApart ((B, child v .right) :: Θ₂) :=
    hΘ.child .right B (fun _ => List.mem_append_right _)
      (hT.sublist (List.sublist_append_right _ _))
  obtain ⟨pU₁, dU₁, -⟩ := dualWitFamily_basic h₁ hU₁
  obtain ⟨pU₂, dU₂, -⟩ := dualWitFamily_basic h₂ hU₂
  have hap := placedSites_tensor_apart (A := A) (B := B) hΘ
  have hk : ∀ ℓ, placedSites ((A, child v .left) :: Θ₁) ℓ ∨
      placedSites ((B, child v .right) :: Θ₂) ℓ → ℓ.key < N :=
    fun ℓ h => hN ℓ ((placedSites_tensor_premises ℓ).mp h)
  refine tree_fuse_union (L₁ := placedSites ((A, child v .left) :: Θ₁)) pU₁ pU₂ pQ₁ pQ₂ dU₁
    (fun ℓ h h' => hap ℓ h' (dU₂ ℓ h)) dQ₁ (fun ℓ h h' => hap ℓ h' (dQ₂ ℓ h)) ha hb
    (fun ℓ h => ?_) (o₁ U₁ hU₁) (o₂ U₂ hU₂)
  rcases h with (h | h | ⟨h, -⟩ | ⟨h, -⟩) | h
  · exact hk ℓ (.inl (dU₁ ℓ h))
  · exact hk ℓ (.inr (dU₂ ℓ h))
  · exact hk ℓ (.inl (dU₁ ℓ (pU₁.left h)))
  · exact hk ℓ (.inr (dU₂ ℓ (pU₂.left h)))
  · exact hk ℓ (.inr (dQ₂ ℓ h))

end SitePartition

/-! ## E. Theorem W -/

namespace CellNets

variable {S : CellSig}

/-- **The axiom case**: one cell, on a placement of its literals, is orthogonal to every member of
the family. The family's blocks are single sites, and the cell is one block holding every site: a
star graph around that block. -/
theorem orth_single_cell (c : S.Cell) (ws : List Addr) (hl : ws.length = (S.concl c).length)
    (hA : Plc.Apart ((S.concl c).zip ws)) (N : Nat) :
    SitePartition.Orth N (SitePartition.DualWitFamily (Plc.toPlacement ((S.concl c).zip ws)))
      (cellPart [⟨c, ws⟩]) := by
  intro W hW
  have hlit : ∀ x ∈ (S.concl c).zip ws, IsLit x.1 := fun x hx =>
    S.concl_lit c x.1 (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1
  -- the placement's sites are the cell's
  have hsites : ∀ ℓ, placedSites (Plc.toPlacement ((S.concl c).zip ws)) ℓ →
      ℓ ∈ (⟨c, ws⟩ : PCell S).sites := by
    intro ℓ hℓ
    rw [placedSites_toPlacement, Plc.leaves_of_isLit hlit] at hℓ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hℓ
    exact PCell.mem_sites.2 ⟨x.2, (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).2, rfl⟩
  have hcell : ∀ ℓ, cellPart [⟨c, ws⟩] ℓ ℓ → ℓ ∈ (⟨c, ws⟩ : PCell S).sites := by
    rintro ℓ ⟨c', hc', h, -⟩
    rw [List.mem_singleton.mp hc'] at h
    exact h
  obtain ⟨-, dW, -⟩ := SitePartition.dualWitFamily_basic (placedApart_toPlacement hA) hW
  have hsing := SitePartition.dualWitFamily_literals (fun c' hc' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    exact hlit x hx) hW
  have hdom : ∀ x, SitePartition.Dom W (cellPart [⟨c, ws⟩]) x →
      x ∈ (⟨c, ws⟩ : PCell S).sites := fun x hx =>
    hx.elim (fun h => hsites x (dW x h)) (hcell x)
  have hne : ws ≠ [] := fun e => by
    rw [e] at hl
    exact S.concl_ne c (List.eq_nil_of_length_eq_zero hl.symm)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ws hne
  have hs : StableSite.address a.toVertex ∈ (⟨c, ws⟩ : PCell S).sites :=
    PCell.mem_sites.2 ⟨a, ha, rfl⟩
  exact ⟨SitePartition.forest_symm (SitePartition.forest_of_singletons hsing),
    fun x y hx hy => .right ⟨_, List.mem_singleton_self _, hdom x hx, hdom y hy⟩,
    ⟨_, .inr ⟨_, List.mem_singleton_self _, hs, hs⟩⟩⟩

/-- **Theorem W.** For a derivation `d` of `⊢ Γ`, placed at apart addresses `ws`, and `N` bounding
the keys of the placement's sites, the cell partition of `d`'s cells is orthogonal to every union
of witness partitions of the duals of the placement's formulas. By induction on the derivation. -/
theorem cellsAt_orth {Γ : List Formula} (d : CDeriv S Γ) (ws : List Addr)
    (hl : ws.length = Γ.length) (hA : Plc.Apart (Γ.zip ws))
    {N : Nat} (hN : ∀ ℓ, placedSites (Plc.toPlacement (Γ.zip ws)) ℓ → ℓ.key < N) :
    SitePartition.Orth N (SitePartition.DualWitFamily (Plc.toPlacement (Γ.zip ws)))
      (cellPart (d.cellsAt ws)) := by
  induction d generalizing ws with
  | ax c => exact orth_single_cell c ws hl hA N
  | @par A B Γ d ih =>
      cases ws with
      | nil => simp at hl
      | cons w ws =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have hA' : Plc.Apart ((A :: B :: Γ).zip (w.child .l :: w.child .r :: ws)) :=
            (show Plc.Apart ((Formula.par A B, w) :: Γ.zip ws) from hA).children
          have e : Plc.toPlacement ((A :: B :: Γ).zip (w.child .l :: w.child .r :: ws)) =
              (A, child w.toVertex .left) :: (B, child w.toVertex .right) ::
                Plc.toPlacement (Γ.zip ws) := by
            simp only [List.zip_cons_cons, Plc.toPlacement, List.map_cons, Addr.toVertex_child]
            rfl
          have ih' := ih (w.child .l :: w.child .r :: ws) (by simp [hl]) hA' (fun ℓ hℓ => by
            rw [e] at hℓ
            exact hN ℓ ((SitePartition.placedSites_children A B _ _ _ (.inl rfl) ℓ).mp hℓ))
          rw [e] at ih'
          rw [CDeriv.cellsAt_par]
          exact SitePartition.orth_cons_par ih'
  | @tensor A B Γ₁ Γ₂ d₁ d₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp at hl
      | cons w ws =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_append] at hl
          have hz := zip_append_take_drop Γ₁ Γ₂ ws (by omega)
          have hA₀ : Plc.Apart ((Formula.tensor A B, w) ::
              (Γ₁.zip (ws.take Γ₁.length) ++ Γ₂.zip (ws.drop Γ₁.length))) := by
            rw [← hz]
            exact hA
          have hA₁ : Plc.Apart ((A :: Γ₁).zip (w.child .l :: ws.take Γ₁.length)) :=
            hA₀.child (List.sublist_append_left _ _) .l
          have hA₂ : Plc.Apart ((B :: Γ₂).zip (w.child .r :: ws.drop Γ₁.length)) :=
            hA₀.child (List.sublist_append_right _ _) .r
          have hl₁ : (w.child .l :: ws.take Γ₁.length).length = (A :: Γ₁).length := by
            simp only [List.length_cons, List.length_take]
            omega
          have hl₂ : (w.child .r :: ws.drop Γ₁.length).length = (B :: Γ₂).length := by
            simp only [List.length_cons, List.length_drop]
            omega
          have eΘ : Plc.toPlacement ((Formula.tensor A B :: (Γ₁ ++ Γ₂)).zip (w :: ws)) =
              (Formula.tensor A B, w.toVertex) :: (Plc.toPlacement (Γ₁.zip (ws.take Γ₁.length)) ++
                Plc.toPlacement (Γ₂.zip (ws.drop Γ₁.length))) := by
            rw [List.zip_cons_cons, hz]
            simp only [Plc.toPlacement, List.map_cons, List.map_append]
          have e₁ : Plc.toPlacement ((A :: Γ₁).zip (w.child .l :: ws.take Γ₁.length)) =
              (A, child w.toVertex .left) :: Plc.toPlacement (Γ₁.zip (ws.take Γ₁.length)) := by
            simp only [List.zip_cons_cons, Plc.toPlacement, List.map_cons, Addr.toVertex_child]
            rfl
          have e₂ : Plc.toPlacement ((B :: Γ₂).zip (w.child .r :: ws.drop Γ₁.length)) =
              (B, child w.toVertex .right) :: Plc.toPlacement (Γ₂.zip (ws.drop Γ₁.length)) := by
            simp only [List.zip_cons_cons, Plc.toPlacement, List.map_cons, Addr.toVertex_child]
            rfl
          have cov₁ := (cellsAt_covers_isTree d₁ _ hl₁ hA₁).1
          have cov₂ := (cellsAt_covers_isTree d₂ _ hl₂ hA₂).1
          have hΘ := placedApart_toPlacement hA
          rw [eΘ] at hΘ hN
          have k₁ : ∀ ℓ, placedSites (Plc.toPlacement ((A :: Γ₁).zip
              (w.child .l :: ws.take Γ₁.length))) ℓ → ℓ.key < N := fun ℓ h => by
            rw [e₁] at h
            exact hN ℓ ((SitePartition.placedSites_tensor_premises ℓ).mp (.inl h))
          have k₂ : ∀ ℓ, placedSites (Plc.toPlacement ((B :: Γ₂).zip
              (w.child .r :: ws.drop Γ₁.length))) ℓ → ℓ.key < N := fun ℓ h => by
            rw [e₂] at h
            exact hN ℓ ((SitePartition.placedSites_tensor_premises ℓ).mp (.inr h))
          have o₁ := ih₁ _ hl₁ hA₁ k₁
          have o₂ := ih₂ _ hl₂ hA₂ k₂
          rw [e₁] at o₁
          rw [e₂] at o₂
          rw [eΘ, CDeriv.cellsAt_tensor, cellPart_append]
          refine SitePartition.orth_cons_tensor hΘ hN (isPart_cellPart (cov₁.addrs_nodup hA₁))
            (fun ℓ h => ?_) (isPart_cellPart (cov₂.addrs_nodup hA₂)) (fun ℓ h => ?_) o₁ o₂
          · rw [← e₁]
            exact (cellPart_dom cov₁ ℓ).mp h
          · rw [← e₂]
            exact (cellPart_dom cov₂ ℓ).mp h
  | @exch Γ₀ A B Δ d ih =>
      have hl' : (swapAt Γ₀.length ws).length = (Γ₀ ++ A :: B :: Δ).length := by
        rw [length_swapAt, hl]
        simp
      have hz : (Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws) =
          swapAt Γ₀.length ((Γ₀ ++ B :: A :: Δ).zip ws) := by
        rw [← swapAt_append Γ₀ B A Δ, zip_swapAt _ _ _ hl.symm]
      have hp : ((Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws)).Perm
          ((Γ₀ ++ B :: A :: Δ).zip ws) :=
        hz ▸ swapAt_perm _ _
      have hp' : (Plc.toPlacement ((Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws))).Perm
          (Plc.toPlacement ((Γ₀ ++ B :: A :: Δ).zip ws)) :=
        hp.map _
      rw [CDeriv.cellsAt_exch]
      exact SitePartition.orth_perm hp' (ih (swapAt Γ₀.length ws) hl' (hA.perm hp.symm)
        (fun ℓ h => hN ℓ ((SitePartition.placedSites_perm hp' ℓ).mp h)))

/-- **Theorem W, as the proposition of `CellNetPartitions`.** -/
theorem witnessOrthogonal : WitnessOrthogonal :=
  fun _ _ d ws hl hA _ hN => cellsAt_orth d ws hl hA hN

/-- **The cell partition of a correct, connected net** on a non-empty apart placement is orthogonal
to every member of the family. Sequentialisation makes the net's cells a derivation's, up to
order (`sequentialisation`), and the cell partition does not see the order (`cellPart_perm`). -/
theorem CNet.cellPart_orth {Γ : List Formula} {ws : List Addr} (N : CNet S (Γ.zip ws))
    (hl : ws.length = Γ.length) (hA : Plc.Apart (Γ.zip ws)) (hΓ : Γ ≠ []) (hC : N.Correct)
    (hK : N.Connected) {K : Nat}
    (hK' : ∀ ℓ, placedSites (Plc.toPlacement (Γ.zip ws)) ℓ → ℓ.key < K) :
    SitePartition.Orth K (SitePartition.DualWitFamily (Plc.toPlacement (Γ.zip ws)))
      (cellPart N.cells) := by
  obtain ⟨d, hd⟩ := sequentialisation S Γ ws hl hA hΓ N hC hK
  rw [← cellPart_perm hd]
  exact cellsAt_orth d ws hl hA hK'

end CellNets

end TranscendentalSyntax.MLL
