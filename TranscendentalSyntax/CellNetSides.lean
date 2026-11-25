import TranscendentalSyntax.CellNetSplitting
import TranscendentalSyntax.LocallyColouredGraphWalks

/-!
# Cell nets: the sides of a root ⊗, and the coloured graphs of premises

Graph lemmas for the commutation layer of the proof identity of cell derivations (Theorem K,
`CellDerivationCommutation`). They are stated with the vocabulary of the cell nets only: the
coloured graph `cgraph`, the vertices `vtx`, `ReachAvoid` and `SplitsAt`.

- **Sub-multigraphs** (`LocallyColouredGraph.splitsAt_of_sublist`,
  `LocallyColouredGraph.reachAvoid_of_sublist`). A sublist of edges matches its positions
  injectively (`exists_index_map_of_sublist`), so walks avoiding a vertex move up to the larger
  graph and splitting moves down to the smaller one, as `LocallyColouredGraphWalks` and
  `LocalYeoPrinciple` do for permutations.
- **The cells, seen through holders** (`cgraph_congr`, `cgraph_perm_cells`). The coloured graph
  sees the cells only through `holder`, at the leaves of the placement, and `holder` finds a
  leaf's cell by address. So the coloured graph does not see the order of cells with pairwise
  distinct addresses, nor cells that hold none of the placement's leaves.
- **Premises** (`splitsAt_unpar`, `reachAvoid_unpar`, `splitsAt_untensor`). The coloured graph of
  a premise placement is a sublist of the conclusion's: the conclusion's has two more edges at the
  rule's node, and, at a ⊗, the other premise's edges.
- **A ⅋ joins its premises** (`par_joins`), through its node, and `SplitsAt` at a ⊗ separates
  its premises (`not_reachAvoid_of_splitsAt`), at any occurrence.
- **The sides of a root ⊗** (`tensorSide`, `tensor_sides`). The side of a premise is what the
  premise's vertex reaches in the coloured graph without visiting the ⊗'s node.
  - When each premise has its own covering cells, the ⊗ splits the conclusion's coloured graph
    (`tensor_splitsAt`, L1): every edge away from the ⊗'s node stays within one premise.
  - When they are also connected, each premise's cells and formulas lie on its side
    (`tensor_sides`): an edge of a premise's incidence multigraph becomes a walk from a leaf's
    cell up to a component's root (`reachAvoid_up`), which never visits the ⊗.
  - With `SplitsAt`, the two sides are disjoint (`tensorSide_disjoint`) and each lies within its
    premise, so each premise's cells and formulas are exactly one side (`tensor_sides_iff`, L2).

**Its place.** A supporting module (role S): the graph bookkeeping of Theorem K (#58, C3;
promotion package 6). Four lemmas are general graph theory on locally coloured graphs:
`exists_index_map_of_sublist`, and `LocallyColouredGraph.reachAvoid_of_sublist`,
`.splitsAt_of_sublist` and `.reachAvoid_closed`. They are the sublist siblings of
`exists_index_map_of_perm`, `reachAvoid_of_perm` and `splitsAt_of_perm`, and stay here with their
only users.

**Scope.**
- `tensor_splitsAt` (L1) needs neither correctness nor connectedness, only that each premise's
  cells cover it; `tensor_sides` also needs each premise's cells connected.
- `tensorSide Θ cells A B x .l` is the local `side` in the proof of `split_tensor`
  (`CellNetSplitting`), by `rfl` (`tensorSide_left`). There it is a `let` inside a proof, not a
  declaration, so this module defines the side itself.

**Sources.** [derived] throughout. L1, L2 and the ⅋ case of L4⊗ are steps of the route to
Theorem K that #58 records (issuecomment-7171231671), a rework of the hand proof after van
Glabbeek and Hughes. The coloured graph is that of Di Guardia, Laurent, Tortora de Falco and Vaux
Auclair (arXiv:2603.03262v1, §6.5).

**Changes from the research proofs.** The research module `TranscendentalSyntax/CellNetSides.lean`
of branch `research/c3-cell-identity` at 9e170ce, whole, with the names of package 5 (#413):
- `LocalYeo.CGraph` is `LocallyColouredGraph`, and `CellNets.CEdge.ext'` is
  `LocallyColouredGraph.Edge.ext'`;
- the research `LocalYeo` block moves as #413 moved `LocalYeoPerm`'s:
  `LocalYeo.exists_index_map_of_sublist` and its private helper are in `TranscendentalSyntax.MLL`,
  and the three `LocalYeo.CGraph` lemmas are in `LocallyColouredGraph`;
- the import of the research `LocalYeoPerm` is `LocallyColouredGraphWalks`.

Two docstrings no longer cite a research note, and two lines are rewrapped. The header is new.
-/

namespace TranscendentalSyntax.MLL

/-! ## Sub-multigraphs -/

/-- The matching of positions of a sublist, on `Nat`. -/
private theorem exists_nat_index_map_of_sublist {α : Type} {l l' : List α} (h : l.Sublist l') :
    ∃ φ : Nat → Nat, (∀ i, i < l.length → φ i < l'.length) ∧
      (∀ i j, i < l.length → j < l.length → φ i = φ j → i = j) ∧
      ∀ i, i < l.length → l'[φ i]? = l[i]? := by
  induction h with
  | slnil => exact ⟨id, fun _ h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩
  | cons a _ ih =>
      obtain ⟨φ, hb, hinj, hval⟩ := ih
      refine ⟨fun i => φ i + 1, fun i hi => ?_, fun i j hi hj hij => ?_, fun i hi => ?_⟩
      · have := hb i hi
        simp only [List.length_cons]
        omega
      · exact hinj i j hi hj (Nat.add_right_cancel hij)
      · simp only [List.getElem?_cons_succ]
        exact hval i hi
  | cons_cons a _ ih =>
      obtain ⟨φ, hb, hinj, hval⟩ := ih
      refine ⟨fun i => if i = 0 then 0 else φ (i - 1) + 1, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons] at hi ⊢
        by_cases hi0 : i = 0
        · simp only [hi0, ite_true]
          omega
        · simp only [hi0, ite_false]
          have := hb (i - 1) (by omega)
          omega
      · intro i j hi hj hij
        simp only [List.length_cons] at hi hj
        by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
          simp only [hi0, hj0, ite_true, ite_false] at hij
        · omega
        · omega
        · omega
        · have := hinj (i - 1) (j - 1) (by omega) (by omega) (by omega)
          omega
      · intro i hi
        simp only [List.length_cons] at hi
        by_cases hi0 : i = 0
        · subst hi0
          rfl
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getElem?_cons_succ]
          exact hval k (by omega)

/-- **A sublist matches its positions**: an injective map of positions that keeps the entries. -/
theorem exists_index_map_of_sublist {α : Type} {l l' : List α} (h : l.Sublist l') :
    ∃ φ : Fin l.length → Fin l'.length, (∀ i j, φ i = φ j → i = j) ∧ ∀ i, l'[φ i] = l[i] := by
  obtain ⟨φ, hb, hinj, hval⟩ := exists_nat_index_map_of_sublist h
  refine ⟨fun i => ⟨φ i.1, hb i.1 i.2⟩,
    fun i j hij => Fin.ext (hinj i.1 j.1 i.2 j.2 (congrArg Fin.val hij)), fun i => ?_⟩
  have := hval i.1 i.2
  rw [List.getElem?_eq_getElem (hb i.1 i.2), List.getElem?_eq_getElem i.2] at this
  simpa using this

namespace LocallyColouredGraph

/-- **A walk in `G \ v` is one in `H \ v`** when `G`'s edges are a sublist of `H`'s. -/
theorem reachAvoid_of_sublist {V : Type} {G H : LocallyColouredGraph V} (h : G.Sublist H)
    {v a b : V} :
    G.ReachAvoid v a b → H.ReachAvoid v a b := by
  obtain ⟨φ, -, hφ⟩ := exists_index_map_of_sublist h
  exact ReachAvoid.move hφ

/-- **Splitting along sub-multigraphs**: two edges of `G` at `v` are two distinct edges of `H` at
`v`, with the same colours and ends, and a walk joining them in `G \ v` joins them in `H \ v`.
With `splitsAt_of_perm`, this covers sublists up to order. -/
theorem splitsAt_of_sublist {V : Type} {G H : LocallyColouredGraph V} {v : V} (h : G.Sublist H) :
    H.SplitsAt v → G.SplitsAt v := by
  intro hs d d' htd htd' hne hcol hr
  obtain ⟨φ, hinj, hφ⟩ := exists_index_map_of_sublist h
  refine hs (moveDart φ d) (moveDart φ d') (by rw [tail_moveDart hφ]; exact htd)
    (by rw [tail_moveDart hφ]; exact htd') (fun he => hne (hinj _ _ he))
    (by rw [tailColour_moveDart hφ, tailColour_moveDart hφ]; exact hcol) ?_
  rw [head_moveDart hφ, head_moveDart hφ]
  exact ReachAvoid.move hφ hr

/-- **A property kept along every edge avoiding `v` is kept along walks avoiding `v`.** -/
theorem reachAvoid_closed {V : Type} {G : LocallyColouredGraph V} {v : V} {P : V → Prop}
    (hP : ∀ d : G.Dart, G.tail d ≠ v → G.head d ≠ v → P (G.tail d) → P (G.head d))
    {a b : V} (h : G.ReachAvoid v a b) (ha : P a) : P b := by
  induction h with
  | refl _ => exact ha
  | step d ht hh _ ih => exact ih (hP d ht hh ha)

end LocallyColouredGraph

end TranscendentalSyntax.MLL

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

/-! ## Holders -/

/-- Cells appended after a cell holding `a` do not change its holder: `find?` stops there. -/
theorem holder_append_left {cells₁ : List (PCell S)} (cells₂ : List (PCell S)) {a : Addr}
    (h : ∃ c ∈ cells₁, a ∈ c.addrs) : holder (cells₁ ++ cells₂) a = holder cells₁ a := by
  have hs : (cells₁.find? fun c => c.addrs.contains a).isSome := by
    rw [List.find?_isSome]
    obtain ⟨c, hc, ha⟩ := h
    exact ⟨c, hc, by simpa using ha⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  unfold holder
  rw [List.find?_append, hc]
  rfl

/-- Cells prepended before the cells, none of them holding `a`, do not change its holder. -/
theorem holder_append_right (cells₁ : List (PCell S)) {cells₂ : List (PCell S)} {a : Addr}
    (h : ∀ c ∈ cells₁, a ∉ c.addrs) : holder (cells₁ ++ cells₂) a = holder cells₂ a := by
  have hn : (cells₁.find? fun c => c.addrs.contains a) = none :=
    List.find?_eq_none.2 fun c hc hca => h c hc (by simpa using hca)
  unfold holder
  rw [List.find?_append, hn]
  rfl

/-- **The holder does not see the order of the cells**, when their addresses are pairwise
distinct. -/
theorem holder_perm {cells cells' : List (PCell S)} (hnd : (cells.flatMap PCell.addrs).Nodup)
    (h : cells.Perm cells') (a : Addr) : holder cells a = holder cells' a := by
  by_cases ha : ∃ c ∈ cells, a ∈ c.addrs
  · obtain ⟨c, hc, ha⟩ := ha
    have hnd' : (cells'.flatMap PCell.addrs).Nodup := (h.flatMap_right _).nodup_iff.1 hnd
    rw [holder_eq hnd hc ha, holder_eq hnd' (h.subset hc) ha]
  · have e₁ : (cells.find? fun c => c.addrs.contains a) = none :=
      List.find?_eq_none.2 fun c hc hca => ha ⟨c, hc, by simpa using hca⟩
    have e₂ : (cells'.find? fun c => c.addrs.contains a) = none :=
      List.find?_eq_none.2 fun c hc hca => ha ⟨c, h.symm.subset hc, by simpa using hca⟩
    unfold holder
    rw [e₁, e₂]

/-! ## The coloured graph sees the cells only through the holders of the leaves -/

theorem vtx_congr {cells cells' : List (PCell S)} {D : Formula} {u : Addr}
    (h : IsLit D → holder cells u = holder cells' u) : vtx cells D u = vtx cells' D u := by
  by_cases hD : IsLit D
  · rw [vtx_of_isLit _ hD, vtx_of_isLit _ hD, h hD]
  · rw [vtx_of_not_isLit _ hD, vtx_of_not_isLit _ hD]

theorem vcol_congr {cells cells' : List (PCell S)} {D : Formula} {u : Addr}
    (h : IsLit D → holder cells u = holder cells' u) : vcol cells D u = vcol cells' D u := by
  by_cases hD : IsLit D
  · rw [vcol_of_isLit _ hD, vcol_of_isLit _ hD, h hD]
  · rw [vcol_of_not_isLit _ hD, vcol_of_not_isLit _ hD]

theorem kidEdge_congr {cells cells' : List (PCell S)} {k : Kid}
    (h : IsLit k.D → holder cells k.u = holder cells' k.u) : kidEdge cells k = kidEdge cells' k :=
  LocallyColouredGraph.Edge.ext' (by rw [kidEdge_a, kidEdge_a, vtx_congr h])
    (by rw [kidEdge_b, kidEdge_b])
    (by rw [kidEdge_ca, kidEdge_ca, vcol_congr h]) (by rw [kidEdge_cb, kidEdge_cb])

/-- **The coloured graph sees the cells only through the holders of the placement's leaves.** -/
theorem cgraph_congr {Θ : Plc} {cells cells' : List (PCell S)}
    (h : ∀ y ∈ Θ.leaves, holder cells y.2 = holder cells' y.2) :
    cgraph Θ cells = cgraph Θ cells' := by
  rw [cgraph_eq, cgraph_eq]
  exact List.map_congr_left fun k hk =>
    kidEdge_congr fun hl => h (k.D, k.u) (Plc.mem_leaves_of_occs (Plc.kids_spec hk).1 hl)

/-- **The coloured graph does not see the order of the cells**: it sees them only through `holder`,
which finds a leaf's cell by address. -/
theorem cgraph_perm_cells {Θ : Plc} {cells cells' : List (PCell S)}
    (hnd : (cells.flatMap PCell.addrs).Nodup) (h : cells.Perm cells') :
    cgraph Θ cells = cgraph Θ cells' :=
  cgraph_congr fun y _ => holder_perm hnd h y.2

/-- A permuted placement has the same coloured graph, up to the order of its edges. -/
theorem cgraph_perm {Θ Θ' : Plc} (cells : List (PCell S)) (h : Θ.Perm Θ') :
    (cgraph Θ cells).Perm (cgraph Θ' cells) :=
  h.flatMap_right _

/-- Cells after those that cover a placement do not change its coloured graph. -/
theorem cgraph_append_cells_left {Θ : Plc} {cells₁ : List (PCell S)} (cells₂ : List (PCell S))
    (h : Covers Θ cells₁) : cgraph Θ (cells₁ ++ cells₂) = cgraph Θ cells₁ :=
  cgraph_congr fun y hy => by
    obtain ⟨p, hp, e⟩ := leaf_mem_cellAddrs h (List.mem_map_of_mem (f := Prod.snd) hy)
    obtain ⟨c, hc, -, ha⟩ := mem_cellAddrs.1 hp
    exact holder_append_left cells₂ ⟨c, hc, e ▸ ha⟩

/-- Cells before, holding none of a placement's leaves, do not change its coloured graph. -/
theorem cgraph_append_cells_right {Θ : Plc} (cells₁ : List (PCell S)) {cells₂ : List (PCell S)}
    (h : ∀ y ∈ Θ.leaves, ∀ c ∈ cells₁, y.2 ∉ c.addrs) :
    cgraph Θ (cells₁ ++ cells₂) = cgraph Θ cells₂ :=
  cgraph_congr fun y hy => holder_append_right cells₁ (h y hy)

/-! ## The coloured graphs of premises -/

theorem cgraph_cons (C : Formula) (w : Addr) (Θ : Plc) (cells : List (PCell S)) :
    cgraph ((C, w) :: Θ) cells = treeEdges cells C w ++ cgraph Θ cells :=
  List.flatMap_cons

theorem cgraph_append (Θ Θ' : Plc) (cells : List (PCell S)) :
    cgraph (Θ ++ Θ') cells = cgraph Θ cells ++ cgraph Θ' cells :=
  List.flatMap_append

theorem treeEdges_par (cells : List (PCell S)) (A B : Formula) (y : Addr) :
    treeEdges cells (.par A B) y =
      premiseEdge cells A (y.child .l) y (Addr.child_ne y .l) 0 ::
        premiseEdge cells B (y.child .r) y (Addr.child_ne y .r) 0 ::
          (treeEdges cells A (y.child .l) ++ treeEdges cells B (y.child .r)) :=
  rfl

theorem treeEdges_tensor (cells : List (PCell S)) (A B : Formula) (y : Addr) :
    treeEdges cells (.tensor A B) y =
      premiseEdge cells A (y.child .l) y (Addr.child_ne y .l) 0 ::
        premiseEdge cells B (y.child .r) y (Addr.child_ne y .r) 1 ::
          (treeEdges cells A (y.child .l) ++ treeEdges cells B (y.child .r)) :=
  rfl

/-- The premise placement of a ⅋ has the conclusion's edges, but for the ⅋'s two. -/
theorem cgraph_unpar_sublist (A B : Formula) (y : Addr) (Θ : Plc) (cells : List (PCell S)) :
    (cgraph ((A, y.child .l) :: (B, y.child .r) :: Θ) cells).Sublist
      (cgraph ((.par A B, y) :: Θ) cells) := by
  rw [cgraph_cons, cgraph_cons, cgraph_cons, treeEdges_par, List.cons_append, List.cons_append,
    List.append_assoc]
  exact .cons _ (.cons _ (List.Sublist.refl _))

/-- The left premise placement of a ⊗ has a sublist of the conclusion's edges. -/
theorem cgraph_untensor_sublist_left (A B : Formula) (y : Addr) (Θ₁ Θ₂ : Plc)
    (cells : List (PCell S)) :
    (cgraph ((A, y.child .l) :: Θ₁) cells).Sublist
      (cgraph ((.tensor A B, y) :: (Θ₁ ++ Θ₂)) cells) := by
  rw [cgraph_cons, cgraph_cons, cgraph_append, treeEdges_tensor, List.cons_append,
    List.cons_append]
  exact .cons _ (.cons _ ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)))

/-- The right premise placement of a ⊗ has a sublist of the conclusion's edges. -/
theorem cgraph_untensor_sublist_right (A B : Formula) (y : Addr) (Θ₁ Θ₂ : Plc)
    (cells : List (PCell S)) :
    (cgraph ((B, y.child .r) :: Θ₂) cells).Sublist
      (cgraph ((.tensor A B, y) :: (Θ₁ ++ Θ₂)) cells) := by
  rw [cgraph_cons, cgraph_cons, cgraph_append, treeEdges_tensor, List.cons_append,
    List.cons_append]
  exact .cons _ (.cons _ ((List.sublist_append_right _ _).append (List.sublist_append_right _ _)))

/-- **Splitting is inherited by the premise of a ⅋**, at any vertex. -/
theorem splitsAt_unpar {A B : Formula} {y : Addr} {Θ : Plc} {cells : List (PCell S)}
    {v : Addr ⊕ Addr} :
    (cgraph ((.par A B, y) :: Θ) cells).SplitsAt v →
      (cgraph ((A, y.child .l) :: (B, y.child .r) :: Θ) cells).SplitsAt v :=
  LocallyColouredGraph.splitsAt_of_sublist (cgraph_unpar_sublist A B y Θ cells)

/-- **A walk in the coloured graph of a ⅋'s premise is one in the conclusion's.** -/
theorem reachAvoid_unpar {A B : Formula} {y : Addr} {Θ : Plc} {cells : List (PCell S)}
    {v a b : Addr ⊕ Addr} :
    (cgraph ((A, y.child .l) :: (B, y.child .r) :: Θ) cells).ReachAvoid v a b →
      (cgraph ((.par A B, y) :: Θ) cells).ReachAvoid v a b :=
  LocallyColouredGraph.reachAvoid_of_sublist (cgraph_unpar_sublist A B y Θ cells)

/-- The two premise placements of a ⊗, side by side, are apart. -/
theorem Plc.Apart.tensor_premises {A B : Formula} {y : Addr} {Θ₁ Θ₂ : Plc}
    (hA : Plc.Apart ((.tensor A B, y) :: (Θ₁ ++ Θ₂))) :
    Plc.Apart (((A, y.child .l) :: Θ₁) ++ ((B, y.child .r) :: Θ₂)) :=
  (hA.children (a := A) (b := B)).perm (List.Perm.cons _ List.perm_middle.symm)

/-- No leaf of a ⊗'s right premise is held by a cell of the left premise's covering. -/
theorem not_mem_left_cells {A B : Formula} {y : Addr} {Θ₁ Θ₂ : Plc} {cells₁ : List (PCell S)}
    (hA : Plc.Apart ((.tensor A B, y) :: (Θ₁ ++ Θ₂))) (h₁ : Covers ((A, y.child .l) :: Θ₁) cells₁) :
    ∀ u ∈ Plc.leaves ((B, y.child .r) :: Θ₂), ∀ c ∈ cells₁, u.2 ∉ c.addrs := by
  intro u hu c hc hcu
  have hnd := hA.tensor_premises.leaves_nodup
  rw [Plc.leaves_append, List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 _ (h₁.mem_leaf hc hcu) _ (List.mem_map_of_mem hu) rfl

/-- **Splitting is inherited by the left premise of a ⊗**, at any vertex, when the left premise's
cells cover it: they hold its leaves as the conclusion's cells do. -/
theorem splitsAt_untensor_left {A B : Formula} {y : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} {v : Addr ⊕ Addr}
    (h₁ : Covers ((A, y.child .l) :: Θ₁) cells₁) :
    (cgraph ((.tensor A B, y) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂)).SplitsAt v →
      (cgraph ((A, y.child .l) :: Θ₁) cells₁).SplitsAt v := by
  rw [← cgraph_append_cells_left cells₂ h₁]
  exact LocallyColouredGraph.splitsAt_of_sublist (cgraph_untensor_sublist_left A B y Θ₁ Θ₂ _)

/-- **Splitting is inherited by the right premise of a ⊗**, at any vertex, in an apart placement
whose left premise's cells cover it: no cell of the left premise holds a leaf of the right one. -/
theorem splitsAt_untensor_right {A B : Formula} {y : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} {v : Addr ⊕ Addr}
    (hA : Plc.Apart ((.tensor A B, y) :: (Θ₁ ++ Θ₂))) (h₁ : Covers ((A, y.child .l) :: Θ₁) cells₁) :
    (cgraph ((.tensor A B, y) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂)).SplitsAt v →
      (cgraph ((B, y.child .r) :: Θ₂) cells₂).SplitsAt v := by
  rw [← cgraph_append_cells_right cells₁ (not_mem_left_cells hA h₁)]
  exact LocallyColouredGraph.splitsAt_of_sublist (cgraph_untensor_sublist_right A B y Θ₁ Θ₂ _)

/-- **Splitting is inherited by both premises of a ⊗.** -/
theorem splitsAt_untensor {A B : Formula} {y : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} {v : Addr ⊕ Addr}
    (hA : Plc.Apart ((.tensor A B, y) :: (Θ₁ ++ Θ₂))) (h₁ : Covers ((A, y.child .l) :: Θ₁) cells₁)
    (hs : (cgraph ((.tensor A B, y) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂)).SplitsAt v) :
    (cgraph ((A, y.child .l) :: Θ₁) cells₁).SplitsAt v ∧
      (cgraph ((B, y.child .r) :: Θ₂) cells₂).SplitsAt v :=
  ⟨splitsAt_untensor_left h₁ hs, splitsAt_untensor_right hA h₁ hs⟩

/-! ## A ⅋ joins its premises -/

/-- A vertex at another address than a node's is not that node. -/
theorem vtx_ne_inr {cells : List (PCell S)} {D : Formula} {u x : Addr} (h : u ≠ x) :
    vtx cells D u ≠ .inr x := fun e => h (vtx_eq_inr e).2

/-- **A ⅋ joins its premises' vertices**, through its node, avoiding any other vertex: any ⅋
occurrence of the placement. -/
theorem par_joins_of_occ {Θ : Plc} {cells : List (PCell S)} {A B : Formula} {y : Addr}
    {v : Addr ⊕ Addr} (hy : (Formula.par A B, y) ∈ Θ.occs) (hv : v ≠ .inr y)
    (hvl : v ≠ vtx cells A (y.child .l)) (hvr : v ≠ vtx cells B (y.child .r)) :
    (cgraph Θ cells).ReachAvoid v (vtx cells A (y.child .l)) (vtx cells B (y.child .r)) := by
  obtain ⟨hkA, hkB⟩ := Plc.kids_of_occs (ten := false) hy
  obtain ⟨i₁, hi₁⟩ := exists_kidAt (cells := cells) hkA
  obtain ⟨i₂, hi₂⟩ := exists_kidAt (cells := cells) hkB
  have e₁ : (cgraph Θ cells).tail (i₁, false) = vtx cells A (y.child .l) := by
    rw [cgraph_tail, hi₁]
    rfl
  have e₂ : (cgraph Θ cells).head (i₁, false) = .inr y := by
    rw [cgraph_head, hi₁]
    rfl
  have e₃ : (cgraph Θ cells).tail (i₂, true) = .inr y := by
    rw [cgraph_tail, hi₂]
    rfl
  have e₄ : (cgraph Θ cells).head (i₂, true) = vtx cells B (y.child .r) := by
    rw [cgraph_head, hi₂]
    rfl
  have w₁ := reachAvoid_single (v := v) (i₁, false) (by rw [e₁]; exact Ne.symm hvl)
    (by rw [e₂]; exact Ne.symm hv)
  have w₂ := reachAvoid_single (v := v) (i₂, true) (by rw [e₃]; exact Ne.symm hv)
    (by rw [e₄]; exact Ne.symm hvr)
  rw [e₁, e₂] at w₁
  rw [e₃, e₄] at w₂
  exact reachAvoid_trans w₁ w₂

/-- **A ⅋ joins its premises' vertices**, through its node, avoiding any other vertex. -/
theorem par_joins {A B : Formula} {y : Addr} {Θ : Plc} {cells : List (PCell S)}
    {v : Addr ⊕ Addr} (hv : v ≠ .inr y) (hvl : v ≠ vtx cells A (y.child .l))
    (hvr : v ≠ vtx cells B (y.child .r)) :
    (cgraph ((.par A B, y) :: Θ) cells).ReachAvoid v
      (vtx cells A (y.child .l)) (vtx cells B (y.child .r)) :=
  par_joins_of_occ (Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩) hv hvl hvr

/-! ## The sides of a root ⊗ -/

/-- **The side of a root ⊗ at `x` on its premise `s`**, in the coloured graph of
`(A ⊗ B, x) :: Θ`: the vertices that the premise's vertex reaches without visiting the ⊗'s node.
-/
def tensorSide (Θ : Plc) (cells : List (PCell S)) (A B : Formula) (x : Addr) (s : Side) :
    Addr ⊕ Addr → Prop :=
  (cgraph ((.tensor A B, x) :: Θ) cells).ReachAvoid (.inr x) (vtx cells (s.pick A B) (x.child s))

/-- **The left side is `split_tensor`'s local `side`**, by unfolding. -/
theorem tensorSide_left (Θ : Plc) (cells : List (PCell S)) (A B : Formula) (w : Addr) :
    tensorSide Θ cells A B w .l = fun v =>
      (cgraph ((Formula.tensor A B, w) :: Θ) cells).ReachAvoid (.inr w)
        (vtx cells A (w.child .l)) v :=
  rfl

/-- **`SplitsAt` at a ⊗ separates its two premises**: their edges at the ⊗ have colours `0` and
`1`, so their vertices are not joined without visiting it. Any ⊗ occurrence of the placement. -/
theorem not_reachAvoid_of_splitsAt {Θ : Plc} {cells : List (PCell S)} {A B : Formula} {x : Addr}
    (hx : (Formula.tensor A B, x) ∈ Θ.occs) (hs : (cgraph Θ cells).SplitsAt (.inr x)) :
    ¬ (cgraph Θ cells).ReachAvoid (.inr x) (vtx cells A (x.child .l))
      (vtx cells B (x.child .r)) := by
  obtain ⟨hkA, hkB⟩ := Plc.kids_of_occs (ten := true) hx
  obtain ⟨i₁, hi₁⟩ := exists_kidAt (cells := cells) hkA
  obtain ⟨i₂, hi₂⟩ := exists_kidAt (cells := cells) hkB
  have h := hs (i₁, true) (i₂, true) (by rw [cgraph_tail, hi₁]; rfl)
    (by rw [cgraph_tail, hi₂]; rfl) (fun e => by
      have := congrArg (fun i => (kidAt i).s) e
      simp only [hi₁, hi₂] at this
      exact Addr.Side.l_ne_r this)
    (by rw [cgraph_tailColour, cgraph_tailColour, hi₁, hi₂]; simp [Kid.colour, Side.idx])
  rwa [cgraph_head, cgraph_head, hi₁, hi₂] at h

/-- **With `SplitsAt`, the two sides of a root ⊗ are disjoint**: a vertex on both would join the
⊗'s two premises without visiting it. -/
theorem tensorSide_disjoint {Θ : Plc} {cells : List (PCell S)} {A B : Formula} {x : Addr}
    (hs : (cgraph ((.tensor A B, x) :: Θ) cells).SplitsAt (.inr x)) {z : Addr ⊕ Addr}
    (hl : tensorSide Θ cells A B x .l z) (hr : tensorSide Θ cells A B x .r z) : False :=
  not_reachAvoid_of_splitsAt (Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩) hs
    (reachAvoid_trans hl (reachAvoid_symm hr))

/-- **The sides do not depend on the order of the cells or of the other formulas.** -/
theorem tensorSide_perm {Θ Θ' : Plc} {cells cells' : List (PCell S)} {A B : Formula} {x : Addr}
    {s : Side} (hnd : (cells.flatMap PCell.addrs).Nodup) (hc : cells.Perm cells')
    (hΘ : Θ.Perm Θ') {z : Addr ⊕ Addr} (h : tensorSide Θ cells A B x s z) :
    tensorSide Θ' cells' A B x s z := by
  unfold tensorSide at h ⊢
  rw [cgraph_perm_cells hnd hc, vtx_congr fun _ => holder_perm hnd hc _] at h
  exact LocallyColouredGraph.reachAvoid_of_perm (cgraph_perm cells' (List.Perm.cons _ hΘ)) h

/-- **Two coverings side by side** cover the two placements side by side. -/
theorem Covers.append {Φ₁ Φ₂ : Plc} {cells₁ cells₂ : List (PCell S)} (h₁ : Covers Φ₁ cells₁)
    (h₂ : Covers Φ₂ cells₂) : Covers (Φ₁ ++ Φ₂) (cells₁ ++ cells₂) := by
  refine ⟨fun c hc => (List.mem_append.1 hc).elim (h₁.1 c) (h₂.1 c), ?_⟩
  rw [List.flatMap_append, Plc.leaves_append]
  exact h₁.2.append h₂.2

theorem Plc.occs_append (Θ Θ' : Plc) : Plc.occs (Θ ++ Θ') = Θ.occs ++ Θ'.occs :=
  List.flatMap_append

theorem occs_pick_sub {A B : Formula} {x : Addr} (s : Side) :
    ∀ o ∈ occs (s.pick A B) (x.child s), o ∈ occs (.tensor A B) x := by
  intro o ho
  cases s
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ho)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ ho)

/-- **No occurrence of a premise of a root ⊗ is at or below the ⊗.** -/
theorem premise_occ_ne {A B : Formula} {x : Addr} {Θ Θ' : Plc} {s : Side}
    (hA : Plc.Apart ((.tensor A B, x) :: Θ)) (hsub : Θ'.Sublist Θ) {o : Formula × Addr}
    (ho : o ∈ Plc.occs ((s.pick A B, x.child s) :: Θ')) {t : Addr} (ht : o.2.Below t) :
    t ≠ x := by
  rintro rfl
  obtain ⟨c, hc, hoc⟩ := Plc.mem_occs.1 ho
  have hct := (occs_below c.1 c.2 o hoc).trans ht
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Addr.not_child_below _ s hct
  · exact ((Plc.apart_cons.1 hA).1 c (hsub.subset hc)).2 hct

/-- **The occurrences of a premise of a root ⊗ are occurrences of the conclusion.** -/
theorem premise_occ_mem {A B : Formula} {x : Addr} {Θ Θ' : Plc} {s : Side} (hsub : Θ'.Sublist Θ)
    {o : Formula × Addr} (ho : o ∈ Plc.occs ((s.pick A B, x.child s) :: Θ')) :
    o ∈ Plc.occs ((.tensor A B, x) :: Θ) := by
  obtain ⟨c, hc, hoc⟩ := Plc.mem_occs.1 ho
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Plc.mem_occs.2 ⟨_, List.mem_cons_self, occs_pick_sub s o hoc⟩
  · exact Plc.mem_occs.2 ⟨c, List.mem_cons_of_mem _ (hsub.subset hc), hoc⟩

/-- **From a leaf's cell up to an occurrence of a premise of a root ⊗**, in the conclusion's
coloured graph, without visiting the ⊗. -/
theorem premise_up {A B : Formula} {x : Addr} {Θ Θ' : Plc} {cells : List (PCell S)} {s : Side}
    (hA : Plc.Apart ((.tensor A B, x) :: Θ)) (hsub : Θ'.Sublist Θ) {o : Formula × Addr}
    (ho : o ∈ Plc.occs ((s.pick A B, x.child s) :: Θ')) {y : Formula × Addr}
    (hy : y ∈ litLeaves o.1 o.2) :
    (cgraph ((.tensor A B, x) :: Θ) cells).ReachAvoid (.inr x) (.inl (holder cells y.2).1)
      (vtx cells o.1 o.2) :=
  reachAvoid_up (.inr x) o.1 o.2 (premise_occ_mem hsub ho) y hy
    (fun _ ht _ e => premise_occ_ne hA hsub ho ht (Sum.inr.inj e).symm) Sum.inr_ne_inl

/-- **A switched component of a premise of a root ⊗, in the conclusion's coloured graph**: an
edge of the premise's incidence multigraph, from a cell to the component of one of its leaves,
becomes a walk from the cell up to the component's root, without visiting the ⊗. -/
theorem premise_comp_walk {A B : Formula} {x : Addr} {Θ Θ' : Plc} {cells cells' : List (PCell S)}
    {s : Side} (hA : Plc.Apart ((.tensor A B, x) :: Θ)) (hsub : Θ'.Sublist Θ)
    (hnd : (cells.flatMap PCell.addrs).Nodup) (hcs : ∀ c ∈ cells', c ∈ cells)
    (hcov : Covers ((s.pick A B, x.child s) :: Θ') cells') (σ : Switching) {p : Addr × Addr}
    (hp : p ∈ cellAddrs cells') :
    ∃ D, (D, Plc.compOf ((s.pick A B, x.child s) :: Θ') σ p.2) ∈
        Plc.occs ((s.pick A B, x.child s) :: Θ') ∧
      (cgraph ((.tensor A B, x) :: Θ) cells).ReachAvoid (.inr x) (.inl p.1)
        (vtx cells D (Plc.compOf ((s.pick A B, x.child s) :: Θ') σ p.2)) := by
  have hA' : Plc.Apart ((s.pick A B, x.child s) :: Θ') := hA.child hsub s
  obtain ⟨c', hc', hp₁, hp₂⟩ := mem_cellAddrs.1 hp
  obtain ⟨c, hc, q, hq, hqp⟩ := Plc.exists_comps σ (cellAddrs_leaf hcov hp)
  rw [← hqp, Plc.compOf_eq hA' σ hc hq]
  obtain ⟨D, hD⟩ : ∃ D, (D, q.2) ∈ occs c.1 c.2 := by
    rcases comps_root_occ σ c.1 c.2 c.2 q hq with h | h
    · exact ⟨c.1, h ▸ self_mem_occs _ _⟩
    · exact h
  have hbelow : q.2.Below q.1 := by
    rcases comps_root σ c.1 c.2 c.2 q hq with h | ⟨-, -, h₃⟩
    · exact h ▸ mem_comps_below hq
    · exact h₃
  obtain ⟨y, hy, hyq⟩ := List.mem_map.1 (mem_comps_leaf hq)
  have hyD : y ∈ litLeaves D q.2 :=
    mem_litLeaves_of_below c.1 c.2 (D, q.2) hD y hy (hyq ▸ hbelow)
  have hDocc : (D, q.2) ∈ Plc.occs ((s.pick A B, x.child s) :: Θ') := Plc.mem_occs.2 ⟨c, hc, hD⟩
  refine ⟨D, hDocc, ?_⟩
  have h := premise_up (cells := cells) hA hsub hDocc hyD
  rw [hyq, hqp, holder_eq hnd (hcs c' hc') hp₂] at h
  rw [hp₁]
  exact h

/-- The incidence multigraph's vertices whose coloured-graph vertex is on the side `s`: a cell by
its name, a switched component by its root's occurrence. -/
def SideVtx (Θ Φ : Plc) (cells : List (PCell S)) (A B : Formula) (x : Addr) (s : Side) :
    Addr ⊕ Addr → Prop
  | .inl n => tensorSide Θ cells A B x s (.inl n)
  | .inr r => ∃ D, (D, r) ∈ Φ.occs ∧ tensorSide Θ cells A B x s (vtx cells D r)

/-- The ends of an incidence multigraph's traversal: a cell and the component of one of its
leaves, in one order or the other. -/
theorem incidence_ends {Φ : Plc} {cells : List (PCell S)} {σ : Switching}
    (d : (incidence Φ cells σ).Dart) :
    ∃ p ∈ cellAddrs cells,
      ((incidence Φ cells σ).tail d = .inl p.1 ∧
          (incidence Φ cells σ).head d = .inr (Φ.compOf σ p.2)) ∨
        ((incidence Φ cells σ).tail d = .inr (Φ.compOf σ p.2) ∧
          (incidence Φ cells σ).head d = .inl p.1) := by
  obtain ⟨i, b⟩ := d
  have hi : i.val < (cellAddrs cells).length :=
    Nat.lt_of_lt_of_eq i.isLt (incidence_length Φ cells σ)
  refine ⟨(cellAddrs cells)[i.val], List.getElem_mem hi, ?_⟩
  have he : (incidence Φ cells σ)[i] = incEdge Φ σ (cellAddrs cells)[i.val] :=
    incidence_getElem i.val i.isLt
  cases b
  · refine .inl ⟨?_, ?_⟩
    · unfold LocallyColouredGraph.tail
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [he]
      rfl
    · unfold LocallyColouredGraph.head
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [he]
      rfl
  · refine .inr ⟨?_, ?_⟩
    · unfold LocallyColouredGraph.tail
      simp only [↓reduceIte]
      rw [he]
      rfl
    · unfold LocallyColouredGraph.head
      simp only [↓reduceIte]
      rw [he]
      rfl

/-- A cell's traversal leaving it, in an incidence multigraph. -/
theorem exists_incidence_dart {Φ : Plc} {cells : List (PCell S)} {σ : Switching}
    {p : Addr × Addr} (hp : p ∈ cellAddrs cells) :
    ∃ d : (incidence Φ cells σ).Dart, (incidence Φ cells σ).tail d = .inl p.1 := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
  have hi' : i < (incidence Φ cells σ).length := by
    rw [incidence_length]
    exact hi
  refine ⟨(⟨i, hi'⟩, false), ?_⟩
  have he : (incidence Φ cells σ)[(⟨i, hi'⟩ : Fin (incidence Φ cells σ).length)] =
      incEdge Φ σ (cellAddrs cells)[i] :=
    incidence_getElem i hi'
  unfold LocallyColouredGraph.tail
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [he, e]
  rfl

/-- **Each premise of a root ⊗ lies on its side** (`tensor_sides`, one premise): its cells and its
other formulas are reached from the premise's vertex without visiting the ⊗. The premise's cells
are connected, so one switching's incidence multigraph joins each cell to a cell holding a leaf of
the premise's formula, and its edges become walks avoiding the ⊗ (`premise_comp_walk`). -/
theorem premise_sides {A B : Formula} {x : Addr} {Θ Θ' : Plc} {cells cells' : List (PCell S)}
    {s : Side} (hA : Plc.Apart ((.tensor A B, x) :: Θ)) (hsub : Θ'.Sublist Θ)
    (hnd : (cells.flatMap PCell.addrs).Nodup) (hcs : ∀ c ∈ cells', c ∈ cells)
    (hcov : Covers ((s.pick A B, x.child s) :: Θ') cells')
    (hcon : Connected ((s.pick A B, x.child s) :: Θ') cells') :
    (∀ c ∈ cells', tensorSide Θ cells A B x s (.inl c.name)) ∧
      ∀ e ∈ Θ', tensorSide Θ cells A B x s (vtx cells e.1 e.2) := by
  have hA' : Plc.Apart ((s.pick A B, x.child s) :: Θ') := hA.child hsub s
  -- the side passes along every incidence edge
  have hstep : ∀ (σ : Switching) (d : (incidence ((s.pick A B, x.child s) :: Θ') cells' σ).Dart),
      SideVtx Θ ((s.pick A B, x.child s) :: Θ') cells A B x s
          ((incidence ((s.pick A B, x.child s) :: Θ') cells' σ).tail d) →
        SideVtx Θ ((s.pick A B, x.child s) :: Θ') cells A B x s
          ((incidence ((s.pick A B, x.child s) :: Θ') cells' σ).head d) := by
    intro σ d hd
    obtain ⟨p, hp, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := incidence_ends d <;>
      obtain ⟨D, hD, hw⟩ := premise_comp_walk hA hsub hnd hcs hcov σ hp <;>
      rw [ht] at hd <;> rw [hh]
    · exact ⟨D, hD, reachAvoid_trans hd hw⟩
    · obtain ⟨D', hD', hw'⟩ := hd
      have e := congrArg Prod.fst (hA'.occ_eq hD hD' rfl)
      simp only at e
      subst e
      exact reachAvoid_trans hw' (reachAvoid_symm hw)
  have hreach : ∀ (σ : Switching) {u w : Addr ⊕ Addr},
      (incidence ((s.pick A B, x.child s) :: Θ') cells' σ).Reach u w →
        SideVtx Θ ((s.pick A B, x.child s) :: Θ') cells A B x s u →
          SideVtx Θ ((s.pick A B, x.child s) :: Θ') cells A B x s w := by
    intro σ u w h
    induction h with
    | refl _ => exact id
    | step d _ ih => exact fun hu => ih (hstep σ d hu)
  have hholder : ∀ {p : Addr × Addr}, p ∈ cellAddrs cells' → (holder cells p.2).1 = p.1 := by
    intro p hp
    obtain ⟨c, hc, h₁, h₂⟩ := mem_cellAddrs.1 hp
    rw [holder_eq hnd (hcs c hc) h₂, h₁]
  -- a cell holding a leaf of the premise's formula is on the side
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ (litLeaves_ne_nil (s.pick A B) (x.child s))
  have hy₀' : y₀ ∈ Plc.leaves ((s.pick A B, x.child s) :: Θ') :=
    Plc.mem_leaves.2 ⟨_, List.mem_cons_self, hy₀⟩
  obtain ⟨p₀, hp₀, e₀⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hy₀')
  have hgood₀ : SideVtx Θ ((s.pick A B, x.child s) :: Θ') cells A B x s (.inl p₀.1) := by
    have h := premise_up (cells := cells) (s := s) hA hsub
      (Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩) hy₀
    rw [← e₀, hholder hp₀] at h
    exact reachAvoid_symm h
  obtain ⟨d₀, hd₀⟩ := exists_incidence_dart (Φ := (s.pick A B, x.child s) :: Θ')
    (σ := fun _ => .l) hp₀
  -- every cell of the premise is joined to it, in the incidence multigraph
  have hcells : ∀ c ∈ cells', tensorSide Θ cells A B x s (.inl c.name) := by
    intro c hc
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hcov.addrs_ne_nil hc)
    obtain ⟨d, hd⟩ := exists_incidence_dart (Φ := (s.pick A B, x.child s) :: Θ')
      (σ := fun _ => .l) ((mem_cellAddrs (p := (c.name, a))).2 ⟨c, hc, rfl, ha⟩)
    have h := hcon (fun _ => .l) d₀ d
    rw [hd₀, hd] at h
    exact hreach _ h hgood₀
  refine ⟨hcells, fun e he => ?_⟩
  -- every other formula is reached from a cell holding one of its leaves
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (litLeaves_ne_nil e.1 e.2)
  have hy' : y ∈ Plc.leaves ((s.pick A B, x.child s) :: Θ') :=
    Plc.mem_leaves.2 ⟨e, List.mem_cons_of_mem _ he, hy⟩
  obtain ⟨p, hp, ep⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hy')
  obtain ⟨c, hc, hn, -⟩ := mem_cellAddrs.1 hp
  have h := premise_up (cells := cells) (s := s) hA hsub
    (Plc.mem_occs.2 ⟨e, List.mem_cons_of_mem _ he, self_mem_occs _ _⟩) hy
  rw [← ep, hholder hp, hn] at h
  exact reachAvoid_trans (hcells c hc) h

/-- **The vertices of a placement's occurrences**, in the coloured graph of `cells`. -/
def occVtx (cells : List (PCell S)) (Φ : Plc) (z : Addr ⊕ Addr) : Prop :=
  ∃ o ∈ Φ.occs, z = vtx cells o.1 o.2

/-- **Walks away from a node stay in a class of vertices** that holds both ends of each edge not at
the node, when another class, disjoint from it, holds both ends of the other edges. -/
theorem cgraph_closed {Θ : Plc} {cells : List (PCell S)} {x : Addr} {P Q : Addr ⊕ Addr → Prop}
    (hdisj : ∀ z, P z → Q z → False)
    (hends : ∀ k ∈ Θ.kids, k.w = x ∨ (P (vtx cells k.D k.u) ∧ P (.inr k.w)) ∨
      (Q (vtx cells k.D k.u) ∧ Q (.inr k.w)))
    {a b : Addr ⊕ Addr} (h : (cgraph Θ cells).ReachAvoid (.inr x) a b) (ha : P a) : P b := by
  refine LocallyColouredGraph.reachAvoid_closed (fun d ht hh hP => ?_) h ha
  have hk := kidAt_mem d.1
  rw [cgraph_tail] at ht hP
  rw [cgraph_head] at hh ⊢
  rcases hends _ hk with hw | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    cases hd : d.2 <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at ht hh hP ⊢
  · exact absurd (congrArg Sum.inr hw) hh
  · exact absurd (congrArg Sum.inr hw) ht
  · exact h₂
  · exact h₁
  · exact (hdisj _ hP h₁).elim
  · exact (hdisj _ hP h₂).elim

/-- The premise occurrences of the conclusion of a root ⊗: the ⊗'s two, and those of each
premise placement. -/
theorem tensor_kids {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} {k : Kid}
    (hk : k ∈ Plc.kids ((.tensor A B, x) :: (Θ₁ ++ Θ₂))) :
    k = ⟨A, x, .l, true⟩ ∨ k = ⟨B, x, .r, true⟩ ∨ k ∈ Plc.kids ((A, x.child .l) :: Θ₁) ∨
      k ∈ Plc.kids ((B, x.child .r) :: Θ₂) := by
  simp only [Plc.kids, List.flatMap_cons, List.flatMap_append, kids, List.cons_append,
    List.mem_cons, List.mem_append] at hk ⊢
  rcases hk with h | h | (h | h) | (h | h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl (.inr h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- Both ends of a premise occurrence's edge are vertices of the placement's occurrences. -/
theorem kid_ends_occVtx {Φ : Plc} {cells : List (PCell S)} {k : Kid} (hk : k ∈ Φ.kids) :
    occVtx cells Φ (vtx cells k.D k.u) ∧ occVtx cells Φ (.inr k.w) := by
  obtain ⟨h₁, a, b, h₂, -⟩ := Plc.kids_spec hk
  have hnl : ¬ IsLit (bin k.ten a b) := by
    cases k.ten <;> simp [bin, IsLit]
  exact ⟨⟨(k.D, k.u), h₁, rfl⟩, ⟨(bin k.ten a b, k.w), h₂, (vtx_of_not_isLit _ hnl _).symm⟩⟩

/-- **The two premises of a root ⊗ have disjoint vertices** in the conclusion's coloured graph:
distinct nodes, and distinct cells, when each premise has its own covering cells. -/
theorem tensor_occVtx_disjoint {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂)
    (z : Addr ⊕ Addr) (hz₁ : occVtx (cells₁ ++ cells₂) ((A, x.child .l) :: Θ₁) z)
    (hz₂ : occVtx (cells₁ ++ cells₂) ((B, x.child .r) :: Θ₂) z) : False := by
  obtain ⟨o₁, ho₁, rfl⟩ := hz₁
  obtain ⟨o₂, ho₂, e⟩ := hz₂
  have hΨ := hA.tensor_premises
  have hnd := (Covers.append h₁ h₂).addrs_nodup hΨ
  by_cases hl₁ : IsLit o₁.1 <;> by_cases hl₂ : IsLit o₂.1
  · -- two cells, one holding a leaf of each premise
    rw [vtx_of_isLit _ hl₁, vtx_of_isLit _ hl₂, Sum.inl.injEq] at e
    obtain ⟨p₁, hp₁, e₁⟩ := leaf_mem_cellAddrs h₁
      (List.mem_map_of_mem (f := Prod.snd) (Plc.mem_leaves_of_occs ho₁ hl₁))
    obtain ⟨c₁, hc₁, -, ha₁⟩ := mem_cellAddrs.1 hp₁
    obtain ⟨p₂, hp₂, e₂⟩ := leaf_mem_cellAddrs h₂
      (List.mem_map_of_mem (f := Prod.snd) (Plc.mem_leaves_of_occs ho₂ hl₂))
    obtain ⟨c₂, hc₂, -, ha₂⟩ := mem_cellAddrs.1 hp₂
    rw [e₁] at ha₁
    rw [e₂] at ha₂
    rw [holder_eq hnd (List.mem_append_left _ hc₁) ha₁,
      holder_eq hnd (List.mem_append_right _ hc₂) ha₂] at e
    have hnd' := hΨ.leaves_nodup
    rw [Plc.leaves_append, List.map_append, List.nodup_append] at hnd'
    exact hnd'.2.2 _ (h₁.mem_leaf hc₁ (PCell.name_mem (h₁.addrs_ne_nil hc₁))) _
      (h₂.mem_leaf hc₂ (PCell.name_mem (h₂.addrs_ne_nil hc₂))) e
  · rw [vtx_of_isLit _ hl₁, vtx_of_not_isLit _ hl₂] at e
    exact Sum.inl_ne_inr e
  · rw [vtx_of_not_isLit _ hl₁, vtx_of_isLit _ hl₂] at e
    exact Sum.inr_ne_inl e
  · -- two nodes, one at an occurrence of each premise
    rw [vtx_of_not_isLit _ hl₁, vtx_of_not_isLit _ hl₂, Sum.inr.injEq] at e
    have hnd' := hΨ.occs_nodup
    rw [Plc.occs_append, List.map_append, List.nodup_append] at hnd'
    exact hnd'.2.2 _ (List.mem_map_of_mem ho₁) _ (List.mem_map_of_mem ho₂) e

/-- The ends of the conclusion's edges, by premise. -/
theorem tensor_kid_ends {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc}
    {cells : List (PCell S)} {k : Kid} (hk : k ∈ Plc.kids ((.tensor A B, x) :: (Θ₁ ++ Θ₂))) :
    k.w = x ∨
      (occVtx cells ((A, x.child .l) :: Θ₁) (vtx cells k.D k.u) ∧
        occVtx cells ((A, x.child .l) :: Θ₁) (.inr k.w)) ∨
      (occVtx cells ((B, x.child .r) :: Θ₂) (vtx cells k.D k.u) ∧
        occVtx cells ((B, x.child .r) :: Θ₂) (.inr k.w)) := by
  rcases tensor_kids hk with rfl | rfl | h | h
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl (kid_ends_occVtx h))
  · exact .inr (.inr (kid_ends_occVtx h))

/-- **A traversal leaving a root ⊗'s node goes up to one of its premises.** -/
theorem tensor_dart_at_root {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} {cells : List (PCell S)}
    (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    {d : (cgraph ((.tensor A B, x) :: (Θ₁ ++ Θ₂)) cells).Dart}
    (ht : (cgraph ((.tensor A B, x) :: (Θ₁ ++ Θ₂)) cells).tail d = .inr x) :
    d.2 = true ∧ (kidAt d.1 = ⟨A, x, .l, true⟩ ∨ kidAt d.1 = ⟨B, x, .r, true⟩) := by
  rw [cgraph_tail] at ht
  rcases tensor_kids (kidAt_mem d.1) with hk | hk | hk | hk <;>
    cases hd : d.2 <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at ht
  · rw [hk] at ht
    exact absurd ht (vtx_ne_inr (Addr.child_ne x .l))
  · exact ⟨rfl, .inl hk⟩
  · rw [hk] at ht
    exact absurd ht (vtx_ne_inr (Addr.child_ne x .r))
  · exact ⟨rfl, .inr hk⟩
  · obtain ⟨h₁, -⟩ := Plc.kids_spec hk
    exact absurd ht (vtx_ne_inr (premise_occ_ne (s := .l) hA (List.sublist_append_left Θ₁ Θ₂)
      h₁ (Addr.below_refl _)))
  · obtain ⟨-, a, b, h₂, -⟩ := Plc.kids_spec hk
    exact absurd (Sum.inr.inj ht) (premise_occ_ne (s := .l) hA
      (List.sublist_append_left Θ₁ Θ₂) h₂ (Addr.below_refl _))
  · obtain ⟨h₁, -⟩ := Plc.kids_spec hk
    exact absurd ht (vtx_ne_inr (premise_occ_ne (s := .r) hA (List.sublist_append_right Θ₁ Θ₂)
      h₁ (Addr.below_refl _)))
  · obtain ⟨-, a, b, h₂, -⟩ := Plc.kids_spec hk
    exact absurd (Sum.inr.inj ht) (premise_occ_ne (s := .r) hA
      (List.sublist_append_right Θ₁ Θ₂) h₂ (Addr.below_refl _))

/-- **L1: a root ⊗ whose premises have their own covering cells splits the conclusion's coloured
graph.** Every edge away from the ⊗'s node has both ends in one premise, and the premises' vertices
are disjoint, so no walk avoiding the node joins the ⊗'s two premises. -/
theorem tensor_splitsAt {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} {cells₁ cells₂ : List (PCell S)}
    (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂) :
    (cgraph ((.tensor A B, x) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂)).SplitsAt (.inr x) := by
  have hdisj := tensor_occVtx_disjoint hA h₁ h₂
  have hmemA : (A, x.child .l) ∈ Plc.occs ((A, x.child .l) :: Θ₁) :=
    Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩
  have hmemB : (B, x.child .r) ∈ Plc.occs ((B, x.child .r) :: Θ₂) :=
    Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩
  intro d d' htd htd' _ hcol hr
  obtain ⟨hd2, hk⟩ := tensor_dart_at_root hA htd
  obtain ⟨hd2', hk'⟩ := tensor_dart_at_root hA htd'
  rw [cgraph_tailColour, cgraph_tailColour, hd2, hd2'] at hcol
  rw [cgraph_head, cgraph_head, hd2, hd2'] at hr
  simp only [↓reduceIte] at hcol hr
  rcases hk with hk | hk <;> rcases hk' with hk' | hk' <;> rw [hk, hk'] at hcol hr
  · exact hcol rfl
  · exact hdisj _ (cgraph_closed hdisj (fun _ hk => tensor_kid_ends hk) hr ⟨_, hmemA, rfl⟩)
      ⟨_, hmemB, rfl⟩
  · exact hdisj _ ⟨_, hmemA, rfl⟩
      (cgraph_closed (fun z h h' => hdisj z h' h)
        (fun _ hk => (tensor_kid_ends hk).imp_right Or.symm) hr ⟨_, hmemB, rfl⟩)
  · exact hcol rfl

/-- **The left side lies within the left premise.** -/
theorem tensorSide_left_occVtx {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂)
    {z : Addr ⊕ Addr} (hz : tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .l z) :
    occVtx (cells₁ ++ cells₂) ((A, x.child .l) :: Θ₁) z :=
  cgraph_closed (tensor_occVtx_disjoint hA h₁ h₂) (fun _ hk => tensor_kid_ends hk) hz
    ⟨_, Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩, rfl⟩

/-- **The right side lies within the right premise.** -/
theorem tensorSide_right_occVtx {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂)
    {z : Addr ⊕ Addr} (hz : tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .r z) :
    occVtx (cells₁ ++ cells₂) ((B, x.child .r) :: Θ₂) z :=
  cgraph_closed (fun z h h' => tensor_occVtx_disjoint hA h₁ h₂ z h' h)
    (fun _ hk => (tensor_kid_ends hk).imp_right Or.symm) hz
    ⟨_, Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩, rfl⟩

/-- **L1 and the sides of a root ⊗.** Two covering, connected cell structures on the premises of
`A ⊗ B` at `x`: the coloured graph of the conclusion splits at `x`, and its two sides are the
premises' cells and other formulas. With `SplitsAt`, the two sides are disjoint
(`tensorSide_disjoint`): nothing is on both, so each premise's cells and formulas are exactly one
side (`tensor_sides_iff`). -/
theorem tensor_sides {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} {cells₁ cells₂ : List (PCell S)}
    (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (hc₁ : Connected ((A, x.child .l) :: Θ₁) cells₁)
    (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂) (hc₂ : Connected ((B, x.child .r) :: Θ₂) cells₂) :
    let G := cgraph ((.tensor A B, x) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂)
    let sideL := G.ReachAvoid (.inr x) (vtx (cells₁ ++ cells₂) A (x.child .l))
    let sideR := G.ReachAvoid (.inr x) (vtx (cells₁ ++ cells₂) B (x.child .r))
    G.SplitsAt (.inr x) ∧
      (∀ c ∈ cells₁, sideL (.inl c.name)) ∧ (∀ c ∈ cells₂, sideR (.inl c.name)) ∧
      (∀ e ∈ Θ₁, sideL (vtx (cells₁ ++ cells₂) e.1 e.2)) ∧
      (∀ e ∈ Θ₂, sideR (vtx (cells₁ ++ cells₂) e.1 e.2)) := by
  have hnd := (Covers.append h₁ h₂).addrs_nodup hA.tensor_premises
  obtain ⟨hcl, hel⟩ := premise_sides (s := .l) hA (List.sublist_append_left Θ₁ Θ₂) hnd
    (fun c hc => List.mem_append_left _ hc) h₁ hc₁
  obtain ⟨hcr, her⟩ := premise_sides (s := .r) hA (List.sublist_append_right Θ₁ Θ₂) hnd
    (fun c hc => List.mem_append_right _ hc) h₂ hc₂
  exact ⟨tensor_splitsAt hA h₁ h₂, hcl, hcr, hel, her⟩

/-- **Each premise's cells and formulas are exactly one side** (L2): among the
conclusion's cells and other formulas, the left side holds exactly the left premise's, and the
right side exactly the right premise's. So the sides, which the conclusion's coloured graph
determines, determine the premises. -/
theorem tensor_sides_iff {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} {cells₁ cells₂ : List (PCell S)}
    (hA : Plc.Apart ((.tensor A B, x) :: (Θ₁ ++ Θ₂)))
    (h₁ : Covers ((A, x.child .l) :: Θ₁) cells₁) (hc₁ : Connected ((A, x.child .l) :: Θ₁) cells₁)
    (h₂ : Covers ((B, x.child .r) :: Θ₂) cells₂) (hc₂ : Connected ((B, x.child .r) :: Θ₂) cells₂) :
    (∀ c ∈ cells₁ ++ cells₂,
        (tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .l (.inl c.name) ↔ c ∈ cells₁)) ∧
      (∀ c ∈ cells₁ ++ cells₂,
        (tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .r (.inl c.name) ↔ c ∈ cells₂)) ∧
      (∀ e ∈ Θ₁ ++ Θ₂,
        (tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .l (vtx (cells₁ ++ cells₂) e.1 e.2) ↔
          e ∈ Θ₁)) ∧
      ∀ e ∈ Θ₁ ++ Θ₂,
        (tensorSide (Θ₁ ++ Θ₂) (cells₁ ++ cells₂) A B x .r (vtx (cells₁ ++ cells₂) e.1 e.2) ↔
          e ∈ Θ₂) := by
  obtain ⟨hs, hcl, hcr, hel, her⟩ := tensor_sides hA h₁ hc₁ h₂ hc₂
  refine ⟨fun c hc => ⟨fun h => ?_, hcl c⟩, fun c hc => ⟨fun h => ?_, hcr c⟩,
    fun e he => ⟨fun h => ?_, hel e⟩, fun e he => ⟨fun h => ?_, her e⟩⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hc
    · exact (tensorSide_disjoint hs h (hcr c hc)).elim
  · rcases List.mem_append.1 hc with hc | hc
    · exact (tensorSide_disjoint hs (hcl c hc) h).elim
    · exact hc
  · rcases List.mem_append.1 he with he | he
    · exact he
    · exact (tensorSide_disjoint hs h (her e he)).elim
  · rcases List.mem_append.1 he with he | he
    · exact (tensorSide_disjoint hs (hel e he) h).elim
    · exact he

end TranscendentalSyntax.MLL.CellNets
