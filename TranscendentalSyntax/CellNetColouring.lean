import TranscendentalSyntax.CellNetDesequentialisation
import TranscendentalSyntax.LocalYeoPrinciple

/-!
# Cell nets: the coloured graph

The coloured graph of a cell net, in which the parametrised Local Yeo principle finds a splitting
root ⊗. Supporting lemmas for `CellSequentialisation`.

- **The coloured graph** (`premiseEdge`, `treeEdges`, `cgraph`).
  - Its vertices are cells (`inl`, by name) and connective nodes (`inr`, by address).
  - It has one edge for each non-root occurrence, from its own vertex to its parent's node.
  - A cell colours an edge by the leaf's position in it. A node colours its down edge `2`, and its
    up edges `0` and `1` at a ⊗, `0` and `0` at a ⅋.
  - The conclusions are left out; they would be DLTV's partial edges.
- **The coloured graph, occurrence by occurrence** (`Kid`, `kids`, `cgraph_eq`). Each edge of
  `cgraph` is the down edge of one premise occurrence. It goes from that occurrence's vertex
  (`vtx`: its cell for a literal, its node otherwise) to its parent's node, and the parent colours
  it by `Kid.colour`.
- **Cusp-points** are at nodes, with colour `0` or `1` (`cuspPoint_spec`). A cell's edges have
  pairwise distinct colours there, and a node has a single edge of colour `2`.
- **No cusp-free cycle** (`noCuspFreeCycle`): the coloured graph of a correct net has none.
  - Such a cycle lies in the switching graph of the switching that keeps the premises it uses.
  - Collapsing the switched components (`allComps`, `Plc.compAt`) turns its leaf edges into a
    closed trail of that switching's incidence multigraph (`exists_isCycle_of_collapse`).
  - It has a leaf edge, since at its deepest node it would otherwise use the node's down edge
    twice.
- **A splitting root ⊗** (`exists_splitting_tensor`): with no root ⅋ and some root ⊗, some root
  ⊗ splits.
  - The node-colour pairs `(w, 0)`, `(w, 1)` of the connectives (`nodePairs`) contain every
    cusp-point.
  - The list is non-empty, and `◁` is a strict order on it, so it has a `◁`-maximal element
    (`exists_maximal`). This is how the sequentialisation supplies the maximal pair that
    Theorem 3.6 assumes.
  - That element splits (`Principle.splitsAt_of_maximal`). Its node is a root, since a node's down
    edge leads above it in `◁` (`Principle.before_along`).

The coloured graph is in `LocallyColouredGraphs`' edge-supported, total-edge, loopless fragment,
which is `LocalYeo.Principle`'s scope (`LocalYeoPrinciple`).

**Its place.** A supporting module (role S): the coloured graph, and the two facts the
sequentialisation takes from the parametrised Local Yeo principle (#58, C3; promotion package 5).

**Sources.** The colouring is the well-colouring of DLTV §6.5 (p. 29), for cells of any arity: Di
Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for Locally Colored Graphs: the
Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1. The arguments here are our own.

**Changes from the research proofs.** Two research modules of branch `research/c3-cell-nets` at
59f08f1 are used:
- `TranscendentalSyntax/CellNetColouring.lean`, whole;
- the coloured graph (`premiseEdge`, `treeEdges`, `cgraph`), from
  `TranscendentalSyntax/CellNets.lean`.

They are unchanged but for the names of package 5's earlier PRs. The module imports
`LocalYeoPrinciple` for the cusp notions, which the research interface held.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

/-! ## The coloured graph -/

/-- The edge from the premise `C` at `u` up to its connective's node at `w`, with colour `colour`
at the node. -/
def premiseEdge (cells : List (PCell S)) (C : Formula) (u w : Addr) (h : u ≠ w) (colour : Nat) :
    LocallyColouredGraph.Edge (Addr ⊕ Addr) :=
  match C with
  | .atom _ | .negAtom _ =>
      ⟨.inl (holder cells u).1, .inr w, (holder cells u).2, colour, nofun⟩
  | _ => ⟨.inr u, .inr w, 2, colour, fun e => h (Sum.inr.inj e)⟩

/-- The edges of the formula `C` at `w`, except its own down edge. -/
def treeEdges (cells : List (PCell S)) : Formula → Addr → LocallyColouredGraph (Addr ⊕ Addr)
  | .atom _, _ | .negAtom _, _ => []
  | .tensor a b, w =>
      premiseEdge cells a (w.child .l) w (Addr.child_ne w .l) 0 ::
        premiseEdge cells b (w.child .r) w (Addr.child_ne w .r) 1 ::
          (treeEdges cells a (w.child .l) ++ treeEdges cells b (w.child .r))
  | .par a b, w =>
      premiseEdge cells a (w.child .l) w (Addr.child_ne w .l) 0 ::
        premiseEdge cells b (w.child .r) w (Addr.child_ne w .r) 0 ::
          (treeEdges cells a (w.child .l) ++ treeEdges cells b (w.child .r))

/-- **The coloured graph** of a cell structure.
- Vertices: cells (`inl`, by name) and connective nodes (`inr`, by address).
- Edges: one for each non-root occurrence, from its own vertex to its parent's node.
- Colours at a cell: the leaf's position in the cell.
- Colours at a node: `2` on the edge down; on the edges up, `0` and `1` at a ⊗, `0` and `0` at a ⅋.
- Conclusions are left out; they would be the paper's partial edges. -/
def cgraph (Θ : Plc) (cells : List (PCell S)) : LocallyColouredGraph (Addr ⊕ Addr) :=
  Θ.flatMap fun c => treeEdges cells c.1 c.2

/-! ## Generic list facts -/

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd e (List.pairwise_iff_getElem.1 h i j hi hj hij)
  · exact hij
  · exact absurd e.symm (List.pairwise_iff_getElem.1 h j i hj hi hij)

theorem eq_of_mem_map_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
      · exact hx.trans hy.symm
      · exact absurd (hx ▸ e ▸ List.mem_map_of_mem hy) h.1
      · exact absurd (hy ▸ e.symm ▸ List.mem_map_of_mem hx) h.1
      · exact ih h.2 hx hy

theorem idxOf_inj {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (e : l.idxOf a = l.idxOf b) : a = b := by
  have h₁ := List.getElem_idxOf (List.idxOf_lt_length_iff.2 ha)
  have h₂ := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hb)
  simp only [e] at h₁
  exact h₁.symm.trans h₂

/-! ## Premise occurrences -/

/-- **A premise occurrence**: `D`, at the child `s` of a connective at `w`, a ⊗ when `ten`. -/
structure Kid where
  /-- The premise. -/
  D : Formula
  /-- The connective's address. -/
  w : Addr
  /-- Which premise. -/
  s : Side
  /-- The connective is a ⊗. -/
  ten : Bool

/-- The premise's address. -/
def Kid.u (k : Kid) : Addr := k.w.child k.s

/-- `0` on the left, `1` on the right. -/
def Side.idx : Side → Nat
  | .l => 0
  | .r => 1

/-- The colour of a premise's edge at its connective: `0`, `1` at a ⊗; `0`, `0` at a ⅋. -/
def Kid.colour (k : Kid) : Nat := if k.ten then k.s.idx else 0

/-- **The premise occurrences of `C` at `w`.** -/
def kids : Formula → Addr → List Kid
  | .atom _, _ | .negAtom _, _ => []
  | .tensor a b, w =>
      ⟨a, w, .l, true⟩ :: ⟨b, w, .r, true⟩ :: (kids a (w.child .l) ++ kids b (w.child .r))
  | .par a b, w =>
      ⟨a, w, .l, false⟩ :: ⟨b, w, .r, false⟩ :: (kids a (w.child .l) ++ kids b (w.child .r))

/-- The premise occurrences of a placement, formula by formula. -/
def Plc.kids (Θ : Plc) : List Kid := Θ.flatMap fun c => CellNets.kids c.1 c.2

/-- **The vertex of an occurrence**: its cell for a literal, its node otherwise. -/
def vtx (cells : List (PCell S)) (D : Formula) (x : Addr) : Addr ⊕ Addr :=
  match D with
  | .atom _ | .negAtom _ => .inl (holder cells x).1
  | _ => .inr x

/-- The colour of an occurrence's down edge at its own vertex. -/
def vcol (cells : List (PCell S)) (D : Formula) (x : Addr) : Nat :=
  match D with
  | .atom _ | .negAtom _ => (holder cells x).2
  | _ => 2

/-- The down edge of a premise occurrence. -/
def kidEdge (cells : List (PCell S)) (k : Kid) : LocallyColouredGraph.Edge (Addr ⊕ Addr) :=
  premiseEdge cells k.D k.u k.w (Addr.child_ne k.w k.s) k.colour

theorem kidEdge_a (cells : List (PCell S)) (k : Kid) :
    (kidEdge cells k).a = vtx cells k.D k.u := by
  rcases k with ⟨D, w, s, ten⟩
  cases D <;> rfl

theorem kidEdge_b (cells : List (PCell S)) (k : Kid) : (kidEdge cells k).b = .inr k.w := by
  rcases k with ⟨D, w, s, ten⟩
  cases D <;> rfl

theorem kidEdge_ca (cells : List (PCell S)) (k : Kid) :
    (kidEdge cells k).ca = vcol cells k.D k.u := by
  rcases k with ⟨D, w, s, ten⟩
  cases D <;> rfl

theorem kidEdge_cb (cells : List (PCell S)) (k : Kid) : (kidEdge cells k).cb = k.colour := by
  rcases k with ⟨D, w, s, ten⟩
  cases D <;> rfl

theorem treeEdges_eq (cells : List (PCell S)) :
    ∀ (C : Formula) (w : Addr), treeEdges cells C w = (kids C w).map (kidEdge cells)
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, w => by
      simp only [treeEdges, kids, List.map_cons, List.map_append, treeEdges_eq cells a,
        treeEdges_eq cells b]
      rfl
  | .par a b, w => by
      simp only [treeEdges, kids, List.map_cons, List.map_append, treeEdges_eq cells a,
        treeEdges_eq cells b]
      rfl

theorem cgraph_eq (Θ : Plc) (cells : List (PCell S)) :
    cgraph Θ cells = Θ.kids.map (kidEdge cells) := by
  simp only [cgraph, Plc.kids, List.map_flatMap, treeEdges_eq]

theorem cgraph_length (Θ : Plc) (cells : List (PCell S)) :
    (cgraph Θ cells).length = Θ.kids.length := by
  rw [cgraph_eq, List.length_map]

/-- The premise occurrence of an edge of the coloured graph. -/
def kidAt {Θ : Plc} {cells : List (PCell S)} (i : Fin (cgraph Θ cells).length) : Kid :=
  Θ.kids[i.val]'(cgraph_length Θ cells ▸ i.isLt)

theorem cgraph_getElem {Θ : Plc} {cells : List (PCell S)} (i : Fin (cgraph Θ cells).length) :
    (cgraph Θ cells)[i] = kidEdge cells (kidAt i) := by
  unfold kidAt
  show (cgraph Θ cells)[i.val] = _
  rw [List.getElem_of_eq (cgraph_eq Θ cells), List.getElem_map]

section Darts

variable {Θ : Plc} {cells : List (PCell S)}

theorem cgraph_tail (d : (cgraph Θ cells).Dart) :
    (cgraph Θ cells).tail d =
      if d.2 then .inr (kidAt d.1).w else vtx cells (kidAt d.1).D (kidAt d.1).u := by
  unfold LocallyColouredGraph.tail
  rw [cgraph_getElem, kidEdge_a, kidEdge_b]

theorem cgraph_head (d : (cgraph Θ cells).Dart) :
    (cgraph Θ cells).head d =
      if d.2 then vtx cells (kidAt d.1).D (kidAt d.1).u else .inr (kidAt d.1).w := by
  unfold LocallyColouredGraph.head
  rw [cgraph_getElem, kidEdge_a, kidEdge_b]

theorem cgraph_tailColour (d : (cgraph Θ cells).Dart) :
    (cgraph Θ cells).tailColour d =
      if d.2 then (kidAt d.1).colour else vcol cells (kidAt d.1).D (kidAt d.1).u := by
  unfold LocallyColouredGraph.tailColour
  rw [cgraph_getElem, kidEdge_ca, kidEdge_cb]

theorem cgraph_headColour (d : (cgraph Θ cells).Dart) :
    (cgraph Θ cells).headColour d =
      if d.2 then vcol cells (kidAt d.1).D (kidAt d.1).u else (kidAt d.1).colour := by
  unfold LocallyColouredGraph.headColour
  rw [cgraph_getElem, kidEdge_ca, kidEdge_cb]

end Darts

/-! ## Occurrences -/

/-- The binary connective of a kind: ⊗ when `ten`, ⅋ otherwise. -/
def bin (ten : Bool) (a b : Formula) : Formula := if ten then .tensor a b else .par a b

/-- **The occurrences of `C` at `w`**, in preorder. -/
def occs : Formula → Addr → List (Formula × Addr)
  | .atom i, w => [(.atom i, w)]
  | .negAtom i, w => [(.negAtom i, w)]
  | .tensor a b, w => (.tensor a b, w) :: (occs a (w.child .l) ++ occs b (w.child .r))
  | .par a b, w => (.par a b, w) :: (occs a (w.child .l) ++ occs b (w.child .r))

/-- The occurrences of a placement, formula by formula. -/
def Plc.occs (Θ : Plc) : List (Formula × Addr) := Θ.flatMap fun c => CellNets.occs c.1 c.2

theorem self_mem_occs : ∀ (C : Formula) (w : Addr), (C, w) ∈ occs C w
  | .atom _, _ | .negAtom _, _ => by simp [occs]
  | .tensor _ _, _ | .par _ _, _ => by simp [occs]

theorem occs_below : ∀ (C : Formula) (w : Addr), ∀ x ∈ occs C w, w.Below x.2
  | .atom _, w, x, hx | .negAtom _, w, x, hx => by
      simp only [occs, List.mem_singleton] at hx
      subst hx
      exact Addr.below_refl w
  | .tensor a b, w, x, hx | .par a b, w, x, hx => by
      simp only [occs, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Addr.below_refl w
      · exact (Addr.below_child w .l).trans (occs_below a _ x hx)
      · exact (Addr.below_child w .r).trans (occs_below b _ x hx)

theorem occs_nodup : ∀ (C : Formula) (w : Addr), ((occs C w).map Prod.snd).Nodup
  | .atom _, _ | .negAtom _, _ => by simp [occs]
  | .tensor a b, w | .par a b, w => by
      have hside : ∀ (E : Formula) (s : Side), ∀ x ∈ (occs E (w.child s)).map Prod.snd,
          (w.child s).Below x := fun E s x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact occs_below E _ y hy
      simp only [occs, List.map_cons, List.map_append, List.nodup_cons, List.mem_append,
        List.nodup_append]
      refine ⟨fun h => ?_, occs_nodup a _, occs_nodup b _, fun x hx y hy e => ?_⟩
      · rcases h with h | h
        · exact Addr.not_child_below w .l (hside a .l w h)
        · exact Addr.not_child_below w .r (hside b .r w h)
      · subst e
        exact Addr.Side.l_ne_r (Addr.side_eq_of_below (hside a .l x hx) (hside b .r x hy))

/-- Literal occurrences are leaves. -/
theorem mem_litLeaves_of_occs : ∀ (C : Formula) (w : Addr), ∀ x ∈ occs C w, IsLit x.1 →
    x ∈ litLeaves C w
  | .atom _, w, x, hx, _ | .negAtom _, w, x, hx, _ => by
      simp only [occs, List.mem_singleton] at hx
      subst hx
      simp [litLeaves]
  | .tensor a b, w, x, hx, hl | .par a b, w, x, hx, hl => by
      simp only [occs, List.mem_cons, List.mem_append] at hx
      simp only [litLeaves, List.mem_append]
      rcases hx with rfl | hx | hx
      · exact absurd hl (by simp [IsLit])
      · exact .inl (mem_litLeaves_of_occs a _ x hx hl)
      · exact .inr (mem_litLeaves_of_occs b _ x hx hl)

theorem Plc.mem_occs {Θ : Plc} {x : Formula × Addr} :
    x ∈ Θ.occs ↔ ∃ c ∈ Θ, x ∈ CellNets.occs c.1 c.2 := List.mem_flatMap

theorem Plc.Apart.occs_nodup {Θ : Plc} (h : Θ.Apart) : (Θ.occs.map Prod.snd).Nodup := by
  induction Θ with
  | nil => simp [Plc.occs]
  | cons c Θ ih =>
      obtain ⟨hc, hΘ⟩ := Plc.apart_cons.1 h
      simp only [Plc.occs, List.flatMap_cons, List.map_append, List.nodup_append] at ih ⊢
      refine ⟨CellNets.occs_nodup _ _, ih hΘ, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, ⟨d, hd, hq⟩, rfl⟩ := hy
      have h₁ := occs_below _ _ p hp
      have h₂ := occs_below _ _ q hq
      rw [← hxy] at h₂
      rcases h₁.total h₂ with h₃ | h₃
      · exact (hc d hd).1 h₃
      · exact (hc d hd).2 h₃

/-- In an apart placement, an address is the address of one occurrence only. -/
theorem Plc.Apart.occ_eq {Θ : Plc} (h : Θ.Apart) {x y : Formula × Addr} (hx : x ∈ Θ.occs)
    (hy : y ∈ Θ.occs) (e : x.2 = y.2) : x = y :=
  eq_of_mem_map_nodup h.occs_nodup hx hy e

theorem Plc.mem_leaves_of_occs {Θ : Plc} {x : Formula × Addr} (hx : x ∈ Θ.occs) (hl : IsLit x.1) :
    x ∈ Θ.leaves := by
  obtain ⟨c, hc, hx⟩ := Plc.mem_occs.1 hx
  exact Plc.mem_leaves.2 ⟨c, hc, mem_litLeaves_of_occs _ _ x hx hl⟩

/-! ## Premise occurrences and occurrences -/

theorem kids_spec : ∀ (C : Formula) (w : Addr), ∀ k ∈ kids C w,
    (k.D, k.u) ∈ occs C w ∧ ∃ a b, (bin k.ten a b, k.w) ∈ occs C w ∧ k.D = k.s.pick a b
  | .atom _, _, k, hk | .negAtom _, _, k, hk => by simp [kids] at hk
  | .tensor a b, w, k, hk => by
      simp only [kids, List.mem_cons, List.mem_append] at hk
      rcases hk with rfl | rfl | hk | hk
      · exact ⟨by simp [occs, Kid.u, self_mem_occs], a, b, by simp [occs, bin], rfl⟩
      · exact ⟨by simp [occs, Kid.u, self_mem_occs], a, b, by simp [occs, bin], rfl⟩
      · obtain ⟨h₁, a', b', h₂, h₃⟩ := kids_spec a _ k hk
        exact ⟨by simp [occs, h₁], a', b', by simp [occs, h₂], h₃⟩
      · obtain ⟨h₁, a', b', h₂, h₃⟩ := kids_spec b _ k hk
        exact ⟨by simp [occs, h₁], a', b', by simp [occs, h₂], h₃⟩
  | .par a b, w, k, hk => by
      simp only [kids, List.mem_cons, List.mem_append] at hk
      rcases hk with rfl | rfl | hk | hk
      · exact ⟨by simp [occs, Kid.u, self_mem_occs], a, b, by simp [occs, bin], rfl⟩
      · exact ⟨by simp [occs, Kid.u, self_mem_occs], a, b, by simp [occs, bin], rfl⟩
      · obtain ⟨h₁, a', b', h₂, h₃⟩ := kids_spec a _ k hk
        exact ⟨by simp [occs, h₁], a', b', by simp [occs, h₂], h₃⟩
      · obtain ⟨h₁, a', b', h₂, h₃⟩ := kids_spec b _ k hk
        exact ⟨by simp [occs, h₁], a', b', by simp [occs, h₂], h₃⟩

theorem kids_of_occs : ∀ (C : Formula) (w : Addr) {ten : Bool} {a b : Formula} {x : Addr},
    (bin ten a b, x) ∈ occs C w →
      (⟨a, x, .l, ten⟩ : Kid) ∈ kids C w ∧ (⟨b, x, .r, ten⟩ : Kid) ∈ kids C w
  | .atom _, _, ten, _, _, _, h | .negAtom _, _, ten, _, _, _, h => by
      cases ten <;> simp [occs, bin] at h
  | .tensor c₁ c₂, w, ten, a, b, x, h => by
      simp only [occs, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · cases ten <;> simp_all [bin, kids]
      · obtain ⟨h₁, h₂⟩ := kids_of_occs c₁ _ h
        exact ⟨by simp [kids, h₁], by simp [kids, h₂]⟩
      · obtain ⟨h₁, h₂⟩ := kids_of_occs c₂ _ h
        exact ⟨by simp [kids, h₁], by simp [kids, h₂]⟩
  | .par c₁ c₂, w, ten, a, b, x, h => by
      simp only [occs, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · cases ten <;> simp_all [bin, kids]
      · obtain ⟨h₁, h₂⟩ := kids_of_occs c₁ _ h
        exact ⟨by simp [kids, h₁], by simp [kids, h₂]⟩
      · obtain ⟨h₁, h₂⟩ := kids_of_occs c₂ _ h
        exact ⟨by simp [kids, h₁], by simp [kids, h₂]⟩

theorem occs_root_or_kid : ∀ (C : Formula) (w : Addr), ∀ x ∈ occs C w,
    x = (C, w) ∨ ∃ k ∈ kids C w, k.u = x.2 ∧ k.D = x.1
  | .atom _, _, x, hx | .negAtom _, _, x, hx => by
      simp only [occs, List.mem_singleton] at hx
      exact .inl hx
  | .tensor a b, w, x, hx => by
      simp only [occs, List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · rcases occs_root_or_kid a _ x hx with rfl | ⟨k, hk, h₁, h₂⟩
        · exact .inr ⟨⟨a, w, .l, true⟩, by simp [kids], rfl, rfl⟩
        · exact .inr ⟨k, by simp [kids, hk], h₁, h₂⟩
      · rcases occs_root_or_kid b _ x hx with rfl | ⟨k, hk, h₁, h₂⟩
        · exact .inr ⟨⟨b, w, .r, true⟩, by simp [kids], rfl, rfl⟩
        · exact .inr ⟨k, by simp [kids, hk], h₁, h₂⟩
  | .par a b, w, x, hx => by
      simp only [occs, List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · rcases occs_root_or_kid a _ x hx with rfl | ⟨k, hk, h₁, h₂⟩
        · exact .inr ⟨⟨a, w, .l, false⟩, by simp [kids], rfl, rfl⟩
        · exact .inr ⟨k, by simp [kids, hk], h₁, h₂⟩
      · rcases occs_root_or_kid b _ x hx with rfl | ⟨k, hk, h₁, h₂⟩
        · exact .inr ⟨⟨b, w, .r, false⟩, by simp [kids], rfl, rfl⟩
        · exact .inr ⟨k, by simp [kids, hk], h₁, h₂⟩

theorem kids_perm_occs : ∀ (C : Formula) (w : Addr),
    ((kids C w).map fun k => (k.D, k.u)).Perm (occs C w).tail
  | .atom _, _ | .negAtom _, _ => by simp [kids, occs]
  | .tensor a b, w | .par a b, w => by
      have ha := kids_perm_occs a (w.child .l)
      have hb := kids_perm_occs b (w.child .r)
      have ea : occs a (w.child .l) = (a, w.child .l) :: (occs a (w.child .l)).tail := by
        cases a <;> rfl
      have eb : occs b (w.child .r) = (b, w.child .r) :: (occs b (w.child .r)).tail := by
        cases b <;> rfl
      simp only [kids, occs, List.map_cons, List.map_append, List.tail_cons]
      rw [ea, eb]
      simp only [Kid.u, List.cons_append]
      refine List.Perm.cons _ ?_
      exact (List.Perm.cons _ (ha.append hb)).trans List.perm_middle.symm

theorem kids_u_nodup (C : Formula) (w : Addr) : ((kids C w).map Kid.u).Nodup := by
  have h := (kids_perm_occs C w).map Prod.snd
  rw [List.map_map] at h
  have e : (Prod.snd ∘ fun k : Kid => (k.D, k.u)) = Kid.u := rfl
  rw [e] at h
  refine (h.nodup_iff).2 ?_
  rw [List.map_tail]
  exact (occs_nodup C w).sublist (List.tail_sublist _)

theorem kids_u_below (C : Formula) (w : Addr) : ∀ k ∈ kids C w, w.Below k.u ∧ k.u ≠ w := by
  intro k hk
  have hmem : (k.D, k.u) ∈ (occs C w).tail :=
    (kids_perm_occs C w).subset (List.mem_map_of_mem (f := fun k => (k.D, k.u)) hk)
  refine ⟨occs_below C w _ (List.mem_of_mem_tail hmem), fun e => ?_⟩
  have hmem' : k.u ∈ ((occs C w).map Prod.snd).tail := by
    rw [← List.map_tail]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩
  have hnd := occs_nodup C w
  have e₀ : occs C w = (C, w) :: (occs C w).tail := by cases C <;> rfl
  rw [e₀, List.map_cons, List.nodup_cons] at hnd
  rw [e₀, List.map_cons, List.tail_cons, e] at hmem'
  exact hnd.1 hmem'

theorem Plc.Apart.kids_u_nodup {Θ : Plc} (h : Θ.Apart) : (Θ.kids.map Kid.u).Nodup := by
  induction Θ with
  | nil => simp [Plc.kids]
  | cons c Θ ih =>
      obtain ⟨hc, hΘ⟩ := Plc.apart_cons.1 h
      simp only [Plc.kids, List.flatMap_cons, List.map_append, List.nodup_append] at ih ⊢
      refine ⟨CellNets.kids_u_nodup _ _, ih hΘ, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      obtain ⟨k, hk, rfl⟩ := hx
      obtain ⟨k', ⟨d, hd, hk'⟩, rfl⟩ := hy
      have h₁ := (kids_u_below _ _ k hk).1
      have h₂ := (kids_u_below _ _ k' hk').1
      rw [← hxy] at h₂
      rcases h₁.total h₂ with h₃ | h₃
      · exact (hc d hd).1 h₃
      · exact (hc d hd).2 h₃

theorem Plc.kids_spec {Θ : Plc} {k : Kid} (hk : k ∈ Θ.kids) :
    (k.D, k.u) ∈ Θ.occs ∧ ∃ a b, (bin k.ten a b, k.w) ∈ Θ.occs ∧ k.D = k.s.pick a b := by
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h₁, a, b, h₂, h₃⟩ := CellNets.kids_spec _ _ k hk
  exact ⟨Plc.mem_occs.2 ⟨c, hc, h₁⟩, a, b, Plc.mem_occs.2 ⟨c, hc, h₂⟩, h₃⟩

theorem Plc.kids_of_occs {Θ : Plc} {ten : Bool} {a b : Formula} {x : Addr}
    (h : (bin ten a b, x) ∈ Θ.occs) :
    (⟨a, x, .l, ten⟩ : Kid) ∈ Θ.kids ∧ (⟨b, x, .r, ten⟩ : Kid) ∈ Θ.kids := by
  obtain ⟨c, hc, h⟩ := Plc.mem_occs.1 h
  obtain ⟨h₁, h₂⟩ := CellNets.kids_of_occs _ _ h
  exact ⟨List.mem_flatMap.2 ⟨c, hc, h₁⟩, List.mem_flatMap.2 ⟨c, hc, h₂⟩⟩

theorem Plc.occs_root_or_kid {Θ : Plc} {x : Formula × Addr} (hx : x ∈ Θ.occs) :
    x ∈ Θ ∨ ∃ k ∈ Θ.kids, k.u = x.2 ∧ k.D = x.1 := by
  obtain ⟨c, hc, hx⟩ := Plc.mem_occs.1 hx
  rcases CellNets.occs_root_or_kid _ _ x hx with rfl | ⟨k, hk, h⟩
  · exact .inl hc
  · exact .inr ⟨k, List.mem_flatMap.2 ⟨c, hc, hk⟩, h⟩

/-- Two edges of the coloured graph with one premise occurrence's address are one edge. -/
theorem kidAt_inj {Θ : Plc} {cells : List (PCell S)} (hA : Θ.Apart)
    {i j : Fin (cgraph Θ cells).length} (e : (kidAt i).u = (kidAt j).u) : i = j := by
  have hnd := hA.kids_u_nodup
  have hi : i.val < Θ.kids.length := cgraph_length Θ cells ▸ i.isLt
  have hj : j.val < Θ.kids.length := cgraph_length Θ cells ▸ j.isLt
  apply Fin.ext
  refine nodup_getElem_inj hnd (by simpa using hi) (by simpa using hj) ?_
  simpa [kidAt] using e

theorem kidAt_mem {Θ : Plc} {cells : List (PCell S)} (i : Fin (cgraph Θ cells).length) :
    kidAt i ∈ Θ.kids := List.getElem_mem _

/-- An edge of the coloured graph for each premise occurrence. -/
theorem exists_kidAt {Θ : Plc} {cells : List (PCell S)} {k : Kid} (hk : k ∈ Θ.kids) :
    ∃ i : Fin (cgraph Θ cells).length, kidAt i = k := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hk
  exact ⟨⟨i, cgraph_length Θ cells ▸ hi⟩, e⟩

theorem vtx_eq_inr {cells : List (PCell S)} {D : Formula} {x y : Addr}
    (h : vtx cells D x = .inr y) : ¬ IsLit D ∧ x = y := by
  cases D <;> simp_all [vtx, IsLit]

theorem vtx_eq_inl {cells : List (PCell S)} {D : Formula} {x n : Addr}
    (h : vtx cells D x = .inl n) : IsLit D ∧ (holder cells x).1 = n := by
  cases D <;> simp_all [vtx, IsLit]

theorem vtx_of_not_isLit (cells : List (PCell S)) {D : Formula} (h : ¬ IsLit D) (x : Addr) :
    vtx cells D x = .inr x := by
  cases D <;> simp_all [vtx, IsLit]

theorem vcol_of_not_isLit (cells : List (PCell S)) {D : Formula} (h : ¬ IsLit D) (x : Addr) :
    vcol cells D x = 2 := by
  cases D <;> simp_all [vcol, IsLit]

theorem vtx_of_isLit (cells : List (PCell S)) {D : Formula} (h : IsLit D) (x : Addr) :
    vtx cells D x = .inl (holder cells x).1 := by
  cases D <;> simp_all [vtx, IsLit]

theorem vcol_of_isLit (cells : List (PCell S)) {D : Formula} (h : IsLit D) (x : Addr) :
    vcol cells D x = (holder cells x).2 := by
  cases D <;> simp_all [vcol, IsLit]

theorem Kid.colour_lt (k : Kid) : k.colour < 2 := by
  unfold Kid.colour Side.idx
  split <;> (try split) <;> omega

/-! ## The darts at a vertex -/

section DartsAt

variable {Θ : Plc} {cells : List (PCell S)}

/-- A dart leaving a node goes up from it to a premise's node or cell, or down from it. -/
theorem cgraph_tail_inr {d : (cgraph Θ cells).Dart} {x : Addr}
    (h : (cgraph Θ cells).tail d = .inr x) :
    (d.2 = true ∧ (kidAt d.1).w = x) ∨
      (d.2 = false ∧ ¬ IsLit (kidAt d.1).D ∧ (kidAt d.1).u = x) := by
  rw [cgraph_tail] at h
  cases hd : d.2 <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  · exact .inr ⟨rfl, vtx_eq_inr h⟩
  · exact .inl ⟨rfl, Sum.inr.inj h⟩

/-- A dart leaving a cell goes down from one of its leaves. -/
theorem cgraph_tail_inl {d : (cgraph Θ cells).Dart} {n : Addr}
    (h : (cgraph Θ cells).tail d = .inl n) :
    d.2 = false ∧ IsLit (kidAt d.1).D ∧ (holder cells (kidAt d.1).u).1 = n := by
  rw [cgraph_tail] at h
  cases hd : d.2 <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, vtx_eq_inl h⟩
  · exact absurd h Sum.inr_ne_inl

/-- A literal premise occurrence is a leaf of the placement, so a leaf of some cell. -/
theorem kid_leaf_cell (hcov : Covers Θ cells) {k : Kid} (hk : k ∈ Θ.kids) (hl : IsLit k.D) :
    ∃ c ∈ cells, k.u ∈ c.addrs := by
  have hleaf := Plc.mem_leaves_of_occs (Plc.kids_spec hk).1 hl
  obtain ⟨p, hp, e⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hleaf)
  obtain ⟨c, hc, -, h⟩ := mem_cellAddrs.1 hp
  exact ⟨c, hc, by rw [← show p.2 = k.u from e]; exact h⟩

/-- **The cusp-points** are at nodes, with colour `0` or `1`: a cell's edges have pairwise
distinct colours there, and a node has one edge of colour `2`. -/
theorem cuspPoint_spec (hA : Θ.Apart) (hcov : Covers Θ cells) {x : (Addr ⊕ Addr) × Nat}
    (h : (cgraph Θ cells).CuspPoint x) : ∃ k ∈ Θ.kids, x.1 = .inr k.w ∧ x.2 < 2 := by
  obtain ⟨d, d', hne, ht, ht', hc, hc'⟩ := h
  rcases hx : x.1 with n | y
  · exfalso
    rw [hx] at ht ht'
    obtain ⟨h₁, hl₁, hn₁⟩ := cgraph_tail_inl ht
    obtain ⟨h₂, hl₂, hn₂⟩ := cgraph_tail_inl ht'
    obtain ⟨c₁, hc₁, hu₁⟩ := kid_leaf_cell hcov (kidAt_mem d.1) hl₁
    obtain ⟨c₂, hc₂, hu₂⟩ := kid_leaf_cell hcov (kidAt_mem d'.1) hl₂
    have hnd := hcov.addrs_nodup hA
    rw [holder_eq hnd hc₁ hu₁] at hn₁
    rw [holder_eq hnd hc₂ hu₂] at hn₂
    have hcc : c₁ = c₂ := eq_of_name_eq hnd (fun c hc => hcov.addrs_ne_nil hc) hc₁ hc₂
      (hn₁.trans hn₂.symm)
    subst hcc
    rw [cgraph_tailColour, h₁] at hc
    rw [cgraph_tailColour, h₂] at hc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hc hc'
    have e₁ : (holder cells (kidAt d.1).u).2 = x.2 := by rwa [vcol_of_isLit _ hl₁] at hc
    have e₂ : (holder cells (kidAt d'.1).u).2 = x.2 := by rwa [vcol_of_isLit _ hl₂] at hc'
    rw [holder_eq hnd hc₁ hu₁] at e₁
    rw [holder_eq hnd hc₁ hu₂] at e₂
    exact hne (kidAt_inj hA (idxOf_inj hu₁ hu₂ (e₁.trans e₂.symm)))
  · rw [hx] at ht ht'
    rcases cgraph_tail_inr ht with ⟨h₁, hw₁⟩ | ⟨h₁, hl₁, hu₁⟩
    · refine ⟨kidAt d.1, kidAt_mem d.1, hw₁ ▸ rfl, ?_⟩
      rw [cgraph_tailColour, h₁] at hc
      simp only [↓reduceIte] at hc
      exact hc ▸ Kid.colour_lt _
    rcases cgraph_tail_inr ht' with ⟨h₂, hw₂⟩ | ⟨h₂, hl₂, hu₂⟩
    · refine ⟨kidAt d'.1, kidAt_mem d'.1, hw₂ ▸ rfl, ?_⟩
      rw [cgraph_tailColour, h₂] at hc'
      simp only [↓reduceIte] at hc'
      exact hc' ▸ Kid.colour_lt _
    · exact absurd (kidAt_inj hA (hu₁.trans hu₂.symm)) hne

end DartsAt

/-! ## A splitting root ⊗ -/

/-- **A strict order on a non-empty list has a maximal element in it.** -/
theorem exists_maximal {α : Type} (R : α → α → Prop) (hirr : ∀ x, ¬ R x x)
    (htr : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (L : List α), L ≠ [] → ∃ m ∈ L, ∀ y ∈ L, ¬ R m y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun y hy => by
      rw [List.mem_singleton.1 hy]
      exact hirr a⟩
  | a :: b :: L, _ => by
      obtain ⟨m, hm, hmax⟩ := exists_maximal R hirr htr (b :: L) (List.cons_ne_nil _ _)
      by_cases hma : R m a
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]
          exact hirr a
        · exact fun hay => hmax y hy (htr hma hay)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]
          exact hma
        · exact hmax y hy

/-- The node-colour pairs `(w, 0)` and `(w, 1)` of the connectives: the terminal choice. -/
def nodePairs (Θ : Plc) : List ((Addr ⊕ Addr) × Nat) :=
  Θ.kids.flatMap fun k => [(.inr k.w, 0), (.inr k.w, 1)]

theorem mem_nodePairs {Θ : Plc} {x : (Addr ⊕ Addr) × Nat} :
    x ∈ nodePairs Θ ↔ ∃ k ∈ Θ.kids, x.1 = .inr k.w ∧ x.2 < 2 := by
  simp only [nodePairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact ⟨k, hk, rfl, Nat.zero_lt_two⟩
    · exact ⟨k, hk, rfl, Nat.one_lt_two⟩
  · rintro ⟨k, hk, h₁, h₂⟩
    refine ⟨k, hk, ?_⟩
    obtain ⟨x₁, x₂⟩ := x
    simp only at h₁ h₂
    subst h₁
    rcases x₂ with _ | _ | x₂
    · exact .inl rfl
    · exact .inr rfl
    · omega

/-- **A splitting root ⊗, from the absence of cusp-free cycles**: when no root is a ⅋ and some
root is a ⊗, some root ⊗ splits. -/
theorem exists_splitting_tensor_of (hY : Principle) {Θ : Plc} (hA : Θ.Apart) (N : CNet S Θ)
    (hncf : (cgraph Θ N.cells).NoCuspFreeCycle) (hpar : ∀ e ∈ Θ, ∀ a b, e.1 ≠ .par a b)
    (htens : ∃ e ∈ Θ, ∃ a b, e.1 = .tensor a b) :
    ∃ A B w, (Formula.tensor A B, w) ∈ Θ ∧ (cgraph Θ N.cells).SplitsAt (.inr w) := by
  have hcov : Covers Θ N.cells := ⟨N.length_eq, N.cover⟩
  obtain ⟨e, he, a, b, hab⟩ := htens
  have hne : nodePairs Θ ≠ [] := by
    have hocc : (bin true a b, e.2) ∈ Θ.occs := by
      have := Plc.mem_occs.2 ⟨e, he, self_mem_occs e.1 e.2⟩
      rwa [hab] at this
    have hk := (Plc.kids_of_occs hocc).1
    exact List.ne_nil_of_mem (a := ((Sum.inr e.2 : Addr ⊕ Addr), 0))
      (mem_nodePairs.2 ⟨_, hk, rfl, Nat.zero_lt_two⟩)
  obtain ⟨m, hm, hmax⟩ := exists_maximal (cgraph Θ N.cells).Before
    (hY.before_irrefl (cgraph Θ N.cells)) (hY.before_trans (cgraph Θ N.cells)) _ hne
  obtain ⟨k, hk, hm₁, hm₂⟩ := mem_nodePairs.1 hm
  obtain ⟨-, a', b', hocc, -⟩ := Plc.kids_spec hk
  have hsplit : (cgraph Θ N.cells).SplitsAt m.1 :=
    hY.splitsAt_of_maximal (cgraph Θ N.cells) (· ∈ nodePairs Θ) hncf
      (fun x hx => .inl (mem_nodePairs.2 (cuspPoint_spec hA hcov hx))) m hm hmax
  rw [hm₁] at hsplit
  rcases Plc.occs_root_or_kid hocc with hroot | ⟨k', hk', hu', hD'⟩
  · cases hten : k.ten
    · rw [hten] at hroot
      exact absurd rfl (hpar _ hroot a' b')
    · rw [hten] at hroot
      exact ⟨a', b', k.w, hroot, hsplit⟩
  · -- the node is not a root: its down edge leads above it in `◁`
    exfalso
    obtain ⟨i, hi⟩ := exists_kidAt (cells := N.cells) hk'
    have hnl : ¬ IsLit k'.D := by
      rw [hD']
      cases k.ten <;> simp [bin, IsLit]
    have htail : (cgraph Θ N.cells).tail (i, false) = .inr k.w := by
      rw [cgraph_tail]
      simp only [Bool.false_eq_true, ↓reduceIte, hi]
      rw [vtx_of_not_isLit _ hnl, hu']
    have hcol : (cgraph Θ N.cells).tailColour (i, false) = 2 := by
      rw [cgraph_tailColour]
      simp only [Bool.false_eq_true, ↓reduceIte, hi]
      exact vcol_of_not_isLit _ hnl _
    have hcusp : ¬ (cgraph Θ N.cells).CuspPoint
        ((cgraph Θ N.cells).tail (i, false), (cgraph Θ N.cells).tailColour (i, false)) := by
      intro h
      obtain ⟨-, -, -, h₂⟩ := cuspPoint_spec hA hcov h
      simp only [hcol] at h₂
      omega
    have hα : m.2 ≠ (cgraph Θ N.cells).tailColour (i, false) := by
      rw [hcol]
      omega
    have hb := hY.before_along (cgraph Θ N.cells) (i, false) m.2 hncf hcusp hα
    rw [htail] at hb
    apply hmax _ _ (by rw [show m = (Sum.inr k.w, m.2) from Prod.ext hm₁ rfl]; exact hb)
    refine mem_nodePairs.2 ⟨kidAt i, kidAt_mem i, ?_, ?_⟩
    · rw [cgraph_head]
      simp
    · rw [cgraph_headColour]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Kid.colour_lt _

/-! ## Cycles and their collapse -/

section Cycles

variable {V W : Type}

theorem DartChain.succ_back {δ ν : Type} {tl hd : δ → ν} {Back : δ → δ → Prop} :
    ∀ {ds : List δ}, DartChain tl hd Back ds → ∀ x ∈ ds.dropLast,
      ∃ z ∈ ds, tl z = hd x ∧ ¬ Back x z
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | d :: d' :: ds, .cons chain forward rest, x, hx => by
      rw [List.dropLast_cons_cons] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨d', List.mem_cons_of_mem _ List.mem_cons_self, chain, forward⟩
      · obtain ⟨z, hz, h⟩ := DartChain.succ_back rest x hx
        exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

/-- **Around a cycle with distinct tails, a traversal leaving where another arrives follows
it**, so the two are not `Back`. -/
theorem DartCycle.not_back_of_follow {δ ν : Type} {tl hd : δ → ν} {Back : δ → δ → Prop}
    {p : List δ} (h : DartCycle tl hd Back p) (htl : (p.map tl).Nodup) {y z : δ} (hy : y ∈ p)
    (hz : z ∈ p) (e : hd y = tl z) : ¬ Back y z := by
  obtain ⟨hne, hc, hcl, hf⟩ := h
  have hsucc : ∃ z' ∈ p, tl z' = hd y ∧ ¬ Back y z' := by
    by_cases hyd : y ∈ p.dropLast
    · exact DartChain.succ_back hc y hyd
    · have hyl : y = p.getLast hne := by
        rw [← List.dropLast_concat_getLast hne] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact absurd hy hyd
        · simpa using hy
      subst hyl
      exact ⟨_, List.head_mem hne, hcl.symm, hf⟩
  obtain ⟨z', hz', e', hb⟩ := hsucc
  rwa [eq_of_mem_map_nodup htl hz hz' (e.symm.trans e'.symm)]

theorem DartChain.map_head {δ ν : Type} {tl hd : δ → ν} {Back : δ → δ → Prop} :
    ∀ {p : List δ}, DartChain tl hd Back p → ∀ hp : p ≠ [],
      p.map hd = (p.map tl).tail ++ [hd (p.getLast hp)]
  | [], _, hp => absurd rfl hp
  | [_], _, _ => rfl
  | d :: d' :: ds, .cons chain _ rest, _ => by
      have ih := DartChain.map_head rest (List.cons_ne_nil _ _)
      rw [List.map_cons, ih, List.getLast_cons (List.cons_ne_nil _ _), ← chain]
      rfl

/-- **The heads of a cycle are distinct**: they are its tails, rotated by one. -/
theorem IsCycle.heads_nodup {G : LocallyColouredGraph V} {p : List G.Dart} (h : G.IsCycle p) :
    (p.map G.head).Nodup := by
  obtain ⟨hne, ⟨hc, -⟩, htl, hcl⟩ := h
  rw [DartChain.map_head hc hne, hcl]
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.map_cons, List.tail_cons, List.head_cons]
  exact (List.perm_append_singleton _ _).nodup_iff.2 htl

theorem IsCycle.dartCycle {G : LocallyColouredGraph V} {p : List G.Dart} (h : G.IsCycle p) :
    DartCycle G.tail G.head (fun _ _ => False) p := by
  obtain ⟨hne, ⟨hc, -⟩, -, hcl⟩ := h
  exact ⟨hne, hc, hcl, id⟩

theorem DartChain.cons_of_head {δ ν : Type} {tl hd : δ → ν} {x : δ} {Q : List δ} (hQ : Q ≠ [])
    (hc : DartChain tl hd (fun _ _ => False) Q) (h : tl (Q.head hQ) = hd x) :
    DartChain tl hd (fun _ _ => False) (x :: Q) := by
  obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hQ
  exact .cons h id hc

/-- The renaming of a traversal list: the traversals of mapped edges, in order. -/
def collapseList {G : LocallyColouredGraph V} {H : LocallyColouredGraph W}
    (φ : Fin G.length → Option (Fin H.length)) (p : List G.Dart) : List H.Dart :=
  p.filterMap fun d => (φ d.1).map fun j => (j, d.2)

theorem collapse_chain {G : LocallyColouredGraph V} {H : LocallyColouredGraph W} (f : V → W)
    (φ : Fin G.length → Option (Fin H.length)) :
    ∀ (p : List G.Dart),
      (∀ d ∈ p, φ d.1 = none → f (G.tail d) = f (G.head d)) →
      (∀ d ∈ p, ∀ j, φ d.1 = some j → H.tail (j, d.2) = f (G.tail d) ∧
        H.head (j, d.2) = f (G.head d)) →
      DartChain G.tail G.head (fun _ _ => False) p → ∀ hp : p ≠ [],
      DartChain H.tail H.head (fun _ _ => False) (collapseList φ p) ∧
        (∀ hq : collapseList φ p ≠ [],
          H.tail ((collapseList φ p).head hq) = f (G.tail (p.head hp)) ∧
            H.head ((collapseList φ p).getLast hq) = f (G.head (p.getLast hp))) ∧
        (collapseList φ p = [] → f (G.tail (p.head hp)) = f (G.head (p.getLast hp)))
  | [], _, _, _, hp => absurd rfl hp
  | [d], hstay, hmap, _, _ => by
      cases hφ : φ d.1 with
      | none =>
          have e : collapseList φ [d] = [] := by simp [collapseList, hφ]
          refine ⟨e ▸ .nil, fun hq => absurd e hq, fun _ => hstay d List.mem_cons_self hφ⟩
      | some j =>
          have e : collapseList φ [d] = [(j, d.2)] := by simp [collapseList, hφ]
          obtain ⟨h₁, h₂⟩ := hmap d List.mem_cons_self j hφ
          refine ⟨e ▸ .single _, fun hq => ?_, fun h => absurd (e ▸ h) (List.cons_ne_nil _ _)⟩
          simp only [e, List.head_cons, List.getLast_singleton]
          exact ⟨h₁, h₂⟩
  | d :: d' :: ds, hstay, hmap, .cons chain _ rest, _ => by
      obtain ⟨ihc, ihe, ihn⟩ := collapse_chain f φ (d' :: ds)
        (fun x hx => hstay x (List.mem_cons_of_mem _ hx))
        (fun x hx => hmap x (List.mem_cons_of_mem _ hx)) rest (List.cons_ne_nil _ _)
      have e₀ : collapseList φ (d :: d' :: ds) =
          ((φ d.1).map fun j => (j, d.2)).toList ++ collapseList φ (d' :: ds) := by
        simp only [collapseList, List.filterMap_cons]
        cases φ d.1 <;> rfl
      have hlast : (d :: d' :: ds).getLast (List.cons_ne_nil _ _) =
          (d' :: ds).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
      cases hφ : φ d.1 with
      | none =>
          have e : collapseList φ (d :: d' :: ds) = collapseList φ (d' :: ds) := by
            rw [e₀, hφ]
            rfl
          have hs : f (G.tail d) = f (G.tail d') := by
            rw [hstay d List.mem_cons_self hφ, chain]
          rw [e]
          refine ⟨ihc, fun hq => ?_, fun hq => ?_⟩
          · obtain ⟨h₁, h₂⟩ := ihe hq
            exact ⟨h₁.trans hs.symm, by rw [h₂, hlast]⟩
          · have h₃ := ihn hq
            simp only [List.head_cons] at h₃
            rw [List.head_cons, hs, h₃, hlast]
      | some j =>
          obtain ⟨h₁, h₂⟩ := hmap d List.mem_cons_self j hφ
          have e : collapseList φ (d :: d' :: ds) = (j, d.2) :: collapseList φ (d' :: ds) := by
            rw [e₀, hφ]
            rfl
          rw [e]
          by_cases hq : collapseList φ (d' :: ds) = []
          · rw [hq]
            refine ⟨.single _, fun _ => ⟨h₁, ?_⟩, fun h => absurd h (List.cons_ne_nil _ _)⟩
            simp only [List.getLast_singleton]
            have h₃ := ihn hq
            simp only [List.head_cons] at h₃
            rw [h₂, ← chain, h₃, hlast]
          · have hhead := (ihe hq).1
            have hlastq := (ihe hq).2
            simp only [List.head_cons] at hhead
            refine ⟨DartChain.cons_of_head hq ihc (by rw [hhead, chain, h₂]), fun _ => ⟨?_, ?_⟩,
              fun h => absurd h (List.cons_ne_nil _ _)⟩
            · simp only [List.head_cons]
              exact h₁
            · rw [List.getLast_cons hq, hlast]
              exact hlastq

theorem nodup_collapse {G : LocallyColouredGraph V} {H : LocallyColouredGraph W}
    (φ : Fin G.length → Option (Fin H.length)) {p : List G.Dart} (hnd : (p.map Prod.fst).Nodup)
    (hinj : ∀ d ∈ p, ∀ d' ∈ p, ∀ j, φ d.1 = some j → φ d'.1 = some j → d.1 = d'.1) :
    ((collapseList φ p).map Prod.fst).Nodup := by
  induction p with
  | nil => simp [collapseList]
  | cons d p ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih' := ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy))
      cases hφ : φ d.1 with
      | none => simpa [collapseList, hφ] using ih'
      | some j =>
          simp only [collapseList, List.filterMap_cons, hφ, Option.map_some, List.map_cons,
            List.nodup_cons] at ih' ⊢
          refine ⟨fun hj => ?_, ih'⟩
          obtain ⟨y, hy, hyj⟩ := List.mem_map.1 hj
          obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 hy
          rcases hφx : φ x.1 with _ | i
          · simp [hφx] at hxy
          · simp only [hφx, Option.map_some, Option.some.injEq] at hxy
            subst hxy
            simp only at hyj
            subst hyj
            exact hnd.1 (hinj d List.mem_cons_self x (List.mem_cons_of_mem _ hx) _ hφ hφx ▸
              List.mem_map_of_mem hx)

/-- **Collapsing a closed trail**: when every traversal of a closed trail either stays put
after renaming its ends, or becomes a traversal of `H`, injectively, and some traversal becomes
one, `H` has a cycle. -/
theorem exists_isCycle_of_collapse {G : LocallyColouredGraph V} {H : LocallyColouredGraph W}
    (f : V → W)
    (φ : Fin G.length → Option (Fin H.length)) {p : List G.Dart} (hp : p ≠ []) (ht : G.Trail p)
    (hc : G.head (p.getLast hp) = G.tail (p.head hp))
    (hstay : ∀ d ∈ p, φ d.1 = none → f (G.tail d) = f (G.head d))
    (hmap : ∀ d ∈ p, ∀ j, φ d.1 = some j →
      H.tail (j, d.2) = f (G.tail d) ∧ H.head (j, d.2) = f (G.head d))
    (hinj : ∀ d ∈ p, ∀ d' ∈ p, ∀ j, φ d.1 = some j → φ d'.1 = some j → d.1 = d'.1)
    (hq : collapseList φ p ≠ []) : ∃ r, H.IsCycle r := by
  obtain ⟨hchain, hend, -⟩ := collapse_chain f φ p hstay hmap ht.1 hp
  obtain ⟨h₁, h₂⟩ := hend hq
  refine LocallyColouredGraph.exists_isCycle_of_closed hq ⟨hchain, nodup_collapse φ ht.2 hinj⟩ ?_
  rw [h₁, h₂, hc]

end Cycles

/-! ## The component of every occurrence -/

/-- **The component of every occurrence** of `C` at `w`, in preorder: `comps` at every node as
well as at every leaf. -/
def allComps (σ : Switching) : Formula → Addr → Addr → List (Addr × Addr)
  | .atom _, w, top | .negAtom _, w, top => [(w, top)]
  | .tensor a b, w, top =>
      (w, top) :: (allComps σ a (w.child .l) top ++ allComps σ b (w.child .r) top)
  | .par a b, w, top =>
      (w, top) :: (match σ w with
        | .l => allComps σ a (w.child .l) top ++ allComps σ b (w.child .r) (w.child .r)
        | .r => allComps σ a (w.child .l) (w.child .l) ++ allComps σ b (w.child .r) top)

/-- The component of the occurrence at `x`. -/
def Plc.compAt (Θ : Plc) (σ : Switching) (x : Addr) : Addr :=
  ((Θ.flatMap fun c => allComps σ c.1 c.2 c.2).lookup x).getD x

theorem allComps_fst (σ : Switching) : ∀ (C : Formula) (w top : Addr),
    (allComps σ C w top).map Prod.fst = (occs C w).map Prod.snd
  | .atom _, _, _ | .negAtom _, _, _ => rfl
  | .tensor a b, w, top => by simp [allComps, occs, allComps_fst σ a, allComps_fst σ b]
  | .par a b, w, top => by
      cases hσ : σ w <;> simp [allComps, occs, hσ, allComps_fst σ a, allComps_fst σ b]

theorem self_mem_allComps (σ : Switching) (C : Formula) (w top : Addr) :
    (w, top) ∈ allComps σ C w top := by
  cases C <;> simp [allComps]

theorem comps_sub_allComps (σ : Switching) : ∀ (C : Formula) (w top : Addr),
    ∀ p ∈ comps σ C w top, p ∈ allComps σ C w top
  | .atom _, _, _, p, hp | .negAtom _, _, _, p, hp => by simpa [comps, allComps] using hp
  | .tensor a b, w, top, p, hp => by
      simp only [comps, List.mem_append] at hp
      simp only [allComps, List.mem_cons, List.mem_append]
      rcases hp with hp | hp
      · exact .inr (.inl (comps_sub_allComps σ a _ top p hp))
      · exact .inr (.inr (comps_sub_allComps σ b _ top p hp))
  | .par a b, w, top, p, hp => by
      cases hσ : σ w <;> simp only [comps, hσ, List.mem_append] at hp <;>
        simp only [allComps, hσ, List.mem_cons, List.mem_append]
      · rcases hp with hp | hp
        · exact .inr (.inl (comps_sub_allComps σ a _ _ p hp))
        · exact .inr (.inr (comps_sub_allComps σ b _ _ p hp))
      · rcases hp with hp | hp
        · exact .inr (.inl (comps_sub_allComps σ a _ _ p hp))
        · exact .inr (.inr (comps_sub_allComps σ b _ _ p hp))

/-- A premise is kept under `σ`: its connective is a ⊗, or `σ` keeps its side. -/
def Kid.Kept (σ : Switching) (k : Kid) : Prop := k.ten = true ∨ σ k.w = k.s

/-- **A kept premise is in its connective's component.** -/
theorem allComps_kept (σ : Switching) : ∀ (C : Formula) (w top : Addr), ∀ k ∈ kids C w,
    k.Kept σ → ∃ r, (k.u, r) ∈ allComps σ C w top ∧ (k.w, r) ∈ allComps σ C w top
  | .atom _, _, _, k, hk, _ | .negAtom _, _, _, k, hk, _ => by simp [kids] at hk
  | .tensor a b, w, top, k, hk, hkept => by
      simp only [kids, List.mem_cons, List.mem_append] at hk
      simp only [allComps, List.mem_cons, List.mem_append]
      rcases hk with rfl | rfl | hk | hk
      · exact ⟨top, .inr (.inl (self_mem_allComps σ a _ top)), .inl rfl⟩
      · exact ⟨top, .inr (.inr (self_mem_allComps σ b _ top)), .inl rfl⟩
      · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ a _ top k hk hkept
        exact ⟨r, .inr (.inl h₁), .inr (.inl h₂)⟩
      · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ b _ top k hk hkept
        exact ⟨r, .inr (.inr h₁), .inr (.inr h₂)⟩
  | .par a b, w, top, k, hk, hkept => by
      simp only [kids, List.mem_cons, List.mem_append] at hk
      cases hσ : σ w <;> simp only [allComps, hσ, List.mem_cons, List.mem_append]
      · rcases hk with rfl | rfl | hk | hk
        · exact ⟨top, .inr (.inl (self_mem_allComps σ a _ top)), .inl rfl⟩
        · rcases hkept with h | h
          · simp at h
          · simp [hσ] at h
        · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ a _ top k hk hkept
          exact ⟨r, .inr (.inl h₁), .inr (.inl h₂)⟩
        · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ b _ _ k hk hkept
          exact ⟨r, .inr (.inr h₁), .inr (.inr h₂)⟩
      · rcases hk with rfl | rfl | hk | hk
        · rcases hkept with h | h
          · simp at h
          · simp [hσ] at h
        · exact ⟨top, .inr (.inr (self_mem_allComps σ b _ top)), .inl rfl⟩
        · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ a _ _ k hk hkept
          exact ⟨r, .inr (.inl h₁), .inr (.inl h₂)⟩
        · obtain ⟨r, h₁, h₂⟩ := allComps_kept σ b _ top k hk hkept
          exact ⟨r, .inr (.inr h₁), .inr (.inr h₂)⟩

theorem Plc.compAt_eq {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {c : Formula × Addr} (hc : c ∈ Θ)
    {p : Addr × Addr} (hp : p ∈ allComps σ c.1 c.2 c.2) : Θ.compAt σ p.1 = p.2 := by
  unfold Plc.compAt
  have hnd : ((Θ.flatMap fun c => allComps σ c.1 c.2 c.2).map Prod.fst).Nodup := by
    have h := hA.occs_nodup
    simp only [Plc.occs, List.map_flatMap] at h
    simpa only [List.map_flatMap, allComps_fst] using h
  rw [lookup_eq_of_mem hnd (List.mem_flatMap.2 ⟨c, hc, hp⟩)]
  rfl

/-- At a leaf, the component of the occurrence is the component of the leaf. -/
theorem Plc.compAt_leaf {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {u : Addr}
    (hu : u ∈ Θ.leaves.map Prod.snd) : Θ.compAt σ u = Θ.compOf σ u := by
  obtain ⟨c, hc, q, hq, rfl⟩ := Plc.exists_comps σ hu
  rw [Plc.compOf_eq hA σ hc hq, Plc.compAt_eq hA σ hc (comps_sub_allComps σ _ _ _ q hq)]

/-- A kept premise's component is its connective's. -/
theorem Plc.compAt_kept {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {k : Kid} (hk : k ∈ Θ.kids)
    (hkept : k.Kept σ) : Θ.compAt σ k.u = Θ.compAt σ k.w := by
  obtain ⟨c, hc, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨r, h₁, h₂⟩ := allComps_kept σ c.1 c.2 c.2 k hk hkept
  rw [Plc.compAt_eq hA σ hc h₁, Plc.compAt_eq hA σ hc h₂]

/-! ## No cusp-free cycle -/

theorem exists_max {α : Type} (g : α → Nat) :
    ∀ (l : List α), l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, g b ≤ g a
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun b hb => by
      rw [List.mem_singleton.1 hb]
      exact Nat.le_refl _⟩
  | a :: b :: l, _ => by
      obtain ⟨m, hm, hmax⟩ := exists_max g (b :: l) (List.cons_ne_nil _ _)
      by_cases h : g a ≤ g m
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with hc | hc
        · rw [hc]
          exact h
        · exact hmax c hc
      · refine ⟨a, List.mem_cons_self, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with hc | hc
        · rw [hc]
          exact Nat.le_refl _
        · exact Nat.le_trans (hmax c hc) (by omega)

/-- The position of a leaf among the cells' addresses. -/
def leafIdx (cells : List (PCell S)) (u : Addr) : Option (Fin (cellAddrs cells).length) :=
  if h : ((cellAddrs cells).map Prod.snd).idxOf u < (cellAddrs cells).length then
    some ⟨_, h⟩
  else none

theorem leafIdx_spec {cells : List (PCell S)} {u : Addr} {j : Fin (cellAddrs cells).length}
    (h : leafIdx cells u = some j) : ((cellAddrs cells)[j.val]'j.isLt).2 = u := by
  unfold leafIdx at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    have hl : ((cellAddrs cells).map Prod.snd).idxOf u <
        ((cellAddrs cells).map Prod.snd).length := by simpa using hlt
    have := List.getElem_idxOf hl
    rw [List.getElem_map] at this
    exact this
  · simp at h

theorem leafIdx_isSome {cells : List (PCell S)} {u : Addr}
    (hu : u ∈ (cellAddrs cells).map Prod.snd) : ∃ j, leafIdx cells u = some j := by
  unfold leafIdx
  have hlt : ((cellAddrs cells).map Prod.snd).idxOf u < (cellAddrs cells).length := by
    simpa using List.idxOf_lt_length_iff.2 hu
  exact ⟨⟨_, hlt⟩, by simp [hlt]⟩

theorem incidence_length (Θ : Plc) (cells : List (PCell S)) (σ : Switching) :
    (incidence Θ cells σ).length = (cellAddrs cells).length := by
  rw [incidence_eq, List.length_map]

theorem incidence_getElem {Θ : Plc} {cells : List (PCell S)} {σ : Switching} (i : Nat)
    (h : i < (incidence Θ cells σ).length) :
    (incidence Θ cells σ)[i] =
      incEdge Θ σ ((cellAddrs cells)[i]'(by rwa [incidence_length] at h)) := by
  rw [List.getElem_of_eq (incidence_eq Θ cells σ), List.getElem_map]

/-- **The coloured graph of a correct net has no cusp-free cycle.**
- A cusp-free cycle never uses both premises of a ⅋, since they have one colour there; so it
  lies in the switching graph of the switching `σ` that keeps the premises it uses.
- Collapsing each switched component to a point turns its leaf edges, which are distinct, into a
  closed trail of `incidence σ`.
- The cycle has a leaf edge: at its deepest node it would otherwise use the node's down edge
  twice.
- So `incidence σ` has a cycle, against correctness. -/
theorem noCuspFreeCycle {Θ : Plc} (hA : Θ.Apart) (N : CNet S Θ) (hN : N.Correct) :
    (cgraph Θ N.cells).NoCuspFreeCycle := by
  classical
  intro p hp
  obtain ⟨hcyc, hdc⟩ := hp
  have hcov : Covers Θ N.cells := ⟨N.length_eq, N.cover⟩
  have hhd := IsCycle.heads_nodup hcyc
  have hdc' := IsCycle.dartCycle hcyc
  obtain ⟨hne, htrail, htl, hcl⟩ := hcyc
  have hfst := htrail.2
  -- the switching keeping, at each ⅋, the premise that the cycle uses
  let σ : Switching := fun x =>
    if ∃ d ∈ p, (kidAt d.1).w = x ∧ (kidAt d.1).s = .r then .r else .l
  -- each traversal touches its premise's connective
  have hend : ∀ d ∈ p, (d.2 = true ∧ (cgraph Θ N.cells).tail d = .inr (kidAt d.1).w) ∨
      (d.2 = false ∧ (cgraph Θ N.cells).head d = .inr (kidAt d.1).w) := by
    intro d _
    cases hd : d.2
    · exact .inr ⟨rfl, by rw [cgraph_head, hd]; rfl⟩
    · exact .inl ⟨rfl, by rw [cgraph_tail, hd]; rfl⟩
  have hkept : ∀ d ∈ p, (kidAt d.1).Kept σ := by
    intro d hd
    rcases hten : (kidAt d.1).ten with _ | _
    · right
      rcases hs : (kidAt d.1).s with _ | _
      · -- a left premise of a ⅋: the cycle does not use the right one too
        show (if ∃ d' ∈ p, (kidAt d'.1).w = (kidAt d.1).w ∧ (kidAt d'.1).s = .r then Side.r
          else .l) = .l
        by_cases hex : ∃ d' ∈ p, (kidAt d'.1).w = (kidAt d.1).w ∧ (kidAt d'.1).s = .r
        · exfalso
          obtain ⟨d', hd', hw', hs'⟩ := hex
          have hten' : (kidAt d'.1).ten = false := by
            obtain ⟨-, a, b, h₁, -⟩ := Plc.kids_spec (kidAt_mem d.1)
            obtain ⟨-, a', b', h₂, -⟩ := Plc.kids_spec (kidAt_mem d'.1)
            rw [hw'] at h₂
            have e := congrArg Prod.fst (hA.occ_eq h₁ h₂ rfl)
            simp only at e
            rw [hten] at e
            cases h : (kidAt d'.1).ten
            · rfl
            · rw [h] at e
              simp [bin] at e
          have hne₁ : d.1 ≠ d'.1 := fun e => by
            have := congrArg (fun i => (kidAt i).s) e
            simp only [hs, hs'] at this
            exact absurd this (by decide)
          have hcol : (kidAt d.1).colour = 0 := by simp [Kid.colour, hten]
          have hcol' : (kidAt d'.1).colour = 0 := by simp [Kid.colour, hten']
          rcases hend d hd with ⟨h₁, t₁⟩ | ⟨h₁, t₁⟩ <;> rcases hend d' hd' with ⟨h₂, t₂⟩ | ⟨h₂, t₂⟩
          · rw [hw'] at t₂
            exact hne₁ (congrArg Prod.fst (eq_of_mem_map_nodup htl hd hd' (t₁.trans t₂.symm)))
          · rw [hw'] at t₂
            refine DartCycle.not_back_of_follow hdc htl hd' hd (t₂.trans t₁.symm) ⟨Ne.symm hne₁, ?_⟩
            rw [cgraph_headColour, cgraph_tailColour, h₁, h₂]
            simp [hcol, hcol']
          · rw [hw'] at t₂
            refine DartCycle.not_back_of_follow hdc htl hd hd' (t₁.trans t₂.symm) ⟨hne₁, ?_⟩
            rw [cgraph_headColour, cgraph_tailColour, h₁, h₂]
            simp [hcol, hcol']
          · rw [hw'] at t₂
            exact hne₁ (congrArg Prod.fst (eq_of_mem_map_nodup hhd hd hd' (t₁.trans t₂.symm)))
        simp only [hex, ↓reduceIte]
      · show (if ∃ d' ∈ p, (kidAt d'.1).w = (kidAt d.1).w ∧ (kidAt d'.1).s = .r then Side.r
          else .l) = .r
        have hex : ∃ d' ∈ p, (kidAt d'.1).w = (kidAt d.1).w ∧ (kidAt d'.1).s = .r :=
          ⟨d, hd, rfl, hs⟩
        simp only [hex, ↓reduceIte]
    · exact .inl hten
  -- the ends of a traversal of a premise that is no literal
  have hconn : ∀ d : (cgraph Θ N.cells).Dart, ¬ IsLit (kidAt d.1).D →
      (cgraph Θ N.cells).tail d = .inr (if d.2 then (kidAt d.1).w else (kidAt d.1).u) ∧
        (cgraph Θ N.cells).head d = .inr (if d.2 then (kidAt d.1).u else (kidAt d.1).w) := by
    intro d hl
    rw [cgraph_tail, cgraph_head, vtx_of_not_isLit _ hl]
    cases d.2 <;> simp
  -- the cycle has a traversal of a literal premise
  have hlit : ∃ d ∈ p, IsLit (kidAt d.1).D := by
    refine Classical.byContradiction fun hno => ?_
    have hno' : ∀ d ∈ p, ¬ IsLit (kidAt d.1).D := fun d hd hl => hno ⟨d, hd, hl⟩
    let g : (cgraph Θ N.cells).Dart → Nat := fun d =>
      (if d.2 then (kidAt d.1).w else (kidAt d.1).u).2.length
    obtain ⟨m, hm, hmax⟩ := exists_max g p hne
    obtain ⟨⟨y, hy, hyh, -⟩, ⟨z, hz, hzt⟩⟩ := DartCycle.pred_succ hdc' hm
    obtain ⟨tm, hm'⟩ := hconn m (hno' m hm)
    obtain ⟨tz, -⟩ := hconn z (hno' z hz)
    obtain ⟨-, hy'⟩ := hconn y (hno' y hy)
    have hmy := hmax y hy
    have hmz := hmax z hz
    simp only [g] at hmy hmz
    cases hm₂ : m.2
    · -- `m` goes down from `u`; its predecessor comes from below `u`, or down the same edge
      rw [tm, hy'] at hyh
      simp only [hm₂, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hyh hmy
      cases hy₂ : y.2
      · simp only [hy₂, Bool.false_eq_true, ↓reduceIte] at hyh hmy
        rw [Kid.u, hyh] at hmy
        simp [Addr.child] at hmy
        omega
      · simp only [hy₂, ↓reduceIte] at hyh
        have e := kidAt_inj hA hyh
        have := eq_of_mem_map_nodup hfst hy hm e
        rw [this, hm₂] at hy₂
        exact absurd hy₂ (by decide)
    · -- `m` goes up from `w`; its successor leaves from `u`, above `w`
      rw [hm', tz] at hzt
      simp only [hm₂, ↓reduceIte, Sum.inr.injEq] at hzt hmz
      rw [hzt] at hmz
      simp [Kid.u, Addr.child] at hmz
      omega
  -- collapse onto `incidence σ`
  have hlen := incidence_length Θ N.cells σ
  let φ : Fin (cgraph Θ N.cells).length → Option (Fin (incidence Θ N.cells σ).length) :=
    fun i => if IsLit (kidAt i).D then (leafIdx N.cells (kidAt i).u).map (Fin.cast hlen.symm)
      else none
  let f : Addr ⊕ Addr → Addr ⊕ Addr := Sum.map id (Θ.compAt σ)
  have hcell : ∀ d : (cgraph Θ N.cells).Dart, IsLit (kidAt d.1).D →
      (kidAt d.1).u ∈ (cellAddrs N.cells).map Prod.snd := by
    intro d hl
    obtain ⟨c, hc, hu⟩ := kid_leaf_cell hcov (kidAt_mem d.1) hl
    exact List.mem_map.2 ⟨(c.name, (kidAt d.1).u), mem_cellAddrs.2 ⟨c, hc, rfl, hu⟩, rfl⟩
  have hφ : ∀ d : (cgraph Θ N.cells).Dart, ∀ j, φ d.1 = some j →
      IsLit (kidAt d.1).D ∧
        ∃ j₀, leafIdx N.cells (kidAt d.1).u = some j₀ ∧ j = Fin.cast hlen.symm j₀ := by
    intro d j h
    simp only [φ] at h
    split at h
    · rename_i hl
      obtain ⟨j₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hl, j₀, h₀, rfl⟩
    · simp at h
  refine hN σ _ (exists_isCycle_of_collapse f φ hne htrail hcl ?_ ?_ ?_ ?_).choose_spec
  · -- a traversal of a premise that is no literal stays in its component
    intro d hd h
    have hl : ¬ IsLit (kidAt d.1).D := fun hl => by
      obtain ⟨j₀, h₀⟩ := leafIdx_isSome (hcell d hl)
      simp [φ, hl, h₀] at h
    obtain ⟨ht, hh⟩ := hconn d hl
    rw [ht, hh]
    have e := Plc.compAt_kept hA σ (kidAt_mem d.1) (hkept d hd)
    cases d.2 <;> simp [f, e]
  · -- a traversal of a literal premise becomes its leaf's incidence edge
    intro d hd j h
    obtain ⟨hl, j₀, h₀, rfl⟩ := hφ d j h
    have hspec := leafIdx_spec h₀
    obtain ⟨c, hc, hname, hu⟩ := mem_cellAddrs.1 (List.getElem_mem (l := cellAddrs N.cells) j₀.isLt)
    rw [hspec] at hu
    have hhold := holder_eq (hcov.addrs_nodup hA) hc hu
    have hleafu : (kidAt d.1).u ∈ Θ.leaves.map Prod.snd :=
      hcov.mem_leaf hc hu
    have ecomp : Θ.compAt σ (kidAt d.1).w = Θ.compOf σ (kidAt d.1).u := by
      rw [← Plc.compAt_kept hA σ (kidAt_mem d.1) (hkept d hd), Plc.compAt_leaf hA σ hleafu]
    have hEa : (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].a = .inl c.name := by
      rw [incidence_getElem]
      simp only [incEdge, Fin.val_cast]
      rw [← hname]
    have hEb : (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].b =
        .inr (Θ.compOf σ (kidAt d.1).u) := by
      rw [incidence_getElem]
      simp only [incEdge, Fin.val_cast]
      rw [hspec]
    have hvtx : vtx N.cells (kidAt d.1).D (kidAt d.1).u = .inl c.name := by
      rw [vtx_of_isLit _ hl, hhold]
    constructor
    · show (if d.2 then (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].b
        else (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].a) = _
      rw [cgraph_tail, hEa, hEb, hvtx]
      cases d.2 <;> simp [f, ecomp]
    · show (if d.2 then (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].a
        else (incidence Θ N.cells σ)[(Fin.cast hlen.symm j₀ : Fin _).val].b) = _
      rw [cgraph_head, hEa, hEb, hvtx]
      cases d.2 <;> simp [f, ecomp]
  · intro d hd d' hd' j h h'
    obtain ⟨-, j₀, h₀, rfl⟩ := hφ d j h
    obtain ⟨-, j₁, h₁, e⟩ := hφ d' _ h'
    have e₀ : j₀ = j₁ := Fin.ext (by simpa using congrArg Fin.val e)
    subst e₀
    exact kidAt_inj hA ((leafIdx_spec h₀).symm.trans (leafIdx_spec h₁))
  · obtain ⟨d, hd, hl⟩ := hlit
    obtain ⟨j₀, h₀⟩ := leafIdx_isSome (hcell d hl)
    intro hq
    have : (Fin.cast hlen.symm j₀, d.2) ∈ collapseList φ p :=
      List.mem_filterMap.2 ⟨d, hd, by simp [φ, hl, h₀]⟩
    rw [hq] at this
    exact List.not_mem_nil this

/-- **A correct net with no root ⅋ and some root ⊗ has a splitting root ⊗.** -/
theorem exists_splitting_tensor (hY : Principle) {Θ : Plc} (hA : Θ.Apart) (N : CNet S Θ)
    (hN : N.Correct) (hpar : ∀ e ∈ Θ, ∀ a b, e.1 ≠ .par a b)
    (htens : ∃ e ∈ Θ, ∃ a b, e.1 = .tensor a b) :
    ∃ A B w, (Formula.tensor A B, w) ∈ Θ ∧ (cgraph Θ N.cells).SplitsAt (.inr w) :=
  exists_splitting_tensor_of hY hA N (noCuspFreeCycle hA N hN) hpar htens

end TranscendentalSyntax.MLL.CellNets
