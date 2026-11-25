import TranscendentalSyntax.CellDerivationPermutation
import TranscendentalSyntax.CellNetColouring

/-!
# Cell nets: removing a root ⅋, and splitting at a root ⊗

Supporting lemmas for `CellSequentialisation`.

- **Removing a root ⅋** (`CNet.unpar`): a net on `(A ⅋ B, w) :: Θ` is a net on
  `(A, w·l) :: (B, w·r) :: Θ`, with the same cells.
  - For every switching σ, the premise placement's incidence multigraph is the conclusion's, with
    the component `w` renamed `w·(σ w)`, its kept premise.
  - The renaming is injective on vertices, so a correct, connected net stays correct and connected
    (`CNet.unpar_correct_connected`).
- **Splitting at a root ⊗** (`split_tensor`). When the coloured graph splits at a root ⊗, its
  cells and other formulas fall into two sides: what the left premise's vertex reaches in the
  coloured graph without visiting the ⊗, and the rest.
  - A leaf's cell reaches every occurrence above it (`reachAvoid_up`). So each premise's leaves,
    each other formula's leaves, and each switched component's leaves other than the ⊗'s own lie
    on one side.
  - For every switching the incidence multigraph is a tree. Its edges on each side form a tree,
    since the two sides share only the ⊗'s component (`LocallyColouredGraph.IsTree.filter`).
  - Renaming that component to the premise's address gives the incidence multigraph of the
    premise's net.

**Its place.** A supporting module (role S): the two decomposition steps of the sequentialisation
of cell nets. Connectedness, the no-MIX condition, enters here (#58, C3; promotion package 5).

**Changes from the research proofs.** The research module
`TranscendentalSyntax/CellNetSplitting.lean` of branch `research/c3-cell-nets` at 59f08f1, whole,
unchanged but for the names of package 5's earlier PRs.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

theorem topRename_topRename {t x r : Addr} (h : r ≠ t) :
    topRename x t (topRename t x r) = r := by
  unfold topRename
  by_cases hr : r = x
  · simp [hr]
  · simp [hr, h]

theorem topRename_ne_self {t x r : Addr} (h : t ≠ x) : topRename t x r ≠ x := by
  unfold topRename
  by_cases hr : r = x
  · simp [hr, h]
  · simp [hr]

/-- An incidence multigraph of a placement with leaves has an edge. -/
theorem incidence_ne_nil {Θ : Plc} {cells : List (PCell S)} (hcov : Covers Θ cells)
    (hne : Θ.leaves ≠ []) (σ : Switching) : incidence Θ cells σ ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, hp, -⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hx)
  rw [incidence_eq]
  exact List.ne_nil_of_mem (List.mem_map_of_mem hp)

theorem CNet.isTree {Θ : Plc} (N : CNet S Θ) (hN : N.Correct) (hC : N.Connected)
    (hne : Θ.leaves ≠ []) (σ : Switching) : (incidence Θ N.cells σ).IsTree :=
  ⟨incidence_ne_nil N.covers hne σ, hN σ, hC σ⟩

theorem leaves_par (A B : Formula) (w : Addr) (Θ : Plc) :
    Plc.leaves ((Formula.par A B, w) :: Θ) =
      Plc.leaves ((A, w.child .l) :: (B, w.child .r) :: Θ) := by
  simp [Plc.leaves_cons, litLeaves, List.append_assoc]

/-- **A net on a placement with a root ⅋, read on its premises**: the same cells. -/
def CNet.unpar {A B : Formula} {w : Addr} {Θ : Plc} (N : CNet S ((.par A B, w) :: Θ)) :
    CNet S ((A, w.child .l) :: (B, w.child .r) :: Θ) :=
  ⟨N.cells, N.length_eq, leaves_par A B w Θ ▸ N.cover⟩

@[simp] theorem CNet.unpar_cells {A B : Formula} {w : Addr} {Θ : Plc}
    (N : CNet S ((.par A B, w) :: Θ)) : N.unpar.cells = N.cells := rfl

/-- **Removing a root ⅋ keeps a net correct and connected.** -/
theorem CNet.unpar_correct_connected {A B : Formula} {w : Addr} {Θ : Plc}
    (hA : Plc.Apart ((Formula.par A B, w) :: Θ)) (N : CNet S ((.par A B, w) :: Θ))
    (hN : N.Correct) (hC : N.Connected) : N.unpar.Correct ∧ N.unpar.Connected := by
  have hA' : Plc.Apart ((A, w.child .l) :: (B, w.child .r) :: Θ) := hA.children
  have hcov' : Covers ((A, w.child .l) :: (B, w.child .r) :: Θ) N.cells := N.unpar.covers
  have hne : Plc.leaves ((Formula.par A B, w) :: Θ) ≠ [] := by
    rw [Plc.leaves_cons]
    exact fun h => litLeaves_ne_nil _ _ (List.append_eq_nil_iff.1 h).1
  have key : ∀ σ, (incidence ((A, w.child .l) :: (B, w.child .r) :: Θ) N.cells σ).IsTree := by
    intro σ
    have hfree : ∀ c ∈ (A, w.child .l) :: (B, w.child .r) :: Θ, ¬ c.2.Below w := by
      intro c hc
      obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Addr.not_child_below w .l
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Addr.not_child_below w .r
      · exact (hw c hc).2
    rw [incidence_rename (Θ := (Formula.par A B, w) :: Θ) (σ := σ)
      (topRename (w.child (σ w)) w) fun p hp => ?_]
    · refine LocallyColouredGraph.IsTree.map ?_ (N.isTree hN hC hne σ)
      refine renameC_inj fun hx => ?_
      obtain ⟨p, hp, h | h⟩ := mem_incidence_vertices hx
      · exact Sum.inr_ne_inl h
      · have hu := cellAddrs_leaf hcov' hp
        rw [compOf_par_premise hA σ hu] at h
        exact topRename_ne_self (Addr.child_ne w (σ w)).symm (Sum.inr.inj h).symm
    · have hu := cellAddrs_leaf hcov' hp
      rw [compOf_par_premise hA σ hu, topRename_topRename
        (compOf_ne_of_apart hA' σ hu hfree)]
  exact ⟨fun σ => (key σ).2.1, fun σ => (key σ).2.2⟩

/-! ## Walks avoiding a vertex -/

section ReachAvoid

variable {V : Type} {G : LocallyColouredGraph V} {v : V}

theorem reachAvoid_trans {a b c : V} (h₁ : G.ReachAvoid v a b) (h₂ : G.ReachAvoid v b c) :
    G.ReachAvoid v a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step d ht hh _ ih => exact .step d ht hh (ih h₂)

theorem reachAvoid_single (d : G.Dart) (ht : G.tail d ≠ v) (hh : G.head d ≠ v) :
    G.ReachAvoid v (G.tail d) (G.head d) :=
  .step d ht hh (.refl hh)

theorem tail_rev (d : G.Dart) : G.tail (d.1, !d.2) = G.head d := by
  unfold LocallyColouredGraph.tail LocallyColouredGraph.head
  cases d.2 <;> rfl

theorem head_rev (d : G.Dart) : G.head (d.1, !d.2) = G.tail d := by
  unfold LocallyColouredGraph.tail LocallyColouredGraph.head
  cases d.2 <;> rfl

theorem reachAvoid_symm {a b : V} (h : G.ReachAvoid v a b) : G.ReachAvoid v b a := by
  induction h with
  | refl hu => exact .refl hu
  | step d ht hh _ ih =>
      refine reachAvoid_trans ih ?_
      have := reachAvoid_single (G := G) (v := v) (d.1, !d.2) (by rwa [tail_rev])
        (by rwa [head_rev])
      rwa [tail_rev, head_rev] at this

theorem reachAvoid_ne {a b : V} (h : G.ReachAvoid v a b) : a ≠ v := by
  cases h with
  | refl hu => exact hu
  | step d ht _ _ => exact ht

end ReachAvoid

/-! ## Paths up from a leaf -/

/-- A leaf of a formula below an occurrence is a leaf of the occurrence's subformula. -/
theorem mem_litLeaves_of_below : ∀ (C : Formula) (v : Addr), ∀ x ∈ occs C v,
    ∀ y ∈ litLeaves C v, x.2.Below y.2 → y ∈ litLeaves x.1 x.2
  | .atom _, v, x, hx, y, hy, _ | .negAtom _, v, x, hx, y, hy, _ => by
      simp only [occs, List.mem_singleton] at hx
      simp only [litLeaves, List.mem_singleton] at hy
      subst hx
      subst hy
      simp [litLeaves]
  | .tensor a b, v, x, hx, y, hy, hb | .par a b, v, x, hx, y, hy, hb => by
      simp only [occs, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact hy
      · simp only [litLeaves, List.mem_append] at hy
        rcases hy with hy | hy
        · exact mem_litLeaves_of_below a _ x hx y hy hb
        · exfalso
          exact Addr.Side.l_ne_r (Addr.side_eq_of_below
            ((occs_below a _ x hx).trans hb) (litLeaves_below b _ y hy))
      · simp only [litLeaves, List.mem_append] at hy
        rcases hy with hy | hy
        · exfalso
          exact Addr.Side.l_ne_r (Addr.side_eq_of_below
            (litLeaves_below a _ y hy) ((occs_below b _ x hx).trans hb))
        · exact mem_litLeaves_of_below b _ x hx y hy hb

/-- A component's root is its formula's `top`, or an occurrence of the formula. -/
theorem comps_root_occ (σ : Switching) : ∀ (C : Formula) (w top : Addr), ∀ p ∈ comps σ C w top,
    p.2 = top ∨ ∃ D, (D, p.2) ∈ occs C w
  | .atom _, _, _, p, hp | .negAtom _, _, _, p, hp => by
      simp only [comps, List.mem_singleton] at hp
      exact .inl (by rw [hp])
  | .tensor a b, w, top, p, hp => by
      simp only [comps, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases comps_root_occ σ a _ top p hp with h | ⟨D, hD⟩
        · exact .inl h
        · exact .inr ⟨D, by simp [occs, hD]⟩
      · rcases comps_root_occ σ b _ top p hp with h | ⟨D, hD⟩
        · exact .inl h
        · exact .inr ⟨D, by simp [occs, hD]⟩
  | .par a b, w, top, p, hp => by
      cases hσ : σ w <;> simp only [comps, hσ, List.mem_append] at hp
      · rcases hp with hp | hp
        · rcases comps_root_occ σ a _ top p hp with h | ⟨D, hD⟩
          · exact .inl h
          · exact .inr ⟨D, by simp [occs, hD]⟩
        · rcases comps_root_occ σ b _ _ p hp with h | ⟨D, hD⟩
          · exact .inr ⟨b, by simp [occs, h, self_mem_occs]⟩
          · exact .inr ⟨D, by simp [occs, hD]⟩
      · rcases hp with hp | hp
        · rcases comps_root_occ σ a _ _ p hp with h | ⟨D, hD⟩
          · exact .inr ⟨a, by simp [occs, h, self_mem_occs]⟩
          · exact .inr ⟨D, by simp [occs, hD]⟩
        · rcases comps_root_occ σ b _ top p hp with h | ⟨D, hD⟩
          · exact .inl h
          · exact .inr ⟨D, by simp [occs, hD]⟩

/-- **From a leaf's cell up to an occurrence above it**, in the coloured graph, avoiding any
vertex that is neither the cell nor a node between them. -/
theorem reachAvoid_up {Θ : Plc} {cells : List (PCell S)} (z : Addr ⊕ Addr) :
    ∀ (D : Formula) (x : Addr), (D, x) ∈ Θ.occs → ∀ y ∈ litLeaves D x,
      (∀ t, x.Below t → t.Below y.2 → z ≠ .inr t) → z ≠ .inl (holder cells y.2).1 →
        (cgraph Θ cells).ReachAvoid z (.inl (holder cells y.2).1) (vtx cells D x)
  | .atom _, x, _, y, hy, _, hz | .negAtom _, x, _, y, hy, _, hz => by
      simp only [litLeaves, List.mem_singleton] at hy
      subst hy
      exact .refl (Ne.symm hz)
  | .tensor a b, x, hx, y, hy, hzt, hz => by
      have hk := Plc.kids_of_occs (ten := true) (a := a) (b := b) hx
      simp only [litLeaves, List.mem_append] at hy
      rcases hy with hy | hy
      · exact up_step a .l hk.1 hy hzt hz
      · exact up_step b .r hk.2 hy hzt hz
  | .par a b, x, hx, y, hy, hzt, hz => by
      have hk := Plc.kids_of_occs (ten := false) (a := a) (b := b) hx
      simp only [litLeaves, List.mem_append] at hy
      rcases hy with hy | hy
      · exact up_step a .l hk.1 hy hzt hz
      · exact up_step b .r hk.2 hy hzt hz
where
  /-- One step up, from the premise `E` at `x·s` to its connective at `x`. -/
  up_step {x : Addr} {y : Formula × Addr} {ten : Bool} (E : Formula) (s : Side)
      (hk : (⟨E, x, s, ten⟩ : Kid) ∈ Θ.kids) (hy : y ∈ litLeaves E (x.child s))
      (hzt : ∀ t, x.Below t → t.Below y.2 → z ≠ .inr t) (hz : z ≠ .inl (holder cells y.2).1) :
      (cgraph Θ cells).ReachAvoid z (.inl (holder cells y.2).1) (.inr x) := by
    have hocc : (E, x.child s) ∈ Θ.occs := (Plc.kids_spec hk).1
    have ih := reachAvoid_up (cells := cells) z E (x.child s) hocc y hy
      (fun t ht ht' => hzt t ((Addr.below_child x s).trans ht) ht') hz
    obtain ⟨i, hi⟩ := exists_kidAt (cells := cells) hk
    have ht : (cgraph Θ cells).tail (i, false) = vtx cells E (x.child s) := by
      rw [cgraph_tail, hi]
      rfl
    have hh : (cgraph Θ cells).head (i, false) = .inr x := by
      rw [cgraph_head, hi]
      rfl
    refine reachAvoid_trans ih ?_
    rw [← ht, ← hh]
    refine reachAvoid_single _ ?_ ?_
    · rw [ht]
      intro e
      by_cases hE : IsLit E
      · rw [vtx_of_isLit _ hE] at e
        rw [litLeaves_of_isLit hE, List.mem_singleton] at hy
        subst hy
        exact hz e.symm
      · rw [vtx_of_not_isLit _ hE] at e
        exact hzt _ (Addr.below_child x s) (litLeaves_below E _ y hy) e.symm
    · rw [hh]
      intro e
      exact hzt x (Addr.below_refl x)
        ((Addr.below_child x s).trans (litLeaves_below E _ y hy)) e.symm

/-! ## Splitting at a root ⊗ -/

theorem incidence_ne_nil_congr {Θ Θ' : Plc} {cells : List (PCell S)} {σ σ' : Switching}
    (h : incidence Θ cells σ ≠ []) : incidence Θ' cells σ' ≠ [] := by
  intro e
  apply h
  apply List.eq_nil_of_length_eq_zero
  rw [incidence_length, ← incidence_length Θ' cells σ', e, List.length_nil]

theorem filter_flatMap_eq {α β : Type} {l : List α} {f : α → List β} {p : β → Bool}
    {q : α → Bool} (h : ∀ a ∈ l, ∀ x ∈ f a, p x = q a) :
    (l.flatMap f).filter p = (l.filter q).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.filter_append, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        List.filter_cons]
      cases hq : q a
      · rw [List.filter_eq_nil_iff.2 fun x hx => by rw [h a List.mem_cons_self x hx, hq]; simp]
        simp
      · rw [List.filter_eq_self.2 fun x hx => by rw [h a List.mem_cons_self x hx, hq]]
        simp

/-- The incidence multigraph of a selection of cells is a selection of its edges. -/
theorem incidence_filter (Θ : Plc) (cells : List (PCell S)) (σ : Switching)
    (P : Addr ⊕ Addr → Bool) :
    (incidence Θ cells σ).filter (fun e => P e.a) =
      incidence Θ (cells.filter fun c => P (.inl c.name)) σ := by
  unfold incidence
  exact filter_flatMap_eq fun c _ e he => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
    rfl

theorem PCell.mem_leaves_addr {c : PCell S} {x : Formula × Addr} (hx : x ∈ c.leaves) :
    x.2 ∈ c.addrs := (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).2

/-- **A correct, connected net splits at a splitting root ⊗** into a correct, connected net
on each premise. The two sides are what the left premise's vertex reaches without visiting the
⊗, and the rest: a premise's leaves, a formula's leaves, and a switched component's leaves, other
than the ⊗'s own component, each lie on one side. -/
theorem split_tensor {A B : Formula} {w : Addr} {Θ : Plc}
    (hA : Plc.Apart ((Formula.tensor A B, w) :: Θ)) (N : CNet S ((.tensor A B, w) :: Θ))
    (hN : N.Correct) (hC : N.Connected)
    (hs : (cgraph ((.tensor A B, w) :: Θ) N.cells).SplitsAt (.inr w)) :
    ∃ (Θ₁ Θ₂ : Plc) (N₁ : CNet S ((A, w.child .l) :: Θ₁)) (N₂ : CNet S ((B, w.child .r) :: Θ₂)),
      (Θ₁ ++ Θ₂).Perm Θ ∧ (N₁.cells ++ N₂.cells).Perm N.cells ∧
        N₁.Correct ∧ N₁.Connected ∧ N₂.Correct ∧ N₂.Connected := by
  classical
  have hcov : Covers ((Formula.tensor A B, w) :: Θ) N.cells := N.covers
  have hnd := hcov.addrs_nodup hA
  obtain ⟨hw, hΘ⟩ := Plc.apart_cons.1 hA
  -- the two sides
  let side : Addr ⊕ Addr → Prop := fun v =>
    (cgraph ((Formula.tensor A B, w) :: Θ) N.cells).ReachAvoid (.inr w)
      (vtx N.cells A (w.child .l)) v
  let cellOf : Addr → Addr ⊕ Addr := fun u => .inl (holder N.cells u).1
  have hrocc : (bin true A B, w) ∈ Plc.occs ((Formula.tensor A B, w) :: Θ) :=
    Plc.mem_occs.2 ⟨_, List.mem_cons_self, self_mem_occs _ _⟩
  obtain ⟨hkA, hkB⟩ := Plc.kids_of_occs hrocc
  -- the two premises are not joined without the ⊗
  have hsplit : ¬ (cgraph ((Formula.tensor A B, w) :: Θ) N.cells).ReachAvoid (.inr w)
      (vtx N.cells A (w.child .l)) (vtx N.cells B (w.child .r)) := by
    obtain ⟨i₁, hi₁⟩ := exists_kidAt (cells := N.cells) hkA
    obtain ⟨i₂, hi₂⟩ := exists_kidAt (cells := N.cells) hkB
    have h := hs (i₁, true) (i₂, true) (by rw [cgraph_tail, hi₁]; rfl)
      (by rw [cgraph_tail, hi₂]; rfl) (fun e => by
        have := congrArg (fun i => (kidAt i).s) e
        simp only [hi₁, hi₂] at this
        exact Addr.Side.l_ne_r this)
      (by rw [cgraph_tailColour, cgraph_tailColour, hi₁, hi₂]; simp [Kid.colour, Side.idx])
    rwa [cgraph_head, cgraph_head, hi₁, hi₂] at h
  -- the leaves of the left premise are on the left side
  have hAleaf : ∀ y ∈ litLeaves A (w.child .l), side (cellOf y.2) := by
    intro y hy
    have hocc : (A, w.child .l) ∈ Plc.occs ((Formula.tensor A B, w) :: Θ) :=
      (Plc.kids_spec hkA).1
    refine reachAvoid_symm (reachAvoid_up (.inr w) A (w.child .l) hocc y hy ?_ Sum.inr_ne_inl)
    intro t ht _ e
    rw [Sum.inr.injEq] at e
    subst e
    exact Addr.not_child_below w .l ht
  -- the leaves of the right premise are not
  have hBleaf : ∀ y ∈ litLeaves B (w.child .r), ¬ side (cellOf y.2) := by
    intro y hy hside
    have hocc : (B, w.child .r) ∈ Plc.occs ((Formula.tensor A B, w) :: Θ) :=
      (Plc.kids_spec hkB).1
    refine hsplit (reachAvoid_trans hside (reachAvoid_up (.inr w) B (w.child .r) hocc y hy ?_
      Sum.inr_ne_inl))
    intro t ht _ e
    rw [Sum.inr.injEq] at e
    subst e
    exact Addr.not_child_below w .r ht
  -- each other formula's leaves are on its side
  have hentry : ∀ e ∈ Θ, ∀ y ∈ litLeaves e.1 e.2,
      (side (cellOf y.2) ↔ side (vtx N.cells e.1 e.2)) := by
    intro e he y hy
    have hocc : (e.1, e.2) ∈ Plc.occs ((Formula.tensor A B, w) :: Θ) :=
      Plc.mem_occs.2 ⟨e, List.mem_cons_of_mem _ he, self_mem_occs _ _⟩
    have h := reachAvoid_up (cells := N.cells) (.inr w) e.1 e.2 hocc y hy (fun t ht _ e' => by
      rw [Sum.inr.injEq] at e'
      subst e'
      exact (hw e he).2 ht) Sum.inr_ne_inl
    exact ⟨fun h' => reachAvoid_trans h' h, fun h' => reachAvoid_trans h' (reachAvoid_symm h)⟩
  -- each switched component's leaves, other than the ⊗'s, are on one side
  have hcomp : ∀ σ : Switching, ∀ u ∈ (Plc.leaves ((Formula.tensor A B, w) :: Θ)).map Prod.snd,
      Plc.compOf ((Formula.tensor A B, w) :: Θ) σ u ≠ w →
        ∃ D, (D, Plc.compOf ((Formula.tensor A B, w) :: Θ) σ u) ∈
            Plc.occs ((Formula.tensor A B, w) :: Θ) ∧
          (cgraph ((Formula.tensor A B, w) :: Θ) N.cells).ReachAvoid (.inr w) (cellOf u)
            (vtx N.cells D (Plc.compOf ((Formula.tensor A B, w) :: Θ) σ u)) := by
    intro σ u hu hne
    obtain ⟨c, hc, q, hq, rfl⟩ := Plc.exists_comps σ hu
    rw [Plc.compOf_eq hA σ hc hq] at hne ⊢
    have hroot : ∃ D, (D, q.2) ∈ occs c.1 c.2 := by
      rcases comps_root_occ σ c.1 c.2 c.2 q hq with h | h
      · exact ⟨c.1, h ▸ self_mem_occs _ _⟩
      · exact h
    obtain ⟨D, hD⟩ := hroot
    have hbelow : c.2.Below q.2 ∧ q.2.Below q.1 := by
      rcases comps_root σ c.1 c.2 c.2 q hq with h | ⟨h₁, -, h₃⟩
      · exact ⟨h ▸ Addr.below_refl _, h ▸ mem_comps_below hq⟩
      · exact ⟨h₁, h₃⟩
    obtain ⟨y, hy, hyq⟩ := List.mem_map.1 (mem_comps_leaf hq)
    have hyD : y ∈ litLeaves D q.2 :=
      mem_litLeaves_of_below c.1 c.2 (D, q.2) hD y hy (hyq ▸ hbelow.2)
    refine ⟨D, Plc.mem_occs.2 ⟨c, hc, hD⟩, ?_⟩
    have := reachAvoid_up (cells := N.cells) (.inr w) D q.2 (Plc.mem_occs.2 ⟨c, hc, hD⟩) y hyD
      (fun t ht ht' e' => by
        rw [Sum.inr.injEq] at e'
        subst e'
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hne (ht.antisymm hbelow.1)
        · exact (hw c hc').2 (hbelow.1.trans ht)) Sum.inr_ne_inl
    rwa [hyq] at this
  -- the selections
  let R : Formula × Addr → Bool := fun x => decide (side (cellOf x.2))
  let P : Formula × Addr → Bool := fun e => decide (side (vtx N.cells e.1 e.2))
  let Q : PCell S → Bool := fun c => decide (side (.inl c.name))
  have hcellR : ∀ c ∈ N.cells, ∀ x ∈ c.leaves, R x = Q c := by
    intro c hc x hx
    simp only [R, Q, cellOf, holder_eq hnd hc (PCell.mem_leaves_addr hx)]
  have hcellR' : ∀ c ∈ N.cells, ∀ x ∈ c.leaves, (!R x) = !Q c := by
    intro c hc x hx
    rw [hcellR c hc x hx]
  have hleaves₁ : (Plc.leaves ((Formula.tensor A B, w) :: Θ)).filter R =
      Plc.leaves ((A, w.child .l) :: Θ.filter P) := by
    rw [Plc.leaves_cons, Plc.leaves_cons]
    simp only [litLeaves, List.filter_append]
    rw [List.filter_eq_self.2 (fun y hy => by simp [R, hAleaf y hy]),
      List.filter_eq_nil_iff.2 (fun y hy => by simp [R, hBleaf y hy]), List.append_nil]
    congr 1
    exact filter_flatMap_eq fun e he y hy => by simp [R, P, hentry e he y hy]
  have hleaves₂ : (Plc.leaves ((Formula.tensor A B, w) :: Θ)).filter (fun x => !R x) =
      Plc.leaves ((B, w.child .r) :: Θ.filter (fun e => !P e)) := by
    rw [Plc.leaves_cons, Plc.leaves_cons]
    simp only [litLeaves, List.filter_append]
    rw [List.filter_eq_nil_iff.2 (fun y hy => by simp [R, hAleaf y hy]),
      List.filter_eq_self.2 (fun y hy => by simp [R, hBleaf y hy]), List.nil_append]
    congr 1
    exact filter_flatMap_eq fun e he y hy => by simp [R, P, hentry e he y hy]
  have hcov₁ : ((N.cells.filter Q).flatMap PCell.leaves).Perm
      (Plc.leaves ((A, w.child .l) :: Θ.filter P)) := by
    rw [← hleaves₁, ← filter_flatMap_eq hcellR]
    exact N.cover.filter R
  have hcov₂ : ((N.cells.filter fun c => !Q c).flatMap PCell.leaves).Perm
      (Plc.leaves ((B, w.child .r) :: Θ.filter (fun e => !P e))) := by
    rw [← hleaves₂, ← filter_flatMap_eq hcellR']
    exact N.cover.filter _
  let N₁ : CNet S ((A, w.child .l) :: Θ.filter P) :=
    ⟨N.cells.filter Q, fun c hc => N.length_eq c (List.mem_filter.1 hc).1, hcov₁⟩
  let N₂ : CNet S ((B, w.child .r) :: Θ.filter (fun e => !P e)) :=
    ⟨N.cells.filter (fun c => !Q c), fun c hc => N.length_eq c (List.mem_filter.1 hc).1,
      hcov₂⟩
  -- the two sides share only the ⊗'s component
  have hshared : ∀ σ : Switching, ∀ x,
      x ∈ (incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter Q) σ).vertices →
      x ∈ (incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter fun c => !Q c) σ).vertices →
        x = .inr w := by
    intro σ x hx₁ hx₂
    obtain ⟨p₁, hp₁, h₁ | h₁⟩ := mem_incidence_vertices hx₁ <;>
      obtain ⟨p₂, hp₂, h₂ | h₂⟩ := mem_incidence_vertices hx₂ <;> rw [h₁] at h₂
    · exfalso
      obtain ⟨c₁, hc₁, hn₁, -⟩ := mem_cellAddrs.1 hp₁
      obtain ⟨c₂, hc₂, hn₂, -⟩ := mem_cellAddrs.1 hp₂
      have hq₁ := (List.mem_filter.1 hc₁).2
      have hq₂ := (List.mem_filter.1 hc₂).2
      have e : c₁ = c₂ := eq_of_name_eq hnd (fun c hc => hcov.addrs_ne_nil hc)
        ((List.mem_filter.1 hc₁).1) ((List.mem_filter.1 hc₂).1)
        (by rw [← hn₁, ← hn₂]; exact Sum.inl.inj h₂)
      subst e
      simp [hq₁] at hq₂
    · exact absurd h₂ Sum.inl_ne_inr
    · exact absurd h₂ Sum.inr_ne_inl
    · rw [h₁]
      refine Classical.byContradiction fun hne => ?_
      have hr : Plc.compOf ((Formula.tensor A B, w) :: Θ) σ p₁.2 ≠ w := fun e => hne (by rw [e])
      obtain ⟨c₁, hc₁, -, ha₁⟩ := mem_cellAddrs.1 hp₁
      obtain ⟨c₂, hc₂, -, ha₂⟩ := mem_cellAddrs.1 hp₂
      have hm₁ := (List.mem_filter.1 hc₁).1
      have hm₂ := (List.mem_filter.1 hc₂).1
      have hq₁ := (List.mem_filter.1 hc₁).2
      have hq₂ := (List.mem_filter.1 hc₂).2
      have e₂ := (Sum.inr.inj h₂).symm
      obtain ⟨D₁, hD₁, hr₁⟩ := hcomp σ p₁.2 (hcov.mem_leaf hm₁ ha₁) hr
      obtain ⟨D₂, hD₂, hr₂⟩ := hcomp σ p₂.2 (hcov.mem_leaf hm₂ ha₂) (e₂ ▸ hr)
      rw [e₂] at hD₂ hr₂
      have hDD := congrArg Prod.fst (hA.occ_eq hD₁ hD₂ rfl)
      simp only at hDD
      subst hDD
      have hs₁ : side (cellOf p₁.2) := by
        have : Q c₁ = true := hq₁
        simp only [Q, decide_eq_true_eq] at this
        simpa [cellOf, holder_eq hnd hm₁ ha₁] using this
      have hs₂ : side (cellOf p₂.2) :=
        reachAvoid_trans (reachAvoid_trans hs₁ hr₁) (reachAvoid_symm hr₂)
      have : Q c₂ = true := by
        simp only [Q, decide_eq_true_eq]
        simpa [cellOf, holder_eq hnd hm₂ ha₂] using hs₂
      simp [this] at hq₂
  -- the incidence multigraph of each side, and its tree
  have hfilt₁ : ∀ σ, (incidence ((Formula.tensor A B, w) :: Θ) N.cells σ).filter
      (fun e => decide (side e.a)) =
        incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter Q) σ :=
    fun σ => incidence_filter _ _ σ (fun v => decide (side v))
  have hfilt₂ : ∀ σ, (incidence ((Formula.tensor A B, w) :: Θ) N.cells σ).filter
      (fun e => !decide (side e.a)) =
        incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter fun c => !Q c) σ :=
    fun σ => incidence_filter _ _ σ (fun v => !decide (side v))
  have hleaves_ne : Plc.leaves ((Formula.tensor A B, w) :: Θ) ≠ [] := by
    rw [Plc.leaves_cons]
    exact fun h => litLeaves_ne_nil _ _ (List.append_eq_nil_iff.1 h).1
  have hside₁ : ∀ σ, (incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter Q) σ).IsTree := by
    intro σ
    rw [← hfilt₁]
    refine LocallyColouredGraph.IsTree.filter (v := .inr w) _ (N.isTree hN hC hleaves_ne σ) ?_ ?_
    · rw [hfilt₁]
      refine incidence_ne_nil_congr
        (incidence_ne_nil (Θ := (A, w.child .l) :: Θ.filter P) N₁.covers ?_ σ)
      rw [Plc.leaves_cons]
      exact fun h => litLeaves_ne_nil _ _ (List.append_eq_nil_iff.1 h).1
    · intro x hx₁ hx₂
      rw [hfilt₁] at hx₁
      rw [hfilt₂] at hx₂
      exact hshared σ x hx₁ hx₂
  have hside₂ : ∀ σ,
      (incidence ((Formula.tensor A B, w) :: Θ) (N.cells.filter fun c => !Q c) σ).IsTree := by
    intro σ
    rw [← hfilt₂]
    refine LocallyColouredGraph.IsTree.filter (v := .inr w) _ (N.isTree hN hC hleaves_ne σ) ?_ ?_
    · rw [hfilt₂]
      refine incidence_ne_nil_congr
        (incidence_ne_nil (Θ := (B, w.child .r) :: Θ.filter (fun e => !P e)) N₂.covers ?_ σ)
      rw [Plc.leaves_cons]
      exact fun h => litLeaves_ne_nil _ _ (List.append_eq_nil_iff.1 h).1
    · intro x hx₂ hx₁
      simp only [Bool.not_not] at hx₁
      rw [hfilt₂] at hx₂
      rw [hfilt₁] at hx₁
      exact hshared σ x hx₁ hx₂
  -- renamed to each premise's placement
  have hfree : ∀ (E : Formula) (s : Side) (Θ' : Plc), Θ'.Sublist Θ →
      ∀ c ∈ (E, w.child s) :: Θ', ¬ c.2.Below w := by
    intro E s Θ' hsub c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Addr.not_child_below w s
    · exact (hw c (hsub.subset hc)).2
  have hrename : ∀ (s : Side) (Θ' : Plc) (cells' : List (PCell S)), Θ'.Sublist Θ →
      Covers ((s.pick A B, w.child s) :: Θ') cells' → ∀ σ,
      (incidence ((Formula.tensor A B, w) :: Θ) cells' σ).IsTree →
        (incidence ((s.pick A B, w.child s) :: Θ') cells' σ).IsTree := by
    intro s Θ' cells' hsub hcov' σ htree
    have hA' : Plc.Apart ((s.pick A B, w.child s) :: Θ') := hA.child hsub s
    rw [incidence_rename (Θ := (Formula.tensor A B, w) :: Θ) (σ := σ)
      (topRename (w.child s) w) fun p hp => ?_]
    · refine LocallyColouredGraph.IsTree.map (renameC_inj fun hx => ?_) htree
      obtain ⟨p, hp, h | h⟩ := mem_incidence_vertices hx
      · exact Sum.inr_ne_inl h
      · have hu := cellAddrs_leaf hcov' hp
        rw [compOf_tensor_premise hA hsub s σ hu] at h
        exact topRename_ne_self (Addr.child_ne w s).symm (Sum.inr.inj h).symm
    · have hu := cellAddrs_leaf hcov' hp
      rw [compOf_tensor_premise hA hsub s σ hu, topRename_topRename
        (compOf_ne_of_apart hA' σ hu (hfree _ s Θ' hsub))]
  have hN₁ : ∀ σ, (incidence ((A, w.child .l) :: Θ.filter P) N₁.cells σ).IsTree := fun σ =>
    hrename .l _ _ (List.filter_sublist) N₁.covers σ (hside₁ σ)
  have hN₂ : ∀ σ, (incidence ((B, w.child .r) :: Θ.filter (fun e => !P e)) N₂.cells σ).IsTree :=
    fun σ => hrename .r _ _ (List.filter_sublist) N₂.covers σ (hside₂ σ)
  exact ⟨Θ.filter P, Θ.filter (fun e => !P e), N₁, N₂, List.filter_append_perm P Θ,
    List.filter_append_perm Q N.cells, fun σ => (hN₁ σ).2.1, fun σ => (hN₁ σ).2.2,
    fun σ => (hN₂ σ).2.1, fun σ => (hN₂ σ).2.2⟩

end TranscendentalSyntax.MLL.CellNets
