import TranscendentalSyntax.CellNets
import TranscendentalSyntax.LocallyColouredGraphTrees

/-!
# Desequentialisation of cell nets

Derivations give correct, connected nets (`desequentialises`). The cells of a derivation, placed
at an apart placement of its conclusion, cover the placement, and every switching's incidence
multigraph is a tree. The proof is by induction on the derivation, with the general tree lemmas of
`LocallyColouredGraphTrees`.
- An axiom gives a star (`isTree_star`, `ax_covers_isTree`).
- ⅋ renames the kept premise's component.
- ⊗ glues the premises' two trees at the ⊗'s component.
- Exchange permutes the placement.

- **Addresses and leaves.** The tree order on addresses (`Addr.Below`), and the leaves of an apart
  placement, which are pairwise distinct.
- **Switched components** (`comps`, `Plc.compOf`).
  - In an apart placement, a leaf's component is the one its own formula gives it
    (`Plc.compOf_eq`).
  - A component's root is the formula's `top`, or lies strictly above the formula's address
    (`comps_root`).
  - Renaming `top` renames the components (`comps_top`).
- **Cells.** When cells cover an apart placement, their addresses are pairwise distinct. So a
  leaf's holder is its cell (`holder_eq`), and cells have distinct names.
- **Desequentialisation** (`cellsAt_covers_isTree`, `desequentialises`).

**Its place.** Public theory (role P) in the main library, for its own mathematical content. It
proves that derivations give correct, connected cell nets, whatever the arity of the cells: the
soundness direction of the correctness criterion of `CellNets`, and half of the sequentialisation
theorem for these nets (#58, C3; promotion package 5). The module was S on the research branch.
It becomes P here because it now holds that theorem (`Desequentialises`, `desequentialises`),
which the plan moves here from the research modules.

**The degenerate cases.** Every derivation concludes a non-empty sequent: an axiom concludes its
cell's non-empty conclusion (`CellSig.concl_ne`), and the rules keep conclusions non-empty. So a
derivation's net has a cell, and each switching's incidence multigraph has an edge. The theorem
concludes `IsTree`, which asks for an edge, and that costs nothing here.
- The one-cell case, a single axiom, is the star of `isTree_star`.
- `isTree_single` covers a cell with one conclusion.
- `IsTree.append` covers the others, one leaf at a time.

The graphs are in `LocallyColouredGraphs`' edge-supported, total-edge, loopless fragment, with no
isolated vertex (`CellNets`' header).

**Imports.** The module imports `CellNets` and the general tree module
`LocallyColouredGraphTrees`, and nothing about stellar resolution. Its import closure does not
contain the adapter `PartitionTreeGraph`, which bridges partitions of sites to trees.

**Sources.** The argument is the classical one, that derivations give correct nets, by induction
on the derivation. Here it is written for cells of any arity, with the tree lemmas of
`LocallyColouredGraphTrees`. The proofs are our own.

**Changes from the research proofs.** Three research modules of branch `research/c3-cell-nets` at
59f08f1 are used:
- `TranscendentalSyntax/CellNetDesequentialisation.lean`, whole;
- `Desequentialises`, from `TranscendentalSyntax/CellNets.lean`;
- `desequentialises`, from `TranscendentalSyntax/CellSequentialisation.lean`.

They are renamed as in #413: `LocalYeo.CGraph` is `LocallyColouredGraph`, and `LocalYeo.CEdge` is
`LocallyColouredGraph.Edge`. The extensionality lemma `CellNets.CEdge.ext'` becomes
`LocallyColouredGraph.Edge.ext'`, in the namespace of the edge type it is about.
-/

namespace TranscendentalSyntax.MLL.CellNets

/-! ## Addresses -/

namespace Addr

theorem below_refl (w : Addr) : w.Below w := ⟨rfl, List.prefix_refl _⟩

theorem Below.trans {u v w : Addr} (h₁ : u.Below v) (h₂ : v.Below w) : u.Below w :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem below_child (w : Addr) (s : Side) : w.Below (w.child s) :=
  ⟨rfl, List.prefix_append _ _⟩

theorem Below.length_le {w v : Addr} (h : w.Below v) : w.2.length ≤ v.2.length :=
  h.2.length_le

theorem Below.eq_of_length {w v : Addr} (h : w.Below v) (hl : w.2.length = v.2.length) : w = v :=
  Prod.ext h.1 (h.2.eq_of_length hl)

theorem Below.antisymm {w v : Addr} (h₁ : w.Below v) (h₂ : v.Below w) : w = v :=
  h₁.eq_of_length (Nat.le_antisymm h₁.length_le h₂.length_le)

/-- Two addresses below a third are comparable. -/
theorem Below.total {u v x : Addr} (hu : u.Below x) (hv : v.Below x) :
    u.Below v ∨ v.Below u := by
  rcases List.prefix_or_prefix_of_prefix hu.2 hv.2 with h | h
  · exact .inl ⟨hu.1.trans hv.1.symm, h⟩
  · exact .inr ⟨hv.1.trans hu.1.symm, h⟩

theorem child_length (w : Addr) (s : Side) : (w.child s).2.length = w.2.length + 1 := by
  simp [child]

theorem child_inj {w w' : Addr} {s s' : Side} (h : w.child s = w'.child s') :
    w = w' ∧ s = s' := by
  simp only [child, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := List.append_inj' h₂ rfl
  exact ⟨Prod.ext h₁ h₃, by simpa using h₄⟩

theorem not_child_below (w : Addr) (s : Side) : ¬ (w.child s).Below w := fun h => by
  have := h.length_le
  rw [child_length] at this
  omega

/-- A child is strictly above its parent. -/
theorem child_strict {w v : Addr} {s : Side} (h : (w.child s).Below v) : w.Below v ∧ v ≠ w :=
  ⟨(below_child w s).trans h, fun e => not_child_below w s (e ▸ h)⟩

/-- An address below two children of one address is below one child only. -/
theorem side_eq_of_below {w v : Addr} {s s' : Side} (h : (w.child s).Below v)
    (h' : (w.child s').Below v) : s = s' := by
  rcases h.total h' with h₁ | h₁
  · exact (child_inj (h₁.eq_of_length (by simp [child_length]))).2
  · exact ((child_inj (h₁.eq_of_length (by simp [child_length]))).2).symm

theorem Side.l_ne_r : Side.l ≠ Side.r := by decide

end Addr

/-! ## Leaves -/

theorem litLeaves_of_isLit {C : Formula} (h : IsLit C) (w : Addr) : litLeaves C w = [(C, w)] := by
  cases C <;> simp_all [IsLit, litLeaves]

theorem litLeaves_below : ∀ (C : Formula) (w : Addr), ∀ x ∈ litLeaves C w, w.Below x.2
  | .atom _, w, x, hx | .negAtom _, w, x, hx => by
      simp only [litLeaves, List.mem_singleton] at hx
      subst hx
      exact Addr.below_refl w
  | .tensor a b, w, x, hx | .par a b, w, x, hx => by
      simp only [litLeaves, List.mem_append] at hx
      rcases hx with hx | hx
      · exact (Addr.below_child w .l).trans (litLeaves_below a _ x hx)
      · exact (Addr.below_child w .r).trans (litLeaves_below b _ x hx)

theorem litLeaves_isLit : ∀ (C : Formula) (w : Addr), ∀ x ∈ litLeaves C w, IsLit x.1
  | .atom _, w, x, hx | .negAtom _, w, x, hx => by
      simp only [litLeaves, List.mem_singleton] at hx
      subst hx
      trivial
  | .tensor a b, w, x, hx | .par a b, w, x, hx => by
      simp only [litLeaves, List.mem_append] at hx
      rcases hx with hx | hx
      · exact litLeaves_isLit a _ x hx
      · exact litLeaves_isLit b _ x hx

theorem litLeaves_ne_nil : ∀ (C : Formula) (w : Addr), litLeaves C w ≠ []
  | .atom _, _ | .negAtom _, _ => by simp [litLeaves]
  | .tensor a _, w | .par a _, w => by simp [litLeaves, litLeaves_ne_nil a]

theorem litLeaves_nodup : ∀ (C : Formula) (w : Addr), ((litLeaves C w).map Prod.snd).Nodup
  | .atom _, _ | .negAtom _, _ => by simp [litLeaves]
  | .tensor a b, w | .par a b, w => by
      simp only [litLeaves, List.map_append, List.nodup_append]
      refine ⟨litLeaves_nodup a _, litLeaves_nodup b _, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      have h₂ := litLeaves_below b _ q hq
      rw [← hxy] at h₂
      exact Addr.Side.l_ne_r (Addr.side_eq_of_below (litLeaves_below a _ p hp) h₂)

/-! ## Placements -/

theorem Plc.apart_cons {c : Formula × Addr} {Θ : Plc} :
    Plc.Apart (c :: Θ) ↔ (∀ d ∈ Θ, ¬ c.2.Below d.2 ∧ ¬ d.2.Below c.2) ∧ Plc.Apart Θ :=
  List.pairwise_cons

theorem Plc.Apart.of_cons {c : Formula × Addr} {Θ : Plc} (h : Plc.Apart (c :: Θ)) : Θ.Apart :=
  (Plc.apart_cons.1 h).2

/-- In an apart placement, an address is below at most one entry. -/
theorem Plc.Apart.eq_of_below {Θ : Plc} (h : Θ.Apart) {c d : Formula × Addr} (hc : c ∈ Θ)
    (hd : d ∈ Θ) {x : Addr} (hcx : c.2.Below x) (hdx : d.2.Below x) : c = d := by
  induction Θ with
  | nil => simp at hc
  | cons e Θ ih =>
      obtain ⟨he, hΘ⟩ := Plc.apart_cons.1 h
      have key : ∀ {f : Formula × Addr}, f ∈ Θ → e.2.Below x → f.2.Below x → False :=
        fun {f} hf h₁ h₂ => by
          rcases h₁.total h₂ with h₃ | h₃
          · exact (he f hf).1 h₃
          · exact (he f hf).2 h₃
      rcases List.mem_cons.1 hc with hc₁ | hc₁
      · rcases List.mem_cons.1 hd with hd₁ | hd₁
        · exact hc₁.trans hd₁.symm
        · rw [hc₁] at hcx
          exact (key hd₁ hcx hdx).elim
      · rcases List.mem_cons.1 hd with hd₁ | hd₁
        · rw [hd₁] at hdx
          exact (key hc₁ hdx hcx).elim
        · exact ih hΘ hc₁ hd₁

theorem Plc.mem_leaves {Θ : Plc} {x : Formula × Addr} :
    x ∈ Θ.leaves ↔ ∃ c ∈ Θ, x ∈ litLeaves c.1 c.2 := List.mem_flatMap

theorem Plc.leaves_cons (c : Formula × Addr) (Θ : Plc) :
    Plc.leaves (c :: Θ) = litLeaves c.1 c.2 ++ Θ.leaves := List.flatMap_cons

theorem Plc.leaves_append (Θ Θ' : Plc) : Plc.leaves (Θ ++ Θ') = Θ.leaves ++ Θ'.leaves :=
  List.flatMap_append

/-- **The leaves of an apart placement are at distinct addresses.** -/
theorem Plc.Apart.leaves_nodup {Θ : Plc} (h : Θ.Apart) : (Θ.leaves.map Prod.snd).Nodup := by
  induction Θ with
  | nil => simp [Plc.leaves]
  | cons c Θ ih =>
      obtain ⟨hc, hΘ⟩ := Plc.apart_cons.1 h
      rw [Plc.leaves_cons, List.map_append, List.nodup_append]
      refine ⟨litLeaves_nodup _ _, ih hΘ, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨d, hd, hq⟩ := Plc.mem_leaves.1 hq
      have h₁ := litLeaves_below _ _ p hp
      have h₂ := litLeaves_below _ _ q hq
      rw [← hxy] at h₂
      rcases h₁.total h₂ with h₃ | h₃
      · exact (hc d hd).1 h₃
      · exact (hc d hd).2 h₃

/-- A leaf of an apart placement lies below one entry only. -/
theorem Plc.Apart.leaf_unique {Θ : Plc} (h : Θ.Apart) {c d : Formula × Addr} (hc : c ∈ Θ)
    (hd : d ∈ Θ) {x y : Formula × Addr} (hx : x ∈ litLeaves c.1 c.2) (hy : y ∈ litLeaves d.1 d.2)
    (hxy : x.2 = y.2) : c = d :=
  h.eq_of_below hc hd (litLeaves_below _ _ x hx) (hxy ▸ litLeaves_below _ _ y hy)

/-- Apart placements stay apart under permutation. -/
theorem Plc.Apart.perm {Θ Θ' : Plc} (h : Θ.Apart) (hp : Θ.Perm Θ') : Θ'.Apart :=
  (List.Perm.pairwise_iff (fun {_ _} h => ⟨h.2, h.1⟩) hp).1 h

theorem Plc.Apart.sublist {Θ Θ' : Plc} (h : Θ'.Apart) (hs : Θ.Sublist Θ') : Θ.Apart :=
  List.Pairwise.sublist hs h

/-! ## Switched components -/

theorem comps_fst (σ : Switching) : ∀ (C : Formula) (w top : Addr),
    (comps σ C w top).map Prod.fst = (litLeaves C w).map Prod.snd
  | .atom _, _, _ | .negAtom _, _, _ => rfl
  | .tensor a b, w, top => by simp [comps, litLeaves, comps_fst σ a, comps_fst σ b]
  | .par a b, w, top => by
      cases hσ : σ w <;> simp [comps, hσ, litLeaves, comps_fst σ a, comps_fst σ b]

theorem mem_comps_leaf {σ : Switching} {C : Formula} {w top : Addr} {p : Addr × Addr}
    (hp : p ∈ comps σ C w top) : p.1 ∈ (litLeaves C w).map Prod.snd := by
  rw [← comps_fst σ C w top]
  exact List.mem_map_of_mem hp

theorem mem_comps_below {σ : Switching} {C : Formula} {w top : Addr} {p : Addr × Addr}
    (hp : p ∈ comps σ C w top) : w.Below p.1 := by
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (mem_comps_leaf hp)
  exact e ▸ litLeaves_below C w x hx

/-- **Where a component's root lies**: at `top`, or strictly above `w` and at or below the
leaf. -/
theorem comps_root (σ : Switching) : ∀ (C : Formula) (w top : Addr), ∀ p ∈ comps σ C w top,
    p.2 = top ∨ (w.Below p.2 ∧ p.2 ≠ w ∧ p.2.Below p.1)
  | .atom _, w, top, p, hp | .negAtom _, w, top, p, hp => by
      simp only [comps, List.mem_singleton] at hp
      exact .inl (hp ▸ rfl)
  | .tensor a b, w, top, p, hp => by
      simp only [comps, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases comps_root σ a _ top p hp with h | ⟨h₁, h₂, h₃⟩
        · exact .inl h
        · exact .inr ⟨(Addr.child_strict h₁).1, (Addr.child_strict h₁).2, h₃⟩
      · rcases comps_root σ b _ top p hp with h | ⟨h₁, h₂, h₃⟩
        · exact .inl h
        · exact .inr ⟨(Addr.child_strict h₁).1, (Addr.child_strict h₁).2, h₃⟩
  | .par a b, w, top, p, hp => by
      have side : ∀ (C : Formula) (s : Side) (t : Addr), (t = top ∨ t = w.child s) →
          p ∈ comps σ C (w.child s) t →
          (p.2 = t ∨ ((w.child s).Below p.2 ∧ p.2 ≠ w.child s ∧ p.2.Below p.1)) →
          p.2 = top ∨ (w.Below p.2 ∧ p.2 ≠ w ∧ p.2.Below p.1) := by
        intro C s t ht hp ih
        rcases ih with h | ⟨h₁, -, h₃⟩
        · rcases ht with rfl | rfl
          · exact .inl h
          · refine .inr ⟨h ▸ Addr.below_child w s, h ▸ Addr.child_ne w s, ?_⟩
            rw [h]
            exact mem_comps_below hp
        · exact .inr ⟨(Addr.child_strict h₁).1, (Addr.child_strict h₁).2, h₃⟩
      cases hσ : σ w <;> simp only [comps, hσ, List.mem_append] at hp
      · rcases hp with hp | hp
        · exact side a .l top (.inl rfl) hp (comps_root σ a _ top p hp)
        · exact side b .r _ (.inr rfl) hp (comps_root σ b _ _ p hp)
      · rcases hp with hp | hp
        · exact side a .l _ (.inr rfl) hp (comps_root σ a _ _ p hp)
        · exact side b .r top (.inl rfl) hp (comps_root σ b _ top p hp)

/-- **Every formula has a leaf in its top component.** -/
theorem exists_comps_top (σ : Switching) : ∀ (C : Formula) (w top : Addr),
    ∃ p ∈ comps σ C w top, p.2 = top
  | .atom _, w, top | .negAtom _, w, top => ⟨(w, top), by simp [comps], rfl⟩
  | .tensor a b, w, top => by
      obtain ⟨p, hp, e⟩ := exists_comps_top σ a (w.child .l) top
      exact ⟨p, by simp [comps, hp], e⟩
  | .par a b, w, top => by
      cases hσ : σ w
      · obtain ⟨p, hp, e⟩ := exists_comps_top σ a (w.child .l) top
        exact ⟨p, by simp [comps, hσ, hp], e⟩
      · obtain ⟨p, hp, e⟩ := exists_comps_top σ b (w.child .r) top
        exact ⟨p, by simp [comps, hσ, hp], e⟩

private theorem map_rename_of_ne {l : List (Addr × Addr)} {t t' : Addr} (h : ∀ p ∈ l, p.2 ≠ t') :
    l.map (fun p => (p.1, if p.2 = t' then t else p.2)) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
      simp [h.1, ih h.2]

/-- **Renaming the top component**: when `t'` is no address strictly above `w`, the components with
top `t` are those with top `t'`, with `t'` renamed `t`. -/
theorem comps_top (σ : Switching) : ∀ (C : Formula) (w t t' : Addr),
    ¬ (w.Below t' ∧ t' ≠ w) →
      comps σ C w t = (comps σ C w t').map fun p => (p.1, if p.2 = t' then t else p.2)
  | .atom _, w, t, t', _ | .negAtom _, w, t, t', _ => by simp [comps]
  | .tensor a b, w, t, t', h => by
      have hl : ∀ s : Side, ¬ ((w.child s).Below t' ∧ t' ≠ w.child s) :=
        fun s ⟨h₁, _⟩ => h (Addr.child_strict h₁)
      simp only [comps, List.map_append]
      rw [comps_top σ a _ t t' (hl .l), comps_top σ b _ t t' (hl .r)]
  | .par a b, w, t, t', h => by
      have hl : ∀ s : Side, ¬ ((w.child s).Below t' ∧ t' ≠ w.child s) :=
        fun s ⟨h₁, _⟩ => h (Addr.child_strict h₁)
      have hown : ∀ (C : Formula) (s : Side), ∀ p ∈ comps σ C (w.child s) (w.child s),
          p.2 ≠ t' := by
        intro C s p hp e
        apply h
        rcases comps_root σ C _ _ p hp with h₁ | ⟨h₁, -, -⟩
        · rw [← e, h₁]
          exact ⟨Addr.below_child w s, Addr.child_ne w s⟩
        · rw [← e]
          exact Addr.child_strict h₁
      cases hσ : σ w <;> simp only [comps, hσ, List.map_append]
      · rw [comps_top σ a _ t t' (hl .l), map_rename_of_ne (hown b .r)]
      · rw [comps_top σ b _ t t' (hl .r), map_rename_of_ne (hown a .l)]

/-! ## The component of a leaf -/

theorem lookup_eq_of_mem {l : List (Addr × Addr)} (hnd : (l.map Prod.fst).Nodup)
    {p : Addr × Addr} (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [List.lookup]
      · have hne : p.1 ≠ q.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem hp)
        rw [show q = (q.1, q.2) from rfl, List.lookup_cons, beq_eq_false_iff_ne.2 hne]
        exact ih hnd.2 hp

theorem Plc.comps_fst_nodup {Θ : Plc} (hA : Θ.Apart) (σ : Switching) :
    ((Θ.flatMap fun c => comps σ c.1 c.2 c.2).map Prod.fst).Nodup := by
  have h := hA.leaves_nodup
  simp only [Plc.leaves, List.map_flatMap] at h
  simpa only [List.map_flatMap, comps_fst] using h

/-- **The component of a leaf is the one its own formula gives it.** -/
theorem Plc.compOf_eq {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {c : Formula × Addr} (hc : c ∈ Θ)
    {p : Addr × Addr} (hp : p ∈ comps σ c.1 c.2 c.2) : Θ.compOf σ p.1 = p.2 := by
  unfold Plc.compOf
  rw [lookup_eq_of_mem (Plc.comps_fst_nodup hA σ) (List.mem_flatMap.2 ⟨c, hc, hp⟩)]
  rfl

/-- Every leaf has its entry in the components of its own formula. -/
theorem Plc.exists_comps {Θ : Plc} (σ : Switching) {u : Addr} (hu : u ∈ Θ.leaves.map Prod.snd) :
    ∃ c ∈ Θ, ∃ p ∈ comps σ c.1 c.2 c.2, p.1 = u := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  obtain ⟨c, hc, hx⟩ := Plc.mem_leaves.1 hx
  have : x.2 ∈ (comps σ c.1 c.2 c.2).map Prod.fst := by
    rw [comps_fst]
    exact List.mem_map_of_mem hx
  obtain ⟨p, hp, e⟩ := List.mem_map.1 this
  exact ⟨c, hc, p, hp, e⟩

/-- **Where the component of a leaf lies**: at or above an entry, and at or below the leaf. -/
theorem Plc.compOf_region {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {u : Addr}
    (hu : u ∈ Θ.leaves.map Prod.snd) :
    ∃ c ∈ Θ, c.2.Below (Θ.compOf σ u) ∧ (Θ.compOf σ u).Below u := by
  obtain ⟨c, hc, p, hp, rfl⟩ := Plc.exists_comps σ hu
  rw [Plc.compOf_eq hA σ hc hp]
  rcases comps_root σ c.1 c.2 c.2 p hp with h | ⟨h₁, -, h₃⟩
  · exact ⟨c, hc, h ▸ Addr.below_refl _, h ▸ mem_comps_below hp⟩
  · exact ⟨c, hc, h₁, h₃⟩

/-! ## Cells -/

variable {S : CellSig}

theorem PCell.leaves_snd {c : PCell S} (h : c.addrs.length = (S.concl c.cell).length) :
    c.leaves.map Prod.snd = c.addrs :=
  List.map_snd_zip (by omega)

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
      rw [h.1, ih h.2]

theorem Covers.addrs_perm {Θ : Plc} {cells : List (PCell S)} (h : Covers Θ cells) :
    (cells.flatMap PCell.addrs).Perm (Θ.leaves.map Prod.snd) := by
  have := h.2.map Prod.snd
  rw [List.map_flatMap, flatMap_congr_mem fun c hc => PCell.leaves_snd (h.1 c hc)] at this
  exact this

theorem Covers.addrs_nodup {Θ : Plc} {cells : List (PCell S)} (hA : Θ.Apart) (h : Covers Θ cells) :
    (cells.flatMap PCell.addrs).Nodup :=
  h.addrs_perm.nodup_iff.2 hA.leaves_nodup

theorem Covers.mem_leaf {Θ : Plc} {cells : List (PCell S)} (h : Covers Θ cells) {c : PCell S}
    (hc : c ∈ cells) {a : Addr} (ha : a ∈ c.addrs) : a ∈ Θ.leaves.map Prod.snd :=
  h.addrs_perm.subset (List.mem_flatMap.2 ⟨c, hc, ha⟩)

theorem Covers.addrs_ne_nil {Θ : Plc} {cells : List (PCell S)} (h : Covers Θ cells) {c : PCell S}
    (hc : c ∈ cells) : c.addrs ≠ [] := fun e => by
  have := h.1 c hc
  rw [e] at this
  exact S.concl_ne c.cell (List.eq_nil_of_length_eq_zero this.symm)

theorem PCell.name_mem {c : PCell S} (h : c.addrs ≠ []) : c.name ∈ c.addrs := by
  unfold PCell.name
  cases hc : c.addrs with
  | nil => exact absurd hc h
  | cons a l => simp

/-- **A leaf's holder is its cell**, when the cells' addresses are pairwise distinct. -/
theorem holder_eq {cells : List (PCell S)} (hnd : (cells.flatMap PCell.addrs).Nodup)
    {c : PCell S} (hc : c ∈ cells) {a : Addr} (ha : a ∈ c.addrs) :
    holder cells a = (c.name, c.addrs.idxOf a) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
  have hfind : (s ++ c :: t).find? (fun c => c.addrs.contains a) = some c := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using ha, s, t, rfl, fun x hx => ?_⟩
    rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    have hxa : a ∉ x.addrs := fun hxa =>
      hnd.2.2 a (List.mem_flatMap.2 ⟨x, hx, hxa⟩) a (List.mem_append_left _ ha) rfl
    simpa using hxa
  unfold holder
  rw [hfind]

/-- Two cells with one name are the same cell. -/
theorem eq_of_name_eq {cells : List (PCell S)} (hnd : (cells.flatMap PCell.addrs).Nodup)
    (hne : ∀ c ∈ cells, c.addrs ≠ []) {c c' : PCell S} (hc : c ∈ cells) (hc' : c' ∈ cells)
    (e : c.name = c'.name) : c = c' := by
  induction cells with
  | nil => simp at hc
  | cons d cells ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      have hdis : ∀ x ∈ cells, d.name ∉ x.addrs := fun x hx h =>
        hnd.2.2 d.name (PCell.name_mem (hne d List.mem_cons_self)) d.name
          (List.mem_flatMap.2 ⟨x, hx, h⟩) rfl
      rcases List.mem_cons.1 hc with hc₁ | hc₁ <;> rcases List.mem_cons.1 hc' with hc₂ | hc₂
      · exact hc₁.trans hc₂.symm
      · rw [hc₁] at e
        exact absurd (e ▸ PCell.name_mem (hne c' (List.mem_cons_of_mem _ hc₂))) (hdis c' hc₂)
      · rw [hc₂] at e
        exact absurd (e.symm ▸ PCell.name_mem (hne c (List.mem_cons_of_mem _ hc₁))) (hdis c hc₁)
      · exact ih hnd.2.1 (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hc₁ hc₂

/-! ## Incidence multigraphs -/

/-- The cells' names and addresses, one pair per leaf, cell by cell. -/
def cellAddrs (cells : List (PCell S)) : List (Addr × Addr) :=
  cells.flatMap fun c => c.addrs.map fun a => (c.name, a)

/-- The incidence edge of the leaf at `p.2`, in the cell named `p.1`. -/
def incEdge (Θ : Plc) (σ : Switching) (p : Addr × Addr) : LocallyColouredGraph.Edge (Addr ⊕ Addr) :=
  ⟨.inl p.1, .inr (Θ.compOf σ p.2), 0, 0, nofun⟩

theorem incidence_eq (Θ : Plc) (cells : List (PCell S)) (σ : Switching) :
    incidence Θ cells σ = (cellAddrs cells).map (incEdge Θ σ) := by
  simp only [incidence, cellAddrs, List.map_flatMap, List.map_map]
  rfl

theorem mem_cellAddrs {cells : List (PCell S)} {p : Addr × Addr} :
    p ∈ cellAddrs cells ↔ ∃ c ∈ cells, p.1 = c.name ∧ p.2 ∈ c.addrs := by
  simp only [cellAddrs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, a, ha, rfl⟩
    exact ⟨c, hc, rfl, ha⟩
  · rintro ⟨c, hc, h₁, h₂⟩
    exact ⟨c, hc, p.2, h₂, by rw [← h₁]⟩

theorem mem_incidence_vertices {Θ : Plc} {cells : List (PCell S)} {σ : Switching}
    {x : Addr ⊕ Addr} (hx : x ∈ (incidence Θ cells σ).vertices) :
    ∃ p ∈ cellAddrs cells, x = .inl p.1 ∨ x = .inr (Θ.compOf σ p.2) := by
  rw [incidence_eq] at hx
  simp only [LocallyColouredGraph.vertices, List.flatMap_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  obtain ⟨p, hp, h⟩ := hx
  exact ⟨p, hp, h⟩

theorem inl_mem_incidence_vertices {Θ : Plc} {cells : List (PCell S)} {σ : Switching}
    {p : Addr × Addr} (hp : p ∈ cellAddrs cells) :
    Sum.inl p.1 ∈ (incidence Θ cells σ).vertices ∧
      Sum.inr (Θ.compOf σ p.2) ∈ (incidence Θ cells σ).vertices := by
  rw [incidence_eq]
  simp only [LocallyColouredGraph.vertices, List.flatMap_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨⟨p, hp, .inl rfl⟩, ⟨p, hp, .inr rfl⟩⟩

/-- **Renaming components**: cells keep their names, components are renamed by `g`. -/
def renameC (g : Addr → Addr) : Addr ⊕ Addr → Addr ⊕ Addr := Sum.map id g

theorem renameC_ne (g : Addr → Addr) (Θ : Plc) (cells : List (PCell S)) (σ : Switching) :
    ∀ e ∈ incidence Θ cells σ, renameC g e.a ≠ renameC g e.b := by
  intro e he
  rw [incidence_eq] at he
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
  simp [renameC, incEdge]

theorem _root_.TranscendentalSyntax.MLL.LocallyColouredGraph.Edge.ext' {V : Type}
    {e e' : LocallyColouredGraph.Edge V} (ha : e.a = e'.a) (hb : e.b = e'.b)
    (hca : e.ca = e'.ca) (hcb : e.cb = e'.cb) : e = e' := by
  cases e
  cases e'
  simp_all

/-- **An incidence multigraph with renamed components** is a renaming. -/
theorem incidence_rename {Θ Θ' : Plc} {cells : List (PCell S)} {σ σ' : Switching}
    (g : Addr → Addr) (hg : ∀ p ∈ cellAddrs cells, Θ'.compOf σ' p.2 = g (Θ.compOf σ p.2)) :
    incidence Θ' cells σ' =
      (incidence Θ cells σ).map (renameC g) (renameC_ne g Θ cells σ) := by
  apply List.ext_getElem (by simp [incidence_eq])
  intro i h₁ h₂
  have h₃ : i < (cellAddrs cells).length := by simpa [incidence_eq] using h₁
  obtain ⟨ea, eb⟩ :=
    LocallyColouredGraph.getElem_map_ends _ (renameC g) (renameC_ne g Θ cells σ) i h₂
  apply LocallyColouredGraph.Edge.ext'
  · rw [ea]
    simp [incidence_eq, renameC, incEdge]
  · rw [eb]
    simp only [incidence_eq, List.getElem_map, incEdge, renameC, Sum.map_inr]
    rw [hg _ (List.getElem_mem h₃)]
  · simp [LocallyColouredGraph.map, incidence_eq, incEdge]
  · simp [LocallyColouredGraph.map, incidence_eq, incEdge]

/-- **Incidence depends only on the components of the cells' leaves.** -/
theorem incidence_congr {Θ Θ' : Plc} {cells : List (PCell S)} {σ σ' : Switching}
    (hg : ∀ p ∈ cellAddrs cells, Θ'.compOf σ' p.2 = Θ.compOf σ p.2) :
    incidence Θ' cells σ' = incidence Θ cells σ := by
  rw [incidence_eq, incidence_eq]
  exact List.map_congr_left fun p hp => by simp [incEdge, hg p hp]

/-! ## Placements of premises -/

theorem Plc.Apart.nodup {Θ : Plc} (h : Θ.Apart) : Θ.Nodup := by
  unfold List.Nodup
  refine List.Pairwise.imp (R := fun c d : Formula × Addr => ¬ c.2.Below d.2 ∧ ¬ d.2.Below c.2)
    ?_ h
  intro c d hcd e
  rw [e] at hcd
  exact hcd.1 (Addr.below_refl d.2)

/-- A premise at a child of an entry, beside a sub-placement of the other entries. -/
theorem Plc.Apart.child {C a : Formula} {w : Addr} {Θ Θ' : Plc} (h : Plc.Apart ((C, w) :: Θ))
    (hs : Θ'.Sublist Θ) (s : Side) : Plc.Apart ((a, w.child s) :: Θ') := by
  obtain ⟨hw, hΘ⟩ := Plc.apart_cons.1 h
  refine Plc.apart_cons.2 ⟨fun d hd => ⟨fun h₁ => ?_, fun h₁ => ?_⟩, hΘ.sublist hs⟩
  · exact (hw d (hs.subset hd)).1 ((Addr.below_child w s).trans h₁)
  · rcases h₁.total (Addr.below_child w s) with h₂ | h₂
    · exact (hw d (hs.subset hd)).2 h₂
    · exact (hw d (hs.subset hd)).1 h₂

/-- The two premises of an entry, beside the other entries. -/
theorem Plc.Apart.children {C a b : Formula} {w : Addr} {Θ : Plc} (h : Plc.Apart ((C, w) :: Θ)) :
    Plc.Apart ((a, w.child .l) :: (b, w.child .r) :: Θ) := by
  refine Plc.apart_cons.2 ⟨fun d hd => ?_, h.child (List.Sublist.refl _) .r⟩
  rcases List.mem_cons.1 hd with hd | hd
  · subst hd
    exact ⟨fun h₁ => Addr.Side.l_ne_r (Addr.side_eq_of_below h₁ (Addr.below_refl _)),
      fun h₁ => Addr.Side.l_ne_r (Addr.side_eq_of_below (Addr.below_refl _) h₁)⟩
  · exact (Plc.apart_cons.1 (h.child (a := a) (List.Sublist.refl _) .l)).1 d hd

/-! ## Components of premises -/

/-- `x` renamed `t`. -/
def topRename (t x r : Addr) : Addr := if r = x then t else r

theorem topRename_of_ne {t x r : Addr} (h : r ≠ x) : topRename t x r = r := by
  simp [topRename, h]

/-- The premise on side `s`. -/
def Side.pick (s : Side) (a b : Formula) : Formula :=
  match s with
  | .l => a
  | .r => b

theorem comps_child_top (σ : Switching) (E : Formula) (w : Addr) (s : Side) :
    comps σ E (w.child s) w =
      (comps σ E (w.child s) (w.child s)).map fun p => (p.1, topRename w (w.child s) p.2) :=
  comps_top σ E (w.child s) w (w.child s) fun h => h.2 rfl

theorem mem_comps_tensor {σ : Switching} {a b : Formula} {w : Addr} {p : Addr × Addr} (s : Side)
    (hp : p ∈ comps σ (s.pick a b) (w.child s) (w.child s)) :
    (p.1, topRename w (w.child s) p.2) ∈ comps σ (.tensor a b) w w := by
  cases s
  · simp only [comps, List.mem_append, comps_child_top σ a w .l]
    exact .inl (List.mem_map_of_mem hp)
  · simp only [comps, List.mem_append, comps_child_top σ b w .r]
    exact .inr (List.mem_map_of_mem hp)

theorem mem_comps_par {σ : Switching} {a b : Formula} {w : Addr} {p : Addr × Addr} (s : Side)
    (hp : p ∈ comps σ (s.pick a b) (w.child s) (w.child s)) :
    (p.1, topRename w (w.child (σ w)) p.2) ∈ comps σ (.par a b) w w := by
  have hother : ∀ (E : Formula) (s s' : Side), s ≠ s' → ∀ q ∈ comps σ E (w.child s) (w.child s),
      topRename w (w.child s') q.2 = q.2 := by
    intro E s s' hss q hq
    refine topRename_of_ne fun e => ?_
    rcases comps_root σ E _ _ q hq with h | ⟨h₁, -, -⟩
    · exact hss (Addr.child_inj (h.symm.trans e)).2
    · exact hss (Addr.side_eq_of_below h₁ (by rw [e]; exact Addr.below_refl _))
  cases s <;> cases hσ : σ w <;> simp only [comps, hσ, List.mem_append]
  · rw [comps_child_top σ a w .l]
    exact .inl (List.mem_map_of_mem hp)
  · exact .inl (by rw [hother a .l .r (by decide) p hp]; exact hp)
  · exact .inr (by rw [hother b .r .l (by decide) p hp]; exact hp)
  · rw [comps_child_top σ b w .r]
    exact .inr (List.mem_map_of_mem hp)

/-- An entry's components avoid an address strictly below it, or apart from it. -/
theorem compOf_ne_of_apart {Θ : Plc} (hA : Θ.Apart) (σ : Switching) {u : Addr}
    (hu : u ∈ Θ.leaves.map Prod.snd) {t : Addr} (ht : ∀ c ∈ Θ, ¬ c.2.Below t) :
    Θ.compOf σ u ≠ t := fun e => by
  obtain ⟨c, hc, h₁, -⟩ := Plc.compOf_region hA σ hu
  exact ht c hc (e ▸ h₁)

/-- **The components of a premise placement, inside the conclusion's**, for ⊗ and for the
splitting of a net at a ⊗: the premise's top `w·s` is renamed `w`. -/
theorem compOf_tensor_premise {A B : Formula} {w : Addr} {Θ Θ' : Plc}
    (hA : Plc.Apart ((Formula.tensor A B, w) :: Θ)) (hs : Θ'.Sublist Θ) (s : Side)
    (σ : Switching) {u : Addr}
    (hu : u ∈ (Plc.leaves ((s.pick A B, w.child s) :: Θ')).map Prod.snd) :
    Plc.compOf ((Formula.tensor A B, w) :: Θ) σ u =
      topRename w (w.child s) (Plc.compOf ((s.pick A B, w.child s) :: Θ') σ u) := by
  have hA' := hA.child (a := s.pick A B) hs s
  obtain ⟨c, hc, q, hq, rfl⟩ := Plc.exists_comps σ hu
  rw [Plc.compOf_eq hA' σ hc hq]
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Plc.compOf_eq hA σ List.mem_cons_self (mem_comps_tensor s hq)
  · rw [Plc.compOf_eq hA σ (List.mem_cons_of_mem _ (hs.subset hc)) hq]
    refine (topRename_of_ne fun e => ?_).symm
    obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
    have h₁ : c.2.Below (w.child s) := by
      rcases comps_root σ c.1 c.2 c.2 q hq with h | ⟨h, -, -⟩
      · exact e ▸ h ▸ Addr.below_refl _
      · exact e ▸ h
    rcases h₁.total (Addr.below_child w s) with h₂ | h₂
    · exact (hw c (hs.subset hc)).2 h₂
    · exact (hw c (hs.subset hc)).1 h₂

/-- **The components of the premise placement of ⅋, inside the conclusion's**: the kept premise's
top is renamed `w`. -/
theorem compOf_par_premise {A B : Formula} {w : Addr} {Θ : Plc}
    (hA : Plc.Apart ((Formula.par A B, w) :: Θ)) (σ : Switching) {u : Addr}
    (hu : u ∈ (Plc.leaves ((A, w.child .l) :: (B, w.child .r) :: Θ)).map Prod.snd) :
    Plc.compOf ((Formula.par A B, w) :: Θ) σ u =
      topRename w (w.child (σ w)) (Plc.compOf ((A, w.child .l) :: (B, w.child .r) :: Θ) σ u) := by
  have hA' : Plc.Apart ((A, w.child .l) :: (B, w.child .r) :: Θ) := hA.children
  obtain ⟨c, hc, q, hq, rfl⟩ := Plc.exists_comps σ hu
  rw [Plc.compOf_eq hA' σ hc hq]
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Plc.compOf_eq hA σ List.mem_cons_self (mem_comps_par (a := A) (b := B) .l hq)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Plc.compOf_eq hA σ List.mem_cons_self (mem_comps_par (a := A) (b := B) .r hq)
  · rw [Plc.compOf_eq hA σ (List.mem_cons_of_mem _ hc) hq]
    refine (topRename_of_ne fun e => ?_).symm
    obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
    have h₁ : c.2.Below (w.child (σ w)) := by
      rcases comps_root σ c.1 c.2 c.2 q hq with h | ⟨h, -, -⟩
      · exact e ▸ h ▸ Addr.below_refl _
      · exact e ▸ h
    rcases h₁.total (Addr.below_child w (σ w)) with h₂ | h₂
    · exact (hw c hc).2 h₂
    · exact (hw c hc).1 h₂

/-! ## Exchange -/

theorem length_swapAt {α : Type} : ∀ (n : Nat) (l : List α), (swapAt n l).length = l.length
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | n + 1, _ :: l => by simp [swapAt, length_swapAt n l]

theorem swapAt_perm {α : Type} : ∀ (n : Nat) (l : List α), (swapAt n l).Perm l
  | 0, [] | 0, [_] | _ + 1, [] => List.Perm.refl _
  | 0, a :: b :: l => List.Perm.swap a b l
  | n + 1, a :: l => (swapAt_perm n l).cons a

theorem swapAt_append {α : Type} : ∀ (Γ : List α) (x y : α) (l : List α),
    swapAt Γ.length (Γ ++ x :: y :: l) = Γ ++ y :: x :: l
  | [], _, _, _ => rfl
  | a :: Γ, x, y, l => by simp [swapAt, swapAt_append Γ x y l]

theorem zip_swapAt {α β : Type} : ∀ (n : Nat) (l₁ : List α) (l₂ : List β),
    l₁.length = l₂.length → (swapAt n l₁).zip (swapAt n l₂) = swapAt n (l₁.zip l₂)
  | 0, [], [], _ | 0, [_], [_], _ | 0, _ :: _ :: _, _ :: _ :: _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | n + 1, _ :: l₁, _ :: l₂, h => by
      simp [swapAt, zip_swapAt n l₁ l₂ (by simpa using h)]
  | 0, [], _ :: _, h | 0, _ :: _, [], h | 0, [_], _ :: _ :: _, h | 0, _ :: _ :: _, [_], h
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => by simp at h

/-! ## A star is a tree -/

/-- **A star**: one cell joined to the components `as`, which are distinct. -/
theorem isTree_star (n : Addr) : ∀ (as : List Addr), as ≠ [] → as.Nodup →
    LocallyColouredGraph.IsTree
      (as.map fun a => (⟨.inl n, .inr a, 0, 0, nofun⟩ : LocallyColouredGraph.Edge (Addr ⊕ Addr)))
  | [], h, _ => absurd rfl h
  | [_], _, _ => LocallyColouredGraph.isTree_single _
  | a :: b :: as, _, hnd => by
      have ih := isTree_star n (b :: as) (List.cons_ne_nil _ _) (List.nodup_cons.1 hnd).2
      have h₁ := LocallyColouredGraph.isTree_single
        (⟨.inl n, .inr a, 0, 0, nofun⟩ : LocallyColouredGraph.Edge (Addr ⊕ Addr))
      have key := LocallyColouredGraph.IsTree.append (v := .inl n) h₁ ih
        (by simp [LocallyColouredGraph.vertices]) (by simp [LocallyColouredGraph.vertices]) ?_
      · simpa using key
      · intro x hx hx'
        simp only [LocallyColouredGraph.vertices, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rfl
        · exfalso
          simp only [LocallyColouredGraph.vertices, List.flatMap_map, List.flatMap_cons,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hx'
          rcases hx' with (h | h) | ⟨c, hc, h | h⟩ <;> simp at h
          · exact (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
          · exact (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_of_mem _ hc)

/-! ## Desequentialisation -/

theorem Plc.leaves_of_isLit : ∀ {Θ : Plc}, (∀ x ∈ Θ, IsLit x.1) → Θ.leaves = Θ
  | [], _ => rfl
  | c :: Θ, h => by
      rw [Plc.leaves_cons, litLeaves_of_isLit (h c List.mem_cons_self),
        Plc.leaves_of_isLit (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

theorem comps_of_isLit (σ : Switching) {C : Formula} (h : IsLit C) (w top : Addr) :
    comps σ C w top = [(w, top)] := by
  cases C <;> simp_all [IsLit, comps]

theorem exists_mem_zip_left {α β : Type} : ∀ {l₁ : List α} {l₂ : List β},
    l₁.length = l₂.length → ∀ {b : β}, b ∈ l₂ → ∃ a, (a, b) ∈ l₁.zip l₂
  | [], [], _, _, hb => by simp at hb
  | a :: l₁, b' :: l₂, h, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨a, by simp⟩
      · obtain ⟨a', h'⟩ := exists_mem_zip_left (l₁ := l₁) (by simpa using h) hb
        exact ⟨a', List.mem_cons_of_mem _ h'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

/-- **An axiom gives a star.** -/
theorem ax_covers_isTree (c : S.Cell) (ws : List Addr) (hl : ws.length = (S.concl c).length)
    (hA : Plc.Apart ((S.concl c).zip ws)) :
    Covers ((S.concl c).zip ws) [⟨c, ws⟩] ∧
      ∀ σ, (incidence ((S.concl c).zip ws) [⟨c, ws⟩] σ).IsTree := by
  have hlit : ∀ x ∈ (S.concl c).zip ws, IsLit x.1 := fun x hx =>
    S.concl_lit c x.1 (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1
  have hleaves := Plc.leaves_of_isLit hlit
  have hsnd : ((S.concl c).zip ws).map Prod.snd = ws := List.map_snd_zip (by omega)
  refine ⟨⟨fun c' hc' => by simp at hc'; subst hc'; exact hl, ?_⟩, fun σ => ?_⟩
  · rw [hleaves]
    simp [PCell.leaves]
  · have hnd : ws.Nodup := by
      have := hA.leaves_nodup
      rwa [hleaves, hsnd] at this
    have hne : ws ≠ [] := fun e => by
      rw [e] at hl
      exact S.concl_ne c (List.eq_nil_of_length_eq_zero hl.symm)
    have hcomp : ∀ a ∈ ws, Plc.compOf ((S.concl c).zip ws) σ a = a := by
      intro a ha
      obtain ⟨C, hC⟩ := exists_mem_zip_left hl.symm ha
      have := Plc.compOf_eq hA σ hC (p := (a, a))
        (by rw [comps_of_isLit σ (hlit _ hC)]; exact List.mem_singleton_self _)
      exact this
    have e : incidence ((S.concl c).zip ws) [⟨c, ws⟩] σ =
        ws.map fun a => (⟨.inl (PCell.name ⟨c, ws⟩), .inr a, 0, 0, nofun⟩ :
          LocallyColouredGraph.Edge (Addr ⊕ Addr)) := by
      simp only [incidence, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.map_congr_left fun a ha =>
        LocallyColouredGraph.Edge.ext' rfl (congrArg Sum.inr (hcomp a ha)) rfl rfl
    rw [e]
    exact isTree_star _ ws hne hnd

/-! ## The steps of desequentialisation -/

theorem CDeriv.cellsAt_ax (c : S.Cell) (ws : List Addr) :
    (CDeriv.ax c).cellsAt ws = [⟨c, ws⟩] := rfl

theorem CDeriv.cellsAt_par {A B : Formula} {Γ : List Formula} (d : CDeriv S (A :: B :: Γ))
    (w : Addr) (ws : List Addr) :
    (CDeriv.par d).cellsAt (w :: ws) = d.cellsAt (w.child .l :: w.child .r :: ws) := rfl

theorem CDeriv.cellsAt_tensor {A B : Formula} {Γ Δ : List Formula} (d : CDeriv S (A :: Γ))
    (d' : CDeriv S (B :: Δ)) (w : Addr) (ws : List Addr) :
    (CDeriv.tensor d d').cellsAt (w :: ws) =
      d.cellsAt (w.child .l :: ws.take Γ.length) ++ d'.cellsAt (w.child .r :: ws.drop Γ.length) :=
  rfl

theorem CDeriv.cellsAt_exch (Γ : List Formula) {A B : Formula} {Δ : List Formula}
    (d : CDeriv S (Γ ++ A :: B :: Δ)) (ws : List Addr) :
    (CDeriv.exch Γ d).cellsAt ws = d.cellsAt (swapAt Γ.length ws) := rfl

theorem leaf_mem_cellAddrs {Θ : Plc} {cells : List (PCell S)} (hcov : Covers Θ cells) {u : Addr}
    (hu : u ∈ Θ.leaves.map Prod.snd) : ∃ p ∈ cellAddrs cells, p.2 = u := by
  obtain ⟨c, hc, hu⟩ := List.mem_flatMap.1 (hcov.addrs_perm.symm.subset hu)
  exact ⟨(c.name, u), mem_cellAddrs.2 ⟨c, hc, rfl, hu⟩, rfl⟩

theorem cellAddrs_leaf {Θ : Plc} {cells : List (PCell S)} (hcov : Covers Θ cells)
    {p : Addr × Addr} (hp : p ∈ cellAddrs cells) : p.2 ∈ Θ.leaves.map Prod.snd := by
  obtain ⟨c, hc, -, h⟩ := mem_cellAddrs.1 hp
  exact hcov.mem_leaf hc h

/-- A component that no entry is below is not a vertex of an incidence multigraph. -/
theorem not_inr_mem_incidence {Θ : Plc} {cells : List (PCell S)} (hA : Θ.Apart)
    (hcov : Covers Θ cells) (σ : Switching) {t : Addr} (ht : ∀ c ∈ Θ, ¬ c.2.Below t) :
    Sum.inr t ∉ (incidence Θ cells σ).vertices := fun hx => by
  obtain ⟨p, hp, h | h⟩ := mem_incidence_vertices hx
  · exact Sum.inr_ne_inl h
  · exact compOf_ne_of_apart hA σ (cellAddrs_leaf hcov hp) ht (Sum.inr.inj h).symm

theorem renameC_inj {G : LocallyColouredGraph (Addr ⊕ Addr)} {t x : Addr}
    (ht : Sum.inr t ∉ G.vertices) :
    ∀ a ∈ G.vertices, ∀ b ∈ G.vertices,
      renameC (topRename t x) a = renameC (topRename t x) b → a = b := by
  intro a ha b hb e
  cases a with
  | inl a => cases b with
    | inl b => simpa [renameC] using e
    | inr b => simp [renameC] at e
  | inr a => cases b with
    | inl b => simp [renameC] at e
    | inr b =>
        simp only [renameC, Sum.map_inr, Sum.inr.injEq, topRename] at e ⊢
        by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ↓reduceIte] at e
        · rw [hax, hbx]
        · exact absurd (e ▸ hb) ht
        · exact absurd (e.symm ▸ ha) ht
        · exact e

/-- An incidence multigraph's component `t`, renamed, is a vertex. -/
theorem inr_mem_incidence_of_comps {Θ : Plc} {cells : List (PCell S)} (hA : Θ.Apart)
    (hcov : Covers Θ cells) (σ : Switching) {c : Formula × Addr} (hc : c ∈ Θ) :
    Sum.inr c.2 ∈ (incidence Θ cells σ).vertices := by
  obtain ⟨q, hq, e⟩ := exists_comps_top σ c.1 c.2 c.2
  have hleaf : q.1 ∈ Θ.leaves.map Prod.snd := by
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (mem_comps_leaf hq)
    exact List.mem_map.2 ⟨x, Plc.mem_leaves.2 ⟨c, hc, hx⟩, hx'⟩
  obtain ⟨p, hp, hp2⟩ := leaf_mem_cellAddrs hcov hleaf
  have := (inl_mem_incidence_vertices (Θ := Θ) (σ := σ) hp).2
  rwa [hp2, Plc.compOf_eq hA σ hc hq, e] at this

/-- **The ⅋ step.** -/
theorem par_covers_isTree {A B : Formula} {w : Addr} {Θ : Plc} {cells : List (PCell S)}
    (hA : Plc.Apart ((Formula.par A B, w) :: Θ))
    (ih : Covers ((A, w.child .l) :: (B, w.child .r) :: Θ) cells ∧
      ∀ σ, (incidence ((A, w.child .l) :: (B, w.child .r) :: Θ) cells σ).IsTree) :
    Covers ((Formula.par A B, w) :: Θ) cells ∧
      ∀ σ, (incidence ((Formula.par A B, w) :: Θ) cells σ).IsTree := by
  have hA' : Plc.Apart ((A, w.child .l) :: (B, w.child .r) :: Θ) := hA.children
  have hleaves : Plc.leaves ((Formula.par A B, w) :: Θ) =
      Plc.leaves ((A, w.child .l) :: (B, w.child .r) :: Θ) := by
    simp [Plc.leaves_cons, litLeaves, List.append_assoc]
  refine ⟨⟨ih.1.1, hleaves ▸ ih.1.2⟩, fun σ => ?_⟩
  rw [incidence_rename (Θ := (A, w.child .l) :: (B, w.child .r) :: Θ) (σ := σ)
    (topRename w (w.child (σ w)))
    (fun p hp => compOf_par_premise hA σ (cellAddrs_leaf ih.1 hp))]
  refine LocallyColouredGraph.IsTree.map (renameC_inj (not_inr_mem_incidence hA' ih.1 σ ?_))
    (ih.2 σ)
  intro c hc
  obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Addr.not_child_below w .l
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Addr.not_child_below w .r
  · exact (hw c hc).2

/-- **The ⊗ step.** -/
theorem tensor_covers_isTree {A B : Formula} {w : Addr} {Θ₁ Θ₂ : Plc}
    {cells₁ cells₂ : List (PCell S)} (hA : Plc.Apart ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)))
    (ih₁ : Covers ((A, w.child .l) :: Θ₁) cells₁ ∧
      ∀ σ, (incidence ((A, w.child .l) :: Θ₁) cells₁ σ).IsTree)
    (ih₂ : Covers ((B, w.child .r) :: Θ₂) cells₂ ∧
      ∀ σ, (incidence ((B, w.child .r) :: Θ₂) cells₂ σ).IsTree) :
    Covers ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂) ∧
      ∀ σ, (incidence ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂) σ).IsTree := by
  have hA₁ : Plc.Apart ((A, w.child .l) :: Θ₁) := hA.child (List.sublist_append_left _ _) .l
  have hA₂ : Plc.Apart ((B, w.child .r) :: Θ₂) := hA.child (List.sublist_append_right _ _) .r
  -- the two premise placements, side by side
  have hA₁₂ : Plc.Apart (((A, w.child .l) :: Θ₁) ++ ((B, w.child .r) :: Θ₂)) :=
    (hA.children (a := A) (b := B)).perm (List.Perm.cons _ List.perm_middle.symm)
  have hleaves : (Plc.leaves ((A, w.child .l) :: Θ₁) ++ Plc.leaves ((B, w.child .r) :: Θ₂)).Perm
      (Plc.leaves ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂))) := by
    simp only [Plc.leaves_cons, Plc.leaves_append, litLeaves, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  refine ⟨⟨fun c hc => ?_, ?_⟩, fun σ => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact ih₁.1.1 c hc
    · exact ih₂.1.1 c hc
  · rw [List.flatMap_append]
    exact (ih₁.1.2.append ih₂.1.2).trans hleaves
  · have e : incidence ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (cells₁ ++ cells₂) σ =
        incidence ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) cells₁ σ ++
          incidence ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) cells₂ σ := by
      simp only [incidence, List.flatMap_append]
    rw [e, incidence_rename (Θ := (A, w.child .l) :: Θ₁) (σ := σ) (topRename w (w.child .l))
        (fun p hp => compOf_tensor_premise hA (List.sublist_append_left _ _) .l σ
          (cellAddrs_leaf ih₁.1 hp)),
      incidence_rename (Θ := (B, w.child .r) :: Θ₂) (σ := σ) (topRename w (w.child .r))
        (fun p hp => compOf_tensor_premise hA (List.sublist_append_right _ _) .r σ
          (cellAddrs_leaf ih₂.1 hp))]
    obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
    have hfree : ∀ (s : Side) (E : Formula) (Θ' : Plc), Θ'.Sublist (Θ₁ ++ Θ₂) →
        ∀ c ∈ (E, w.child s) :: Θ', ¬ c.2.Below w := by
      intro s E Θ' hs c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Addr.not_child_below w s
      · exact (hw c (hs.subset hc)).2
    refine LocallyColouredGraph.IsTree.append (v := .inr w)
      (LocallyColouredGraph.IsTree.map (renameC_inj (not_inr_mem_incidence hA₁ ih₁.1 σ
        (hfree .l A Θ₁ (List.sublist_append_left _ _)))) (ih₁.2 σ))
      (LocallyColouredGraph.IsTree.map (renameC_inj (not_inr_mem_incidence hA₂ ih₂.1 σ
        (hfree .r B Θ₂ (List.sublist_append_right _ _)))) (ih₂.2 σ)) ?_ ?_ ?_
    · rw [LocallyColouredGraph.vertices_map]
      have := List.mem_map_of_mem (f := renameC (topRename w (w.child .l)))
        (inr_mem_incidence_of_comps hA₁ ih₁.1 σ (c := (A, w.child .l)) List.mem_cons_self)
      simpa [renameC, topRename] using this
    · rw [LocallyColouredGraph.vertices_map]
      have := List.mem_map_of_mem (f := renameC (topRename w (w.child .r)))
        (inr_mem_incidence_of_comps hA₂ ih₂.1 σ (c := (B, w.child .r)) List.mem_cons_self)
      simpa [renameC, topRename] using this
    · intro x hx₁ hx₂
      rw [LocallyColouredGraph.vertices_map] at hx₁ hx₂
      obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨y₂, hy₂, e₂⟩ := List.mem_map.1 hx₂
      obtain ⟨p₁, hp₁, h₁ | h₁⟩ := mem_incidence_vertices hy₁ <;>
        obtain ⟨p₂, hp₂, h₂ | h₂⟩ := mem_incidence_vertices hy₂ <;> subst h₁ <;> subst h₂ <;>
        simp only [renameC, Sum.map_inl, Sum.map_inr, id, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq] at e₂ ⊢
      · -- two cells with one name, one on each side
        exfalso
        obtain ⟨c₁, hc₁, hn₁, -⟩ := mem_cellAddrs.1 hp₁
        obtain ⟨c₂, hc₂, hn₂, -⟩ := mem_cellAddrs.1 hp₂
        have hu₁ := ih₁.1.mem_leaf hc₁ (PCell.name_mem (ih₁.1.addrs_ne_nil hc₁))
        have hu₂ := ih₂.1.mem_leaf hc₂ (PCell.name_mem (ih₂.1.addrs_ne_nil hc₂))
        have hnd := hA₁₂.leaves_nodup
        rw [Plc.leaves_append, List.map_append, List.nodup_append] at hnd
        exact hnd.2.2 _ hu₁ _ hu₂ (by rw [← hn₁, ← hn₂, e₂])
      · -- two components, one on each side
        by_cases hr₁ : Plc.compOf ((A, w.child .l) :: Θ₁) σ p₁.2 = w.child .l
        · simp [topRename, hr₁]
        by_cases hr₂ : Plc.compOf ((B, w.child .r) :: Θ₂) σ p₂.2 = w.child .r
        · rw [← e₂]
          simp [topRename, hr₂]
        exfalso
        rw [topRename_of_ne hr₁, topRename_of_ne hr₂] at e₂
        obtain ⟨c₁, hc₁, hb₁, -⟩ := Plc.compOf_region hA₁ σ (cellAddrs_leaf ih₁.1 hp₁)
        obtain ⟨c₂, hc₂, hb₂, -⟩ := Plc.compOf_region hA₂ σ (cellAddrs_leaf ih₂.1 hp₂)
        rw [e₂] at hb₂
        have := hA₁₂.eq_of_below (List.mem_append_left _ hc₁) (List.mem_append_right _ hc₂) hb₁ hb₂
        subst this
        exact (List.nodup_append.1 hA₁₂.nodup).2.2 _ hc₁ _ hc₂ rfl

/-- **The exchange step**: a permuted placement has the same cells and incidence multigraphs. -/
theorem perm_covers_isTree {Θ Θ' : Plc} {cells : List (PCell S)} (hA : Θ.Apart) (hp : Θ.Perm Θ')
    (ih : Covers Θ cells ∧ ∀ σ, (incidence Θ cells σ).IsTree) :
    Covers Θ' cells ∧ ∀ σ, (incidence Θ' cells σ).IsTree := by
  have hA' := hA.perm hp
  refine ⟨⟨ih.1.1, ih.1.2.trans (hp.flatMap_right _)⟩, fun σ => ?_⟩
  rw [incidence_congr (Θ := Θ) (σ := σ) fun p hp' => ?_]
  · exact ih.2 σ
  · obtain ⟨c, hc, q, hq, e⟩ := Plc.exists_comps σ (cellAddrs_leaf ih.1 hp')
    rw [← e, Plc.compOf_eq hA σ hc hq, Plc.compOf_eq hA' σ (hp.subset hc) hq]

theorem zip_append_take_drop {α β : Type} (l₁ l₂ : List α) (ws : List β)
    (h : l₁.length ≤ ws.length) :
    (l₁ ++ l₂).zip ws = l₁.zip (ws.take l₁.length) ++ l₂.zip (ws.drop l₁.length) := by
  conv => lhs; rw [← List.take_append_drop l₁.length ws]
  exact List.zip_append (by simp; omega)

/-- **Desequentialisation**, by induction on the derivation: the cells of a derivation cover its
placement, and every switching's incidence multigraph is a tree. -/
theorem cellsAt_covers_isTree : ∀ {Γ : List Formula} (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → Plc.Apart (Γ.zip ws) →
      Covers (Γ.zip ws) (d.cellsAt ws) ∧ ∀ σ, (incidence (Γ.zip ws) (d.cellsAt ws) σ).IsTree
  | _, .ax c, ws, hl, hA => ax_covers_isTree c ws hl hA
  | _, .par _, [], hl, _ => by simp at hl
  | _, .par (A := A) (B := B) (Γ := Γ) d, w :: ws, hl, hA => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hA' : Plc.Apart ((A :: B :: Γ).zip (w.child .l :: w.child .r :: ws)) :=
        (show Plc.Apart ((Formula.par A B, w) :: Γ.zip ws) from hA).children
      exact par_covers_isTree hA
        (cellsAt_covers_isTree d (w.child .l :: w.child .r :: ws) (by simp [hl]) hA')
  | _, .tensor _ _, [], hl, _ => by simp at hl
  | _, .tensor (A := A) (B := B) (Γ := Γ₁) (Δ := Γ₂) d₁ d₂, w :: ws, hl, hA => by
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_append] at hl
      have hz := zip_append_take_drop Γ₁ Γ₂ ws (by omega)
      have hA₀ : Plc.Apart ((Formula.tensor A B, w) ::
          (Γ₁.zip (ws.take Γ₁.length) ++ Γ₂.zip (ws.drop Γ₁.length))) := by
        rw [← hz]
        exact hA
      have ih₁ := cellsAt_covers_isTree d₁ (w.child .l :: ws.take Γ₁.length)
        (by simp; omega) (hA₀.child (List.sublist_append_left _ _) .l)
      have ih₂ := cellsAt_covers_isTree d₂ (w.child .r :: ws.drop Γ₁.length)
        (by simp; omega) (hA₀.child (List.sublist_append_right _ _) .r)
      have := tensor_covers_isTree hA₀ ih₁ ih₂
      rw [List.zip_cons_cons, hz]
      exact this
  | _, .exch Γ₀ (A := A) (B := B) (Δ := Δ) d, ws, hl, hA => by
      have hl' : (swapAt Γ₀.length ws).length = (Γ₀ ++ A :: B :: Δ).length := by
        rw [length_swapAt, hl]
        simp
      have hz : (Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws) =
          swapAt Γ₀.length ((Γ₀ ++ B :: A :: Δ).zip ws) := by
        rw [← swapAt_append Γ₀ B A Δ, zip_swapAt _ _ _ hl.symm]
      have hp : ((Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws)).Perm ((Γ₀ ++ B :: A :: Δ).zip ws) :=
        hz ▸ swapAt_perm _ _
      have ih := cellsAt_covers_isTree d (swapAt Γ₀.length ws) hl' (hA.perm hp.symm)
      exact perm_covers_isTree (hA.perm hp.symm) hp ih

/-- **Derivations give correct, connected nets** (desequentialisation). -/
def Desequentialises : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → Plc.Apart (Γ.zip ws) →
      Covers (Γ.zip ws) (d.cellsAt ws) ∧ Correct (Γ.zip ws) (d.cellsAt ws) ∧
        Connected (Γ.zip ws) (d.cellsAt ws)

/-- **Desequentialisation**: every derivation's cells cover its placement, and form a
correct, connected net. -/
theorem desequentialises_cells : Desequentialises := by
  intro S Γ d ws hl hA
  obtain ⟨hcov, htree⟩ := cellsAt_covers_isTree d ws hl hA
  exact ⟨hcov, fun σ => (htree σ).2.1, fun σ => (htree σ).2.2⟩

/-- **Derivations give correct, connected nets** (desequentialisation). -/
theorem desequentialises : Desequentialises := desequentialises_cells

end TranscendentalSyntax.MLL.CellNets
