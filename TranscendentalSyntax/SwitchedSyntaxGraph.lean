import TranscendentalSyntax.LocatedSoundness

/-!
# The switched syntax forest on named vertices, and the bridge from `CorrectMIX`

Graph theory for #58's C3 sequentialisation gate (`Sequentialisation`). Nothing here uses the
semantics: no constellation, execution, behaviour or basis. The graphs are the library's switching
graphs (`ProofStructure.switching`: ES2022 Def 4.23's correctness hypergraphs with each par link
reduced to the edge to its chosen premise, and conclusion hyperedges omitted), read on the
vertices' names, the sequent addresses of #216, at any placement of formulas (#321's
`Placement`).

- **Paths and forests** (`Conn`, `EdgeForest`). `EdgeForest E` says: removing every copy of an
  edge, in either direction, disconnects its two ends. That is acyclicity for an edge list with no
  repeated unoriented edge, and it detects loops; it does **not** detect two parallel copies of a
  non-loop edge (`[(u, v), (v, u)]` satisfies it). It is a simple-edge predicate, not a multigraph
  forest. The theorems here only derive it from the library's switching-graph acyclicity, which is
  the stronger multigraph condition (`ProofLikeStructure.acyclic_of_correctMIX`), and only use it in
  its literal form, "removing the edge disconnects its ends" (the tensor split); so no result relies
  on it detecting parallel edges. A multigraph version over edge occurrences would be needed before
  reusing it as general graph theory, e.g. for the general splitting lemma.
- **The switched syntax forest of a placement** (`treeEdges`, `placedEdges`): each ⊗ vertex's two
  premise edges, and each ⅋ vertex's edge to the premise that the switching `ϕ` keeps (#314's
  `kept`). A linking `L` is **acyclic at the placement** (`Acyclic`) when for every switching its
  pairs and this forest make a forest.
- **A cycle in the library's graphs** (`SwitchingGraph.hasCycle_of_avoid`): an edge whose ends are
  joined by the other edges closes a non-backtracking walk, a cycle in the sense of
  `SwitchingGraph.HasCycle`, after removing backtracking (`SwitchingGraph.exists_dPath`).
- **The bridge** (`ProofLikeStructure.acyclic_of_correctMIX`): for a linking `L` of the leaves of
  `⊢ Γ` joining dual atoms (#315's `IsLinking`, `JoinsDual`), if `structureOf Γ L` is
  `ProofStructure.CorrectMIX` then `L` is acyclic at the root placement of `Γ`. Each named edge
  is the image under the names (#216's `nameOf`) of an edge of the switching graph for the choices
  `switchingOf ϕ` (`ProofStructure.exists_edge_of_treeEdges` for the forest,
  `ProofLikeStructure.nameOf_leaf` for the axioms), and names are injective on live positions, so a
  named cycle lifts to a cycle of that switching graph.

**Scope.** One direction of the bridge, the one sequentialisation uses. Not claimed: the converse,
and ES2022 Thms 4.25 and 4.26, which ES2022 cites and the library does not prove.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

/-! ## Paths along a relation -/

/-- **Two vertices joined by a path of edges of `E`**, each traversed either way. -/
inductive Conn {V : Type} (E : V → V → Prop) : V → V → Prop
  | refl (x : V) : Conn E x x
  | fwd {x y z : V} : E x y → Conn E y z → Conn E x z
  | bwd {x y z : V} : E y x → Conn E y z → Conn E x z

namespace Conn

variable {V : Type} {E E' : V → V → Prop}

theorem trans {x y z : V} (h : Conn E x y) (h' : Conn E y z) : Conn E x z := by
  induction h with
  | refl => exact h'
  | fwd e _ ih => exact .fwd e (ih h')
  | bwd e _ ih => exact .bwd e (ih h')

theorem single {x y : V} (e : E x y) : Conn E x y := .fwd e (.refl y)

theorem single' {x y : V} (e : E y x) : Conn E x y := .bwd e (.refl y)

theorem symm {x y : V} (h : Conn E x y) : Conn E y x := by
  induction h with
  | refl => exact .refl _
  | fwd e _ ih => exact ih.trans (single' e)
  | bwd e _ ih => exact ih.trans (single e)

theorem mono (hE : ∀ x y, E x y → E' x y) {x y : V} (h : Conn E x y) : Conn E' x y := by
  induction h with
  | refl => exact .refl _
  | fwd e _ ih => exact .fwd (hE _ _ e) ih
  | bwd e _ ih => exact .bwd (hE _ _ e) ih

/-- **A property kept along every edge is kept along paths.** -/
theorem invariant {P : V → Prop} (hP : ∀ x y, E x y → (P x ↔ P y)) {x y : V} (h : Conn E x y)
    (hx : P x) : P y := by
  induction h with
  | refl => exact hx
  | fwd e _ ih => exact ih ((hP _ _ e).mp hx)
  | bwd e _ ih => exact ih ((hP _ _ e).mpr hx)

end Conn

/-! ## Forests of edges -/

/-- Links, or edges, between sequent addresses. -/
abbrev Links := List (SequentVertex × SequentVertex)

/-- **The edges of `E` other than `e`**, in either direction. -/
def Without (E : Links) (e : SequentVertex × SequentVertex) (x y : SequentVertex) : Prop :=
  (x, y) ∈ E ∧ (x, y) ≠ e ∧ (y, x) ≠ e

/-- **Removing any edge of `E` disconnects its ends**: every copy of the edge, in either direction,
is removed. Loops count as cycles; two parallel copies of a non-loop edge do not, so this is
acyclicity only for edge lists with no repeated unoriented edge (see the module overview). -/
def EdgeForest (E : Links) : Prop :=
  ∀ e ∈ E, ¬ Conn (Without E e) e.1 e.2

theorem EdgeForest.mono {E E' : Links} (hs : ∀ e ∈ E', e ∈ E) (h : EdgeForest E) :
    EdgeForest E' := fun e he hc =>
  h e (hs e he) (hc.mono fun _ _ ⟨m, n₁, n₂⟩ => ⟨hs _ m, n₁, n₂⟩)

/-! ## The switched syntax forest of a placement -/

/-- **The edges of the syntax tree of `C` at `w`, switched by `ϕ`**: a tensor's two premise
edges, and a par's edge to the premise `ϕ` keeps (#314's `kept`). -/
def treeEdges (ϕ : Switching) : Formula → SequentVertex → Links
  | .atom _, _ => []
  | .negAtom _, _ => []
  | .tensor A B, w => (w, child w .left) :: (w, child w .right) ::
      (treeEdges ϕ A (child w .left) ++ treeEdges ϕ B (child w .right))
  | .par A B, w => (w, child w (kept ϕ w)) ::
      (treeEdges ϕ A (child w .left) ++ treeEdges ϕ B (child w .right))

/-- **The switched syntax forest of a placement.** -/
def placedEdges (ϕ : Switching) (Θ : Placement) : Links :=
  Θ.flatMap fun c => treeEdges ϕ c.1 c.2

/-- **A linking is acyclic at a placement**: for every switching `ϕ`, the linking's pairs and the
placement's syntax forest switched by `ϕ` make a forest. -/
def Acyclic (Θ : Placement) (L : Links) : Prop :=
  ∀ ϕ : Switching, EdgeForest (L ++ placedEdges ϕ Θ)

theorem mem_placedEdges {ϕ : Switching} {Θ : Placement} {f : SequentVertex × SequentVertex} :
    f ∈ placedEdges ϕ Θ ↔ ∃ c ∈ Θ, f ∈ treeEdges ϕ c.1 c.2 := by
  simp [placedEdges]

/-- **Acyclicity passes to a sub-placement and a sub-linking.** -/
theorem Acyclic.mono {Θ Θ' : Placement} {L L' : Links} (hΘ : ∀ c ∈ Θ', c ∈ Θ)
    (hL : ∀ e ∈ L', e ∈ L) (h : Acyclic Θ L) : Acyclic Θ' L' := fun ϕ =>
  (h ϕ).mono fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (hL f hf)
    · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
      exact List.mem_append_right _ (mem_placedEdges.mpr ⟨c, hΘ c hc, hf⟩)

/-! ## Non-backtracking paths in the library's switching graphs -/

namespace SwitchingGraph

variable {n : Nat} (g : SwitchingGraph n)

/-- **An edge of `g` other than the `j`-th**, from `u` to `v`. -/
def AvoidAdj (j : Nat) (u v : Fin n) : Prop :=
  ∃ (i : Nat) (h : i < g.edges.length), i ≠ j ∧ g.edges[i] = (u, v)

/-- **A non-backtracking path** of traversals from `u` to `v`. -/
inductive DPath : Fin n → Fin n → List g.Dart → Prop
  | nil (u : Fin n) : DPath u u []
  | cons {u v : Fin n} (d : g.Dart) {ds : List g.Dart} (ht : g.tail d = u)
      (rest : DPath (g.head d) v ds) (hnb : ∀ d' ∈ ds.head?, d' ≠ g.reverse d) :
      DPath u v (d :: ds)

variable {g}

/-- **A path avoiding the `j`-th edge reduces to a non-backtracking one avoiding it.** -/
theorem exists_dPath {j : Nat} {u v : Fin n} (h : Conn (g.AvoidAdj j) u v) :
    ∃ ds, g.DPath u v ds ∧ ∀ d ∈ ds, d.1.val ≠ j := by
  have step : ∀ (d : g.Dart) {u v : Fin n}, g.tail d = u → d.1.val ≠ j →
      (∃ ds, g.DPath (g.head d) v ds ∧ ∀ d ∈ ds, d.1.val ≠ j) →
      ∃ ds, g.DPath u v ds ∧ ∀ d ∈ ds, d.1.val ≠ j := by
    intro d u v ht hj ⟨ds, hp, hds⟩
    by_cases hb : ∃ ds', ds = g.reverse d :: ds'
    · obtain ⟨ds', rfl⟩ := hb
      cases hp with
      | cons _ ht' rest _ =>
        rw [head_reverse, ht] at rest
        exact ⟨ds', rest, fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')⟩
    · refine ⟨d :: ds, .cons d ht hp ?_, ?_⟩
      · intro d' hd' e
        cases ds with
        | nil => cases hd'
        | cons x xs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd'
          subst hd' e
          exact hb ⟨xs, rfl⟩
      · intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact hj
        · exact hds d' hd'
  induction h with
  | refl u => exact ⟨[], .nil u, fun _ h => absurd h List.not_mem_nil⟩
  | @fwd x y z e _ ih =>
      obtain ⟨i, hi, hij, he⟩ := e
      exact step (⟨i, hi⟩, false) (by simp [tail, he]) hij (by simpa [head, he] using ih)
  | @bwd x y z e _ ih =>
      obtain ⟨i, hi, hij, he⟩ := e
      exact step (⟨i, hi⟩, true) (by simp [tail, he]) hij (by simpa [head, he] using ih)

theorem DPath.eq_of_nil {u v : Fin n} (h : g.DPath u v []) : u = v := by
  cases h; rfl

theorem DPath.tail_eq {u v : Fin n} {d : g.Dart} {ds : List g.Dart} (h : g.DPath u v (d :: ds)) :
    g.tail d = u := by
  cases h; assumption

theorem walk_of_dPath : ∀ {ds : List g.Dart} {d : g.Dart} {u v : Fin n},
    g.DPath u v (d :: ds) → ∃ l, g.Walk d l ∧ g.head l = v
  | [], d, _, _, .cons _ _ rest _ => by
      cases rest
      exact ⟨d, .single d, rfl⟩
  | d' :: ds, d, _, _, .cons _ _ rest hnb => by
      obtain ⟨l, hw, hl⟩ := walk_of_dPath rest
      have ht : g.tail d' = g.head d := by cases rest; assumption
      exact ⟨l, .cons ht (hnb d' rfl) hw, hl⟩

/-- **An edge whose ends are joined by the other edges closes a cycle.** -/
theorem hasCycle_of_avoid {j : Nat} (hj : j < g.edges.length)
    (h : Conn (g.AvoidAdj j) (g.edges[j]).2 (g.edges[j]).1) : g.HasCycle := by
  obtain ⟨ds, hp, hds⟩ := exists_dPath h
  let d₀ : g.Dart := (⟨j, hj⟩, false)
  have ht₀ : g.tail d₀ = (g.edges[j]).1 := rfl
  have hh₀ : g.head d₀ = (g.edges[j]).2 := rfl
  match ds, hp, hds with
  | [], hp, _ =>
      exact ⟨d₀, d₀, .single d₀, by rw [hh₀, ht₀]; exact hp.eq_of_nil⟩
  | d :: ds, hp, hds =>
      obtain ⟨l, hw, hl⟩ := walk_of_dPath hp
      have ht : g.tail d = g.head d₀ := hp.tail_eq
      refine ⟨d₀, l, .cons ht ?_ hw, by rw [hl, ht₀]⟩
      intro e
      exact hds d List.mem_cons_self (by rw [e]; rfl)

end SwitchingGraph

/-! ## The bridge from `CorrectMIX` -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- In a well-typed structure, an atom's label is atomic. -/
theorem isAtomic_label_of_isAtom {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {u : Fin n} (h : p.IsAtom u = true) : (label u).IsAtomic = true := by
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  unfold IsAtom at h
  obtain ⟨e, he, heu⟩ := List.any_eq_true.mp h
  obtain ⟨hat, hdual⟩ := hty.1.1.1 e he
  simp only [Bool.or_eq_true, beq_iff_eq] at heu
  rcases heu with rfl | rfl
  · exact hat
  · rw [hdual]
    cases h₁ : label e.1 <;> simp_all [Formula.IsAtomic, Formula.dual]

section Named

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching)
include hwf hcut hty hΓ

/-- **Each edge of the switched syntax forest names an edge of the switching graph** of the
structure's choices for `ϕ`, between live positions. -/
theorem exists_edge_of_treeEdges : ∀ (C : Formula) (w : SequentVertex), IsVertex Γ w C →
    ∀ f ∈ treeEdges ϕ C w, ∃ e ∈ (p.switching (p.switchingOf ϕ)).edges,
      e.1 ∈ p.live ∧ e.2 ∈ p.live ∧ p.nameOf e.1 = f.1 ∧ p.nameOf e.2 = f.2
  | .atom _, _, _, f, hf => by simp [treeEdges] at hf
  | .negAtom _, _, _, f, hf => by simp [treeEdges] at hf
  | .tensor A B, w, hw, f, hf => by
      have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
      simp only [treeEdges, List.mem_cons, List.mem_append] at hf
      have key : ∀ b : Branch, ∃ e ∈ (p.switching (p.switchingOf ϕ)).edges,
          e.1 ∈ p.live ∧ e.2 ∈ p.live ∧ p.nameOf e.1 = w ∧ p.nameOf e.2 = child w b := by
        intro b
        obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hw
        cases hi : p.introducer? v with
        | none =>
            have := isAtomic_label_of_isAtom hty (isAtom_of_introducer?_eq_none hwf hv hi)
            rw [hlab] at this
            cases this
        | some l =>
            obtain ⟨hl, hlp⟩ := introducer?_spec hi
            have hlive := hlinks l hl
            have hnp : p.nameOf l.principal = w := hlp ▸ nameOf_eq hname
            rcases List.mem_append.mp hl with hlt | hlq
            · refine ⟨(l.principal, l.premise b), ?_, hlive.1, ?_, hnp, ?_⟩
              · rw [switching_edges]
                simp only [List.mem_append, List.mem_flatMap, List.mem_cons]
                refine .inr (.inl (.inl ⟨l, hlt, ?_⟩))
                cases b <;> simp [BinaryLink.premise]
              · cases b
                · exact hlive.2.1
                · exact hlive.2.2
              · rw [nameOf_premise hwf hcut hty hΓ hl, hnp]
                rfl
            · simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
              have := hty.1.2 l hlq
              rw [hlp, hlab] at this
              cases this
      rcases hf with rfl | rfl | hf | hf
      · exact key .left
      · exact key .right
      · exact exists_edge_of_treeEdges A _ (isVertex_child hw rfl) f hf
      · exact exists_edge_of_treeEdges B _ (isVertex_child hw rfl) f hf
  | .par A B, w, hw, f, hf => by
      have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
      simp only [treeEdges, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hw
        cases hi : p.introducer? v with
        | none =>
            have := isAtomic_label_of_isAtom hty (isAtom_of_introducer?_eq_none hwf hv hi)
            rw [hlab] at this
            cases this
        | some l =>
            obtain ⟨hl, hlp⟩ := introducer?_spec hi
            have hlive := hlinks l hl
            have hnp : p.nameOf l.principal = w := hlp ▸ nameOf_eq hname
            rcases List.mem_append.mp hl with hlt | hlq
            · simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
              have := hty.1.1.2 l hlt
              rw [hlp, hlab] at this
              cases this
            · refine ⟨(l.principal, l.premise (kept ϕ w)), ?_, hlive.1, ?_, hnp, ?_⟩
              · rw [switching_edges]
                simp only [List.mem_append, List.mem_map]
                refine .inr (.inl (.inr ⟨(l, ϕ (p.nameOf l.principal)),
                  mem_zip_map_self _ hlq, ?_⟩))
                rw [hnp]
                unfold kept BinaryLink.chosen
                cases ϕ w <;> rfl
              · unfold kept
                cases ϕ w
                · exact hlive.2.1
                · exact hlive.2.2
              · rw [nameOf_premise hwf hcut hty hΓ hl, hnp]
                rfl
      · exact exists_edge_of_treeEdges A _ (isVertex_child hw rfl) f hf
      · exact exists_edge_of_treeEdges B _ (isVertex_child hw rfl) f hf

end Named

end ProofStructure

namespace ProofLikeStructure

variable {Γ : List Formula} {L : Links}

/-- **A leaf's position is named by the leaf** in the structure of a linking. -/
theorem nameOf_leaf (hL : IsLinking Γ L) {x : SequentVertex} (hx : x ∈ leafVertices Γ 0)
    (ha : (structureOf Γ L).IsAtom (pos Γ (vertexPos Γ 0 0 x)) = true) :
    (structureOf Γ L).nameOf (pos Γ (vertexPos Γ 0 0 x)) = x := by
  rw [ProofStructure.nameOf_eq (ProofStructure.name?_of_address (address_eq hL hx ha)), conclusions_eq,
    idxOf_roots Γ 0 0 (by omega) x hx, Nat.sub_zero]

theorem isVertex_of_mem_rootPlacement {c : Formula × SequentVertex}
    (hc : c ∈ rootPlacement Γ 0) : IsVertex Γ c.2 c.1 := by
  obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
  rw [e]
  exact ⟨c.1, by simpa using hj, by cases c.1 <;> rfl⟩

/-- **The bridge**: if the structure of a linking `L` of `⊢ Γ` that joins dual atoms is
`CorrectMIX`, then `L` is acyclic at the root placement of `Γ`. A cycle of named edges avoiding
an edge is lifted, through the names (#216), to a cycle of the library's switching graph for the
structure's choices at `ϕ` (#314's `switchingOf`). -/
theorem acyclic_of_correctMIX (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (h : (structureOf Γ L).CorrectMIX = true) : Acyclic (rootPlacement Γ 0) L := by
  intro ϕ
  have hwf := wellFormed hL
  have hcut : (structureOf Γ L).cuts = [] := cuts_eq
  have hty := wellTyped hL rfl hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Γ) = Γ := conclusions_label rfl
  have hedge : ∀ f ∈ L ++ placedEdges ϕ (rootPlacement Γ 0),
      ∃ a ∈ ((structureOf Γ L).switching ((structureOf Γ L).switchingOf ϕ)).edges,
        a.1 ∈ (structureOf Γ L).live ∧ a.2 ∈ (structureOf Γ L).live ∧
          (structureOf Γ L).nameOf a.1 = f.1 ∧ (structureOf Γ L).nameOf a.2 = f.2 := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · have hax : axiomOf Γ f ∈ (structureOf Γ L).axioms := List.mem_map_of_mem hf
      have hlive := ((ProofStructure.wellFormed_iff _).mp hwf).2.1 _ hax
      have hat : ∀ v, v = (axiomOf Γ f).1 ∨ v = (axiomOf Γ f).2 →
          (structureOf Γ L).IsAtom v = true := fun v hv => by
        unfold ProofStructure.IsAtom
        rw [List.any_eq_true]
        exact ⟨axiomOf Γ f, hax, by rcases hv with rfl | rfl <;> simp⟩
      obtain ⟨h₁, h₂⟩ := mem_leafVertices hL hf
      refine ⟨axiomOf Γ f, ?_, hlive.1, hlive.2, nameOf_leaf hL h₁ (hat _ (.inl rfl)),
        nameOf_leaf hL h₂ (hat _ (.inr rfl))⟩
      rw [ProofStructure.switching_edges]
      exact List.mem_append_left _ hax
    · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
      exact ProofStructure.exists_edge_of_treeEdges hwf hcut hty hΓ ϕ c.1 c.2
        (isVertex_of_mem_rootPlacement hc) f hf
  intro e he hc
  obtain ⟨a, ha, hl₁, hl₂, hn₁, hn₂⟩ := hedge e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have inj := fun {u v} hu hv huv => ProofStructure.nameOf_inj hwf hcut hty (v := u) (v' := v) hu hv huv
  have lift : ∀ {x y}, Conn (Without (L ++ placedEdges ϕ (rootPlacement Γ 0)) e) x y →
      ∀ u ∈ (structureOf Γ L).live, (structureOf Γ L).nameOf u = x →
        ∃ v ∈ (structureOf Γ L).live, (structureOf Γ L).nameOf v = y ∧
          Conn (((structureOf Γ L).switching ((structureOf Γ L).switchingOf ϕ)).AvoidAdj j) u v := by
    intro x y hc
    induction hc with
    | refl x => exact fun u hu hux => ⟨u, hu, hux, .refl u⟩
    | @fwd x y z hxy _ ih =>
        intro u hu hux
        obtain ⟨hm, hne₁, -⟩ := hxy
        obtain ⟨b, hb, hb₁, hb₂, hnb₁, hnb₂⟩ := hedge _ hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have hu' := inj hb₁ hu (hnb₁.trans hux.symm)
        obtain ⟨v, hv, hvz, hcv⟩ := ih _ hb₂ hnb₂
        refine ⟨v, hv, hvz, .fwd ⟨i, hi, ?_, by rw [← hu']⟩ hcv⟩
        rintro rfl
        exact hne₁ (Prod.ext (hnb₁.symm.trans hn₁) (hnb₂.symm.trans hn₂))
    | @bwd x y z hxy _ ih =>
        intro u hu hux
        obtain ⟨hm, hne₁, -⟩ := hxy
        obtain ⟨b, hb, hb₁, hb₂, hnb₁, hnb₂⟩ := hedge _ hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have hu' := inj hb₂ hu (hnb₂.trans hux.symm)
        obtain ⟨v, hv, hvz, hcv⟩ := ih _ hb₁ hnb₁
        refine ⟨v, hv, hvz, .bwd ⟨i, hi, ?_, by rw [← hu']⟩ hcv⟩
        rintro rfl
        exact hne₁ (Prod.ext (hnb₁.symm.trans hn₁) (hnb₂.symm.trans hn₂))
  obtain ⟨v, hv, hvn, hcv⟩ := lift hc _ hl₁ hn₁
  have hv' := inj hv hl₂ (hvn.trans hn₂.symm)
  subst hv'
  exact (ProofStructure.correctMIX_iff.mp h).2 _ (ProofStructure.switchingOf_length ϕ)
    (SwitchingGraph.hasCycle_of_avoid hj hcv.symm)

end ProofLikeStructure

end TranscendentalSyntax.MLL
