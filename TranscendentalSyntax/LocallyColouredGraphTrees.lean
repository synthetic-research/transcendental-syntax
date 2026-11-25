import TranscendentalSyntax.LocallyColouredGraphs

/-!
# Trees of locally coloured graphs: renaming, gluing, cutting

General facts about the trees of `LocallyColouredGraphs` (`LocallyColouredGraph.IsTree`: at least
one edge, no cycle, and connected, the colours ignored), the ones that a sequentialisation of cell
nets uses. They are standard graph theory, proved here for lists of edges, so that parallel edges
are kept apart by their positions. Nothing here mentions formulas, partitions or the semantics:
vertices are any type.

- **Renaming** (`map`, `IsTree.map`): the ends of each edge renamed by `f`, the colours kept. `f`
  must keep the two ends of each edge apart, since an edge is not a loop. Renaming a tree
  injectively on its vertices gives a tree. `length_map`, `getElem_map_ends` and `vertices_map`
  compute a renaming.
- **One edge** (`isTree_single`) is a tree.
- **Gluing** (`IsTree.append`): two trees that share exactly one vertex, glued there, form a tree.
- **Cutting** (`IsTree.filter`): in a tree, the edges that satisfy `p`, if there is one, form a
  tree when the only vertex they may share with the other edges is `v`. Connectedness: send every
  vertex outside them to `v`; a walk in the tree becomes a walk among them, each step on the other
  side staying at `v`.
- **A closed trail of positive length gives a cycle** (`exists_isCycle_of_closed`): cut it at two
  traversals with one tail, and repeat. The statement gives a cycle of the graph only; that the
  proof cuts it out of the trail as a contiguous part is not part of the statement.

**Proofs.** Acyclicity goes along maps of edges that move the ends of each edge by a vertex map:
cycles go forward along a map injective on edges and on vertices, and come back along one
injective on vertices. For gluing, a cycle with edges of both trees changes trees twice around the
cycle, each time at a vertex of both, which is `v`, so it leaves `v` twice: its tails are not
distinct. The helper lemmas (chains of traversals, reachability, maps of edges) are private, so
that their names cannot clash with those of the other modules on these graphs.

**The fragment, and its degenerate cases.** A graph of `LocallyColouredGraphs` is a list of edges,
each with two distinct ends, and its vertices are the ends of its edges (`vertices`, a list that
may repeat). So these are the trees of the edge-supported, total-edge, loopless fragment of DLTV's
graphs: there is no separate set of vertices, and no isolated vertex. `IsTree` asks for an edge, so
the tree with one vertex and no edge is not represented, and every tree here has an edge:
`isTree_single` is the smallest, and `IsTree.filter` asks that some edge satisfy `p`. These are not
the trees of every finite graph, and nothing here claims that they are.

**Its place.** Supporting lemmas (role S) in the main library: the tree infrastructure of the
sequentialisation of cell nets (#58, C3; promotion package 5, PRs D and E). Renaming and gluing
build the trees of desequentialised nets, and cutting and closed trails serve the splitting and
the colouring of the sequentialisation. Those PRs import this module, and not the partition bridge
`PartitionTreeGraph`, an adapter that does not use it. Until PR D imports this module, no module
does, so the root `TranscendentalSyntax.lean` lists it, an S module, by exemption
(`docs/module-roles.tsv`).

**Sources.** Standard graph theory, which Di Guardia, Laurent, Tortora de Falco and Vaux Auclair,
*Yeo's Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1 (DLTV), the source of `LocallyColouredGraphs`, do not state. The proofs are our
own.

**Changes from the research proofs.** The research module `TranscendentalSyntax/LocalYeoTrees.lean`
of branch `research/c3-cell-nets` at 59f08f1, whole, unchanged but for the names:
- `LocalYeo.CGraph` is `LocallyColouredGraph`, and `LocalYeo.CEdge` is
  `LocallyColouredGraph.Edge`;
- the namespace is `TranscendentalSyntax.MLL`, for the research
  `TranscendentalSyntax.MLL.LocalYeo`, so `LocalYeo.CGraph.IsTree.append` is
  `LocallyColouredGraph.IsTree.append`, and so on.

Five lines that the longer names took past 100 characters are wrapped differently.
-/

namespace TranscendentalSyntax.MLL

namespace LocallyColouredGraph

variable {V W : Type}

/-! ## Chains of traversals -/

section Chains

variable {δ ν δ' ν' : Type} {tl hd : δ → ν} {Back : δ → δ → Prop}
  {tl' hd' : δ' → ν'} {Back' : δ' → δ' → Prop}

/-- A chain, read position by position. -/
private theorem dartChain_iff_getElem : ∀ {l : List δ}, DartChain tl hd Back l ↔
    ∀ (k : Nat) (hk : k + 1 < l.length), tl l[k + 1] = hd l[k] ∧ ¬ Back l[k] l[k + 1]
  | [] => ⟨fun _ _ hk => absurd hk (by simp), fun _ => .nil⟩
  | [a] => ⟨fun _ _ hk => absurd hk (by simp), fun _ => .single a⟩
  | a :: b :: l => by
      constructor
      · intro h
        cases h with
        | cons chain forward rest =>
          intro k hk
          cases k with
          | zero => exact ⟨chain, forward⟩
          | succ k =>
            exact (dartChain_iff_getElem.mp rest) k (by simp only [List.length_cons] at hk ⊢; omega)
      · intro h
        exact .cons (h 0 (by simp)).1 (h 0 (by simp)).2
          (dartChain_iff_getElem.mpr fun k hk => h (k + 1) (by
            simp only [List.length_cons] at hk ⊢; omega))

/-- A chain along a map of traversals that keeps consecutive traversals consecutive. -/
private theorem chain_map {g : δ → δ'}
    (hg : ∀ a b, tl b = hd a → ¬ Back a b → tl' (g b) = hd' (g a) ∧ ¬ Back' (g a) (g b)) :
    ∀ {l : List δ}, DartChain tl hd Back l → DartChain tl' hd' Back' (l.map g)
  | [], _ => .nil
  | [a], _ => .single (g a)
  | a :: b :: _, .cons chain forward rest =>
      .cons (hg a b chain forward).1 (hg a b chain forward).2 (chain_map hg rest)

/-- A chain back along a map of traversals that reflects consecutive traversals. -/
private theorem chain_of_map {g : δ → δ'}
    (hg : ∀ a b, tl' (g b) = hd' (g a) → ¬ Back' (g a) (g b) → tl b = hd a ∧ ¬ Back a b) :
    ∀ {l : List δ}, DartChain tl' hd' Back' (l.map g) → DartChain tl hd Back l
  | [], _ => .nil
  | [a], _ => .single a
  | a :: b :: l, h => by
      have h' : DartChain tl' hd' Back' (g a :: g b :: l.map g) := h
      cases h' with
      | cons chain forward rest =>
        exact .cons (hg a b chain forward).1 (hg a b chain forward).2 (chain_of_map hg rest)

/-- A chain that starts with a traversal satisfying `Q` and has one that does not has a
traversal satisfying `Q` followed by one that does not. -/
private theorem chain_switch_head {Q : δ → Prop} : ∀ {l : List δ},
    DartChain tl hd Back l → ∀ (hne : l ≠ []), Q (l.head hne) → ∀ y ∈ l, ¬ Q y →
      ∃ a ∈ l, ∃ b ∈ l, Q a ∧ ¬ Q b ∧ tl b = hd a
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | [c], _, _, hc, y, hy, hny => by
      rw [List.mem_singleton] at hy
      subst hy
      exact absurd hc hny
  | c :: c' :: cs, .cons chain _ rest, _, hc, y, hy, hny => by
      by_cases hc' : Q c'
      · have hy' : y ∈ c' :: cs := by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hc hny
          · exact hy
        obtain ⟨a, ha, b, hb, h⟩ :=
          chain_switch_head rest (List.cons_ne_nil _ _) hc' y hy' hny
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩
      · exact ⟨c, List.mem_cons_self, c', List.mem_cons_of_mem _ List.mem_cons_self, hc, hc',
          chain⟩

/-- A chain that ends with a traversal not satisfying `Q` and has one that does has a
traversal satisfying `Q` followed by one that does not. -/
private theorem chain_switch_last {Q : δ → Prop} : ∀ {l : List δ},
    DartChain tl hd Back l → ∀ x ∈ l, Q x → ∀ (hne : l ≠ []), ¬ Q (l.getLast hne) →
      ∃ a ∈ l, ∃ b ∈ l, Q a ∧ ¬ Q b ∧ tl b = hd a
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | [c], _, x, hx, hQx, _, hl => by
      rw [List.mem_singleton] at hx
      subst hx
      exact absurd hQx hl
  | c :: c' :: cs, .cons chain _ rest, x, hx, hQx, _, hl => by
      have hl' : ¬ Q ((c' :: cs).getLast (List.cons_ne_nil _ _)) := by
        rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hl
      by_cases hc' : Q c'
      · obtain ⟨a, ha, b, hb, h⟩ :=
          chain_switch_last rest c' List.mem_cons_self hc' _ hl'
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩
      · by_cases hc : Q c
        · exact ⟨c, List.mem_cons_self, c', List.mem_cons_of_mem _ List.mem_cons_self, hc, hc',
            chain⟩
        · have hx' : x ∈ c' :: cs := by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact absurd hQx hc
            · exact hx
          obtain ⟨a, ha, b, hb, h⟩ := chain_switch_last rest x hx' hQx _ hl'
          exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩

/-- **Around a closed chain** with traversals that satisfy `Q` and traversals that do not, some
traversal satisfying `Q` is followed by one that does not. -/
private theorem chain_switch_closed {Q : δ → Prop} {l : List δ}
    (hc : DartChain tl hd Back l) (hne : l ≠ []) (hcl : hd (l.getLast hne) = tl (l.head hne))
    {x y : δ} (hx : x ∈ l) (hQx : Q x) (hy : y ∈ l) (hQy : ¬ Q y) :
    ∃ a ∈ l, ∃ b ∈ l, Q a ∧ ¬ Q b ∧ tl b = hd a := by
  by_cases hl : Q (l.getLast hne)
  · by_cases h0 : Q (l.head hne)
    · exact chain_switch_head hc hne h0 y hy hQy
    · exact ⟨_, List.getLast_mem hne, _, List.head_mem hne, hl, h0, hcl.symm⟩
  · exact chain_switch_last hc x hx hQx hne hl

end Chains

/-- Two members of a list with the same image under a map without repetitions are equal. -/
private theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, e => by
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with ha₁ | ha₁ <;> rcases List.mem_cons.mp hb with hb₁ | hb₁
      · exact ha₁.trans hb₁.symm
      · subst ha₁
        exact (h.1 (e ▸ List.mem_map_of_mem hb₁)).elim
      · subst hb₁
        exact (h.1 (e.symm ▸ List.mem_map_of_mem ha₁)).elim
      · exact eq_of_nodup_map h.2 ha₁ hb₁ e

/-- **A sublist embeds**: its positions go injectively to positions with the same entries. -/
private theorem exists_embedding {α : Type} : ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
    ∃ φ : Fin l₁.length → Fin l₂.length, (∀ i j, φ i = φ j → i = j) ∧ ∀ i, l₂[φ i] = l₁[i]
  | _, _, .slnil => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | _, _, .cons _ h => by
      obtain ⟨φ, hinj, he⟩ := exists_embedding h
      exact ⟨fun i => (φ i).succ, fun i j e => hinj i j (Fin.succ_inj.mp e), fun i => he i⟩
  | _, _, .cons_cons _ h => by
      obtain ⟨φ, hinj, he⟩ := exists_embedding h
      refine ⟨Fin.cases 0 fun i => (φ i).succ, ?_, ?_⟩
      · intro i j e
        induction i using Fin.cases <;> induction j using Fin.cases
        · rfl
        · simp only [Fin.cases_zero, Fin.cases_succ] at e
          exact absurd e.symm (Fin.succ_ne_zero _)
        · simp only [Fin.cases_zero, Fin.cases_succ] at e
          exact absurd e (Fin.succ_ne_zero _)
        · simp only [Fin.cases_succ, Fin.succ_inj] at e
          rw [hinj _ _ e]
      · intro i
        induction i using Fin.cases
        · rfl
        · simp only [Fin.cases_succ]
          exact he _

/-! ## Traversals, vertices and reachability -/

section Basic

variable {G : LocallyColouredGraph V}

private theorem mem_vertices_iff {x : V} : x ∈ G.vertices ↔ ∃ e ∈ G, x = e.a ∨ x = e.b := by
  simp [vertices, List.mem_flatMap]

private theorem tail_mem_vertices (d : G.Dart) : G.tail d ∈ G.vertices := by
  obtain ⟨i, b⟩ := d
  refine mem_vertices_iff.mpr ⟨G[i], List.getElem_mem _, ?_⟩
  cases b <;> simp [tail]

private theorem head_mem_vertices (d : G.Dart) : G.head d ∈ G.vertices := by
  obtain ⟨i, b⟩ := d
  refine mem_vertices_iff.mpr ⟨G[i], List.getElem_mem _, ?_⟩
  cases b <;> simp [head]

private theorem exists_tail_eq {x : V} (h : x ∈ G.vertices) : ∃ d : G.Dart, G.tail d = x := by
  obtain ⟨e, he, hx⟩ := mem_vertices_iff.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rcases hx with rfl | rfl
  · exact ⟨(⟨i, hi⟩, false), rfl⟩
  · exact ⟨(⟨i, hi⟩, true), rfl⟩

private theorem tail_rev (d : G.Dart) : G.tail (d.1, !d.2) = G.head d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

private theorem head_rev (d : G.Dart) : G.head (d.1, !d.2) = G.tail d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

/-- No traversal returns to where it left: a locally coloured graph has no loops. -/
private theorem head_ne_tail (d : G.Dart) : G.head d ≠ G.tail d := by
  obtain ⟨i, b⟩ := d
  cases b
  · exact fun h => G[i].ne h.symm
  · exact G[i].ne

/-- Two traversals of equal edges in one direction have the same ends. -/
private theorem ends_congr {G' : LocallyColouredGraph V} {d : G.Dart} {d' : G'.Dart}
    (he : G[d.1] = G'[d'.1]) (hb : d.2 = d'.2) :
    G.tail d = G'.tail d' ∧ G.head d = G'.head d' := by
  unfold tail head
  rw [he, hb]
  exact ⟨rfl, rfl⟩

private theorem Reach.trans {u v w : V} (h₁ : G.Reach u v) (h₂ : G.Reach v w) : G.Reach u w := by
  induction h₁ with
  | refl => exact h₂
  | step d _ ih => exact .step d (ih h₂)

private theorem Reach.single (d : G.Dart) : G.Reach (G.tail d) (G.head d) := .step d (.refl _)

private theorem Reach.symm {u v : V} (h : G.Reach u v) : G.Reach v u := by
  induction h with
  | refl => exact .refl _
  | step d _ ih =>
    have h' := Reach.single (G := G) (d.1, !d.2)
    rw [tail_rev, head_rev] at h'
    exact ih.trans h'

end Basic

/-! ## Maps of edges

An edge map `φ` with a vertex map `f`: edge `i` of `G` goes to edge `φ i` of `G'`, whose ends are
those of edge `i` moved by `f`. A traversal goes to the traversal of the image edge in the same
direction. -/

section Hom

variable {G : LocallyColouredGraph V} {G' : LocallyColouredGraph W} (f : V → W)
  (φ : Fin G.length → Fin G'.length)

private theorem tail_hom (hφ : ∀ i, G'[φ i].a = f G[i].a ∧ G'[φ i].b = f G[i].b) (d : G.Dart) :
    G'.tail (φ d.1, d.2) = f (G.tail d) := by
  obtain ⟨i, b⟩ := d
  cases b
  · exact (hφ i).1
  · exact (hφ i).2

private theorem head_hom (hφ : ∀ i, G'[φ i].a = f G[i].a ∧ G'[φ i].b = f G[i].b) (d : G.Dart) :
    G'.head (φ d.1, d.2) = f (G.head d) := by
  obtain ⟨i, b⟩ := d
  cases b
  · exact (hφ i).2
  · exact (hφ i).1

private theorem Reach.hom (hφ : ∀ i, G'[φ i].a = f G[i].a ∧ G'[φ i].b = f G[i].b) {u w : V}
    (h : G.Reach u w) : G'.Reach (f u) (f w) := by
  induction h with
  | refl => exact .refl _
  | step d _ ih =>
    rw [← tail_hom f φ hφ d]
    exact .step (φ d.1, d.2) (by rw [head_hom f φ hφ d]; exact ih)

/-- **Cycles go forward** along a map injective on edges and on vertices. -/
private theorem isCycle_hom (hφ : ∀ i, G'[φ i].a = f G[i].a ∧ G'[φ i].b = f G[i].b)
    (hφi : ∀ i j, φ i = φ j → i = j) (hf : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, f x = f y → x = y)
    {p : List G.Dart} (h : G.IsCycle p) : G'.IsCycle (p.map fun d => (φ d.1, d.2)) := by
  obtain ⟨hne, ⟨hc, he⟩, ht, hcl⟩ := h
  refine ⟨by simpa using hne, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact chain_map (fun a b hab _ => ⟨by rw [tail_hom f φ hφ, head_hom f φ hφ, hab], id⟩) hc
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at he
    exact he.imp fun hab e => hab (hφi _ _ e)
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at ht
    refine ht.imp fun {a b} hab e => hab ?_
    simp only [Function.comp, tail_hom f φ hφ] at e
    exact hf _ (tail_mem_vertices a) _ (tail_mem_vertices b) e
  · rw [List.getLast_map, List.head_map, tail_hom f φ hφ, head_hom f φ hφ, hcl]

/-- **Cycles come back** along a map injective on vertices. -/
private theorem isCycle_of_hom (hφ : ∀ i, G'[φ i].a = f G[i].a ∧ G'[φ i].b = f G[i].b)
    (hf : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, f x = f y → x = y)
    {p : List G.Dart} (h : G'.IsCycle (p.map fun d => (φ d.1, d.2))) : G.IsCycle p := by
  obtain ⟨hne, ⟨hc, he⟩, ht, hcl⟩ := h
  have hne' : p ≠ [] := fun h0 => hne (by rw [h0]; rfl)
  refine ⟨hne', ⟨?_, ?_⟩, ?_, ?_⟩
  · refine chain_of_map (fun a b hab _ => ⟨?_, id⟩) hc
    rw [tail_hom f φ hφ, head_hom f φ hφ] at hab
    exact hf _ (tail_mem_vertices b) _ (head_mem_vertices a) hab
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at he
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact he.imp fun hab e => hab (by simp only [Function.comp, e])
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at ht
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact ht.imp fun hab e => hab (by simp only [Function.comp, tail_hom f φ hφ, e])
  · rw [List.getLast_map, List.head_map, tail_hom f φ hφ, head_hom f φ hφ] at hcl
    exact hf _ (head_mem_vertices _) _ (tail_mem_vertices _) hcl

end Hom

/-! ## Renaming vertices -/

/-- **Renaming vertices**, where `f` keeps the two ends of each edge apart. -/
def map (G : LocallyColouredGraph V) (f : V → W) (hf : ∀ e ∈ G, f e.a ≠ f e.b) :
    LocallyColouredGraph W :=
  G.attach.map fun e => ⟨f e.1.a, f e.1.b, e.1.ca, e.1.cb, hf e.1 e.2⟩

@[simp] theorem length_map (G : LocallyColouredGraph V) (f : V → W) (hf : ∀ e ∈ G, f e.a ≠ f e.b) :
    (G.map f hf).length = G.length := by
  simp [map]

/-- The ends of an edge of a renaming are the renamed ends. -/
theorem getElem_map_ends (G : LocallyColouredGraph V) (f : V → W) (hf : ∀ e ∈ G, f e.a ≠ f e.b)
    (i : Nat) (h : i < (G.map f hf).length) :
    (G.map f hf)[i].a = f (G[i]'(by simpa using h)).a ∧
      (G.map f hf)[i].b = f (G[i]'(by simpa using h)).b := by
  simp [map]

/-- The vertices of a renaming are the renamed vertices. -/
theorem vertices_map (G : LocallyColouredGraph V) (f : V → W) (hf : ∀ e ∈ G, f e.a ≠ f e.b) :
    (G.map f hf).vertices = G.vertices.map f := by
  simp only [vertices, map, List.flatMap_map, List.map_flatMap, List.map_cons, List.map_nil]
  conv => rhs; rw [← List.attach_map_subtype_val G]
  rw [List.flatMap_map]

/-- **A single edge is a tree.** -/
theorem isTree_single (e : Edge V) : IsTree [e] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
  · rintro p ⟨hne, ⟨-, he⟩, -, hcl⟩
    match p, hne, he, hcl with
    | [d], _, _, hcl => exact head_ne_tail d hcl
    | d :: d' :: _, _, he, _ =>
      have h1 : d.1 = d'.1 := Fin.ext (by
        have := d.1.isLt
        have := d'.1.isLt
        simp only [List.length_cons, List.length_nil] at *
        omega)
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at he
      exact he.1 (.inl h1)
  · rintro ⟨i, b⟩ ⟨i', b'⟩
    have h1 : i = i' := Fin.ext (by
      have := i.isLt
      have := i'.isLt
      simp only [List.length_cons, List.length_nil] at *
      omega)
    subst h1
    cases b <;> cases b'
    · exact .refl _
    · exact Reach.single (i, false)
    · exact Reach.single (i, true)
    · exact .refl _

/-- **Renaming a tree injectively on its vertices gives a tree.** -/
theorem IsTree.map {G : LocallyColouredGraph V} {f : V → W} {hf : ∀ e ∈ G, f e.a ≠ f e.b}
    (hinj : ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, f x = f y → x = y) (h : G.IsTree) :
    (G.map f hf).IsTree := by
  obtain ⟨hne, hac, hco⟩ := h
  have hlen : (G.map f hf).length = G.length := length_map G f hf
  let φ : Fin G.length → Fin (G.map f hf).length := Fin.cast hlen.symm
  have hφ : ∀ i, (G.map f hf)[φ i].a = f G[i].a ∧ (G.map f hf)[φ i].b = f G[i].b := fun i =>
    getElem_map_ends G f hf i.val (by simp)
  let ψ : Fin (G.map f hf).length → Fin G.length := Fin.cast hlen
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hne
    rw [← List.length_eq_zero_iff, ← hlen, h0, List.length_nil]
  · intro p hp
    apply hac (p.map fun d => (ψ d.1, d.2))
    apply isCycle_of_hom f φ hφ hinj
    rw [List.map_map]
    exact (List.map_id'' (fun _ => rfl) p).symm ▸ hp
  · intro d d'
    have h := Reach.hom f φ hφ (hco (ψ d.1, d.2) (ψ d'.1, d'.2))
    rw [← tail_hom f φ hφ, ← tail_hom f φ hφ] at h
    exact h

/-- **Gluing two trees at one vertex.** -/
theorem IsTree.append {G H : LocallyColouredGraph V} {v : V} (hG : G.IsTree) (hH : H.IsTree)
    (hvG : v ∈ G.vertices) (hvH : v ∈ H.vertices)
    (hsh : ∀ x ∈ G.vertices, x ∈ H.vertices → x = v) : (G ++ H).IsTree := by
  obtain ⟨hGne, hGac, hGco⟩ := hG
  obtain ⟨hHne, hHac, hHco⟩ := hH
  have hG0 : 0 < G.length := List.length_pos_iff.mpr hGne
  have hH0 : 0 < H.length := List.length_pos_iff.mpr hHne
  let φ : Fin G.length → Fin (G ++ H).length := fun i => ⟨i.val, by simp; omega⟩
  have hφ : ∀ i, (G ++ H)[φ i].a = id G[i].a ∧ (G ++ H)[φ i].b = id G[i].b := fun i => by
    have e : (G ++ H)[φ i] = G[i] := (List.getElem_append_left' i.isLt H).symm
    rw [e]
    exact ⟨rfl, rfl⟩
  let ψ : Fin H.length → Fin (G ++ H).length := fun i => ⟨i.val + G.length, by simp; omega⟩
  have hψ : ∀ i, (G ++ H)[ψ i].a = id H[i].a ∧ (G ++ H)[ψ i].b = id H[i].b := fun i => by
    have e : (G ++ H)[ψ i] = H[i] := (List.getElem_append_right' G i.isLt).symm
    rw [e]
    exact ⟨rfl, rfl⟩
  let toG : (G ++ H).Dart → G.Dart := fun d =>
    if h : d.1.val < G.length then (⟨d.1.val, h⟩, d.2) else (⟨0, hG0⟩, d.2)
  let toH : (G ++ H).Dart → H.Dart := fun d =>
    if h : G.length ≤ d.1.val then (⟨d.1.val - G.length, by
      have := d.1.isLt
      simp only [List.length_append] at this
      omega⟩, d.2) else (⟨0, hH0⟩, d.2)
  have htoG : ∀ d : (G ++ H).Dart, d.1.val < G.length → ((φ (toG d).1, (toG d).2)) = d := by
    intro d h
    simp only [toG, h, ↓reduceDIte]
    rfl
  have htoH : ∀ d : (G ++ H).Dart, ¬ d.1.val < G.length → ((ψ (toH d).1, (toH d).2)) = d := by
    intro d h
    have h' : G.length ≤ d.1.val := by omega
    simp only [toH, h', ↓reduceDIte, ψ]
    exact Prod.ext (Fin.ext (by simp only; omega)) rfl
  -- the ends of each traversal, in its tree
  have hendsG : ∀ d : (G ++ H).Dart, d.1.val < G.length →
      (G ++ H).tail d ∈ G.vertices ∧ (G ++ H).head d ∈ G.vertices := by
    intro d h
    rw [← htoG d h, tail_hom id φ hφ, head_hom id φ hφ]
    exact ⟨tail_mem_vertices _, head_mem_vertices _⟩
  have hendsH : ∀ d : (G ++ H).Dart, ¬ d.1.val < G.length →
      (G ++ H).tail d ∈ H.vertices ∧ (G ++ H).head d ∈ H.vertices := by
    intro d h
    rw [← htoH d h, tail_hom id ψ hψ, head_hom id ψ hψ]
    exact ⟨tail_mem_vertices _, head_mem_vertices _⟩
  refine ⟨by simp [hGne], ?_, ?_⟩
  · intro p hp
    have hp' := hp
    obtain ⟨hne, ⟨hc, -⟩, ht, hcl⟩ := hp'
    by_cases hxG : ∃ x ∈ p, x.1.val < G.length
    · by_cases hyH : ∃ y ∈ p, ¬ y.1.val < G.length
      · -- edges of both trees: the cycle leaves `v` twice
        obtain ⟨x, hx, hxG⟩ := hxG
        obtain ⟨y, hy, hyH⟩ := hyH
        obtain ⟨a, -, b, hb, haG, hbH, hab⟩ :=
          chain_switch_closed (Q := fun d : (G ++ H).Dart => d.1.val < G.length) hc hne hcl hx
            hxG hy hyH
        obtain ⟨a', -, b', hb', ha'H, hb'G, hab'⟩ :=
          chain_switch_closed (Q := fun d : (G ++ H).Dart => ¬ d.1.val < G.length) hc hne
            hcl hy hyH hx (fun h => h hxG)
        have hb'G : b'.1.val < G.length := Classical.byContradiction hb'G
        have hbv : (G ++ H).tail b = v :=
          hsh _ (hab ▸ (hendsG a haG).2) (hendsH b hbH).1
        have hb'v : (G ++ H).tail b' = v :=
          hsh _ (hendsG b' hb'G).1 (hab' ▸ (hendsH a' ha'H).2)
        have hbb' : b = b' := eq_of_nodup_map ht hb hb' (hbv.trans hb'v.symm)
        subst hbb'
        exact hbH hb'G
      · -- edges of `G` only
        have hall : ∀ d ∈ p, d.1.val < G.length := fun d hd =>
          Classical.byContradiction fun h => hyH ⟨d, hd, h⟩
        apply hGac (p.map toG)
        apply isCycle_of_hom id φ hφ (fun _ _ _ _ h => h)
        rw [List.map_map]
        have e : p.map ((fun d : G.Dart => (φ d.1, d.2)) ∘ toG) = p :=
          (List.map_congr_left fun d hd => htoG d (hall d hd)).trans (List.map_id' p)
        rw [e]
        exact hp
    · -- edges of `H` only
      have hall : ∀ d ∈ p, ¬ d.1.val < G.length := fun d hd h => hxG ⟨d, hd, h⟩
      apply hHac (p.map toH)
      apply isCycle_of_hom id ψ hψ (fun _ _ _ _ h => h)
      rw [List.map_map]
      have e : p.map ((fun d : H.Dart => (ψ d.1, d.2)) ∘ toH) = p :=
        (List.map_congr_left fun d hd => htoH d (hall d hd)).trans (List.map_id' p)
      rw [e]
      exact hp
  · -- every traversal's tail reaches `v`
    have hv : ∀ d : (G ++ H).Dart, (G ++ H).Reach ((G ++ H).tail d) v := by
      intro d
      by_cases h : d.1.val < G.length
      · obtain ⟨dv, hdv⟩ := exists_tail_eq hvG
        have hr := Reach.hom id φ hφ (hGco (toG d) dv)
        rw [← tail_hom id φ hφ, htoG d h] at hr
        rw [← hdv]
        exact hr
      · obtain ⟨dv, hdv⟩ := exists_tail_eq hvH
        have hr := Reach.hom id ψ hψ (hHco (toH d) dv)
        rw [← tail_hom id ψ hψ, htoH d h] at hr
        rw [← hdv]
        exact hr
    intro d d'
    exact (hv d).trans (hv d').symm

/-- **The edges on one side of a cut vertex form a tree.** -/
theorem IsTree.filter {G : LocallyColouredGraph V} {v : V} (p : Edge V → Bool) (h : G.IsTree)
    (hne : G.filter p ≠ [])
    (hsh : ∀ x ∈ vertices (G.filter p), x ∈ vertices (G.filter fun e => !p e) → x = v) :
    IsTree (G.filter p) := by
  classical
  obtain ⟨-, hac, hco⟩ := h
  refine ⟨hne, ?_, ?_⟩
  · obtain ⟨φ, hφi, hφe⟩ := exists_embedding (List.filter_sublist (p := p) (l := G))
    intro q hq
    exact hac _ (isCycle_hom id φ (fun i => by rw [hφe i]; exact ⟨rfl, rfl⟩) hφi
      (fun _ _ _ _ h => h) hq)
  · -- send every vertex outside `G.filter p` to `v`
    let F : LocallyColouredGraph V := G.filter p
    let π : V → V := fun x => if x ∈ F.vertices then x else v
    have hπ : ∀ {x y : V}, G.Reach x y → F.Reach (π x) (π y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl _
      | step d _ ih =>
        by_cases hp : p G[d.1] = true
        · -- a step in `F`
          obtain ⟨j, hj, hje⟩ :=
            List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.getElem_mem d.1.isLt, hp⟩)
          let d₁ : F.Dart := (⟨j, hj⟩, d.2)
          obtain ⟨h1, h2⟩ := ends_congr (d := d₁) (d' := d) hje rfl
          have hπ1 : π (G.tail d) = G.tail d := ite_eq_left (h1 ▸ tail_mem_vertices d₁)
          have hπ2 : π (G.head d) = G.head d := ite_eq_left (h2 ▸ head_mem_vertices d₁)
          rw [hπ1, ← h1]
          rw [hπ2, ← h2] at ih
          exact .step d₁ ih
        · -- a step on the other side, which stays at `v`
          have hq : G[d.1] ∈ G.filter fun e => !p e :=
            List.mem_filter.mpr ⟨List.getElem_mem d.1.isLt, by simpa using hp⟩
          have hv : ∀ x, (x = G[d.1].a ∨ x = G[d.1].b) → π x = v := by
            intro x hx
            by_cases hxF : x ∈ F.vertices
            · simp only [π, ite_eq_left hxF]
              exact hsh x hxF (mem_vertices_iff.mpr ⟨_, hq, hx⟩)
            · simp only [π, ite_eq_right hxF]
          have ht : π (G.tail d) = v := hv _ (by
            obtain ⟨i, b⟩ := d
            cases b
            · exact .inl rfl
            · exact .inr rfl)
          have hh : π (G.head d) = v := hv _ (by
            obtain ⟨i, b⟩ := d
            cases b
            · exact .inr rfl
            · exact .inl rfl)
          rw [ht]
          rw [hh] at ih
          exact ih
    have hin : ∀ d : F.Dart, ∃ d₀ : G.Dart, G.tail d₀ = F.tail d := by
      intro d
      obtain ⟨i, hi, hie⟩ :=
        List.mem_iff_getElem.mp ((List.mem_filter.mp (List.getElem_mem (l := F) d.1.isLt)).1)
      exact ⟨(⟨i, hi⟩, d.2), (ends_congr (d := ((⟨i, hi⟩, d.2) : G.Dart)) (d' := d) hie rfl).1⟩
    intro d d'
    obtain ⟨d₀, h₀⟩ := hin d
    obtain ⟨d₀', h₀'⟩ := hin d'
    have hr := hπ (hco d₀ d₀')
    have e₁ : π (G.tail d₀) = F.tail d := by
      rw [h₀]
      exact ite_eq_left (tail_mem_vertices d)
    have e₂ : π (G.tail d₀') = F.tail d' := by
      rw [h₀']
      exact ite_eq_left (tail_mem_vertices d')
    rw [e₁, e₂] at hr
    exact hr

/-- **A closed trail of positive length gives a cycle** of the graph. The statement does not relate
the cycle to the trail; the proof cuts it out as a contiguous part. -/
theorem exists_isCycle_of_closed {G : LocallyColouredGraph V} {p : List G.Dart} (hp : p ≠ [])
    (ht : G.Trail p) (hc : G.head (p.getLast hp) = G.tail (p.head hp)) : ∃ q, G.IsCycle q := by
  suffices H : ∀ n (p : List G.Dart), p.length ≤ n → ∀ hp : p ≠ [], G.Trail p →
      G.head (p.getLast hp) = G.tail (p.head hp) → ∃ q, G.IsCycle q from
    H _ p (Nat.le_refl _) hp ht hc
  intro n
  induction n with
  | zero =>
    intro p hl hp
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hp
  | succ n ih =>
    intro p hl hp ht hc
    by_cases hnd : (p.map G.tail).Nodup
    · exact ⟨p, hp, ht, hnd, hc⟩
    · -- two positions with one tail: cut out the closed trail between them
      obtain ⟨i, j, hi, hj, hij, he⟩ : ∃ i j, ∃ (hi : i < p.length) (hj : j < p.length),
          i < j ∧ G.tail p[i] = G.tail p[j] := by
        refine Classical.byContradiction fun hno => hnd ?_
        rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
        intro i j hi hj hij e
        simp only [List.getElem_map] at e
        exact hno ⟨i, j, by simpa using hi, by simpa using hj, hij, e⟩
      obtain ⟨hch, hed⟩ := ht
      have hch' := dartChain_iff_getElem.mp hch
      let q := (p.drop i).take (j - i)
      have hql : q.length = j - i := by
        simp only [q, List.length_take, List.length_drop]
        omega
      have hqg : ∀ k (hk : k < q.length), q[k] = p[i + k]'(by omega) := by
        intro k hk
        simp only [q, List.getElem_take, List.getElem_drop]
      have hq : q ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_nil] at this
        omega
      refine ih q (by omega) hq ⟨?_, ?_⟩ ?_
      · rw [dartChain_iff_getElem]
        intro k hk
        rw [hqg (k + 1) hk, hqg k (by omega)]
        have := hch' (i + k) (by omega)
        simp only [← Nat.add_assoc] at this ⊢
        exact this
      · exact hed.sublist (((List.take_sublist _ _).trans (List.drop_sublist _ _)).map _)
      · rw [List.getLast_eq_getElem, List.head_eq_getElem, hqg _ (by omega), hqg 0 (by omega)]
        have h₁ := (hch' (j - 1) (by omega)).1
        have e₁ : i + (q.length - 1) = j - 1 := by omega
        have e₂ : j - 1 + 1 = j := by omega
        simp only [e₁, Nat.add_zero]
        simp only [e₂] at h₁
        rw [← h₁, he]

end LocallyColouredGraph

end TranscendentalSyntax.MLL
