import TranscendentalSyntax.ProofStructures

/-!
# Walks in switching graphs

ES2022 Def 4.23 calls a correctness hypergraph `S^ϕ` acyclic or connected, and Thms 4.25 and
4.26, which ES2022 cites rather than proves, characterise MLL+MIX- and MLL-certifiability (Def
4.24) by these conditions on every switching. The library states the Danos–Regnier criterion
with Boolean checks on `ProofStructure.switching` (`ProofStructures`): `SwitchingGraph.forest`,
every nonempty set of vertices has one of degree at most one among the edges inside it;
`SwitchingGraph.connected`, no partition of the vertices into two nonempty parts has no edge
across; and `SwitchingGraph.tree`, connected with one edge fewer than vertices. `CorrectMIX` asks
for a forest and `CorrectMLL` for a tree, on every switching. This module gives these checks in
terms of walks, which is how ES2022 Lemma 4.28 compares `S^ϕ` with a dependency graph
(`CorrectionGraphs`).

- **Walks** (`SwitchingGraph.Walk`). A traversal of an edge (`SwitchingGraph.Dart`) is its place
  in the list of edges and a direction, so loops and parallel edges are kept apart. A walk is
  non-backtracking: no traversal is followed by the same edge traversed back. This mirrors
  `DependencyWalk` (`AcyclicConstellation`), the walks of a dependency graph.
- **Cycles** (`SwitchingGraph.HasCycle`): a non-backtracking walk of positive length that returns
  to the vertex it left. A loop, or two parallel edges, is one.
- **Closed walks, as lists** (`DartChain`, `DartCycle`), for any type of traversals, so that
  `CorrectionGraphs` uses them for dependency graphs too. A closed non-backtracking walk can be
  cut to one that does not backtrack where it closes either (`exists_dartCycle_of_closed`).
- **`forest` is acyclicity** (`SwitchingGraph.forest_eq_true_iff`): the check holds exactly when
  every edge joins two vertices of the graph and there is no cycle. A cycle gives a nonempty set
  of vertices each of degree at least two among themselves (`SwitchingGraph.two_le_degreeIn`);
  conversely such a set gives arbitrarily long non-backtracking walks inside it
  (`SwitchingGraph.exists_ne_of_two_le_degreeIn`), and one of them repeats a traversal.
- **`connected` is reachability** (`SwitchingGraph.connected_eq_true_iff`): for a graph whose
  edges join its vertices, the check holds exactly when any two vertices are joined by a path
  (`SwitchingGraph.Reach`).
- **`tree` is a connected forest** (`SwitchingGraph.tree_eq_true_iff`), for a graph that lists
  its vertices once. Removing a leaf (`SwitchingGraph.IsLeaf`, `SwitchingGraph.removeLeaf`) keeps
  connectivity (`SwitchingGraph.IsLeaf.connected`) and the forest check both ways
  (`SwitchingGraph.IsLeaf.forest`, `SwitchingGraph.IsLeaf.forest_of`), so by induction a
  connected forest has one edge fewer than vertices (`SwitchingGraph.edges_length_of_forest`),
  and a connected graph with one edge fewer than vertices is a forest
  (`SwitchingGraph.forest_of_edges_length`), the handshake lemma
  (`SwitchingGraph.sum_degreeIn_vertices`) finding its leaf.
- **The criterion in these terms.** The switchings are the choices of one premise per par link
  (`ProofStructure.mem_allChoices`), and every edge of a switching graph of a well-formed
  structure joins live positions (`ProofStructure.switching_edgesScoped`). A structure is
  `CorrectMIX` exactly when it is well formed and no switching graph has a cycle
  (`ProofStructure.correctMIX_iff`), and `CorrectMLL` exactly when it is well formed, has a live
  position, and every switching graph is a forest and connected (`ProofStructure.correctMLL_iff`):
  the form of the condition in Thm 4.26.

Scope: graph theory on the library's switching graphs, which are ES2022 Def 4.23's hypergraphs
with each par link reduced to the edge to its chosen premise, and conclusion hyperedges omitted,
as footnote 16 does. That Thms 4.25 and 4.26 characterise the proof-nets of Def 4.6 is not
proved here; ES2022 cites them.
-/

namespace TranscendentalSyntax.MLL

variable {n : Nat}

/-! ## Lists -/

/-- A list with two different members has at least two entries. -/
private theorem two_le_length_of_ne {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => cases ha
  | [x], ha, hb =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- A list without duplicates of at least two entries has a member other than any given one. -/
private theorem exists_ne_of_two_le {α : Type} {l : List α} (hnd : l.Nodup) (h : 2 ≤ l.length)
    (a : α) : ∃ b ∈ l, b ≠ a := by
  match l, hnd, h with
  | x :: y :: _, hnd, _ =>
      rw [List.nodup_cons] at hnd
      by_cases hx : x = a
      · refine ⟨y, by simp, fun hy => hnd.1 ?_⟩
        rw [hx, ← hy]
        simp
      · exact ⟨x, by simp, hx⟩

/-- **Pigeonhole**: a sequence with values in a list repeats a value within one more step than
the list's length. -/
private theorem exists_lt_eq {α : Type} (f : Nat → α) (all : List α) (hall : ∀ i, f i ∈ all) :
    ∃ i j, i < j ∧ f i = f j := by
  refine Classical.byContradiction fun hne => ?_
  have hnd : ((List.range (all.length + 1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp (R := fun i j : Nat => i < j) ?_ ?_
    · exact fun {i j} hij hf => hne ⟨i, j, hij, hf⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]
      exact hij
  have hle := hnd.length_le_of_subset (l₂ := all) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact hall i)
  simp only [List.length_map, List.length_range] at hle
  omega

/-! ## Closed walks, as lists of traversals

Walks in switching graphs and in dependency graphs are lists of traversals in which each
traversal leaves where the one before it arrived and does not traverse it back. The facts
about closed walks that both need are proved here once, for any type of traversals `δ` with
ends `tl` and `hd` and a relation `Back d d'`, "`d'` traverses back what `d` traversed". -/

section DartLists

variable {δ ν : Type} (tl hd : δ → ν) (Back : δ → δ → Prop)

/-- Traversals in a list, each leaving where the one before it arrived, and not traversing it
back. -/
inductive DartChain : List δ → Prop
  | nil : DartChain []
  | single (d : δ) : DartChain [d]
  | cons {d d' : δ} {ds : List δ} (chain : tl d' = hd d) (forward : ¬ Back d d')
      (rest : DartChain (d' :: ds)) : DartChain (d :: d' :: ds)

/-- A **cycle of traversals**: a nonempty chain that returns to where it started without its
first traversal traversing its last back. -/
def DartCycle (cs : List δ) : Prop :=
  ∃ h : cs ≠ [], DartChain tl hd Back cs ∧ hd (cs.getLast h) = tl (cs.head h) ∧
    ¬ Back (cs.getLast h) (cs.head h)

variable {tl hd Back}

/-- A chain, one traversal longer at its end. -/
theorem DartChain.snoc_iff : ∀ {ds : List δ} {y l : δ},
    DartChain tl hd Back (ds ++ [y, l]) ↔
      DartChain tl hd Back (ds ++ [y]) ∧ tl l = hd y ∧ ¬ Back y l
  | [], y, l => by
      constructor
      · intro h
        cases h with
        | cons chain forward _ => exact ⟨.single y, chain, forward⟩
      · rintro ⟨-, chain, forward⟩
        exact .cons chain forward (.single l)
  | d :: ds, y, l => by
      constructor
      · intro h
        match ds, h with
        | [], .cons chain forward rest =>
            obtain ⟨hy, hl, hf⟩ := DartChain.snoc_iff (ds := []).mp rest
            exact ⟨.cons chain forward hy, hl, hf⟩
        | d' :: ds', .cons chain forward rest =>
            obtain ⟨hy, hl, hf⟩ := DartChain.snoc_iff (ds := d' :: ds').mp rest
            exact ⟨.cons chain forward hy, hl, hf⟩
      · rintro ⟨h, hl, hf⟩
        match ds, h with
        | [], .cons chain forward rest =>
            exact .cons chain forward (DartChain.snoc_iff (ds := []).mpr ⟨rest, hl, hf⟩)
        | d' :: ds', .cons chain forward rest =>
            exact .cons chain forward (DartChain.snoc_iff (ds := d' :: ds').mpr ⟨rest, hl, hf⟩)

/-- In a chain, every traversal but the first has one before it, arriving where it leaves,
which it does not traverse back. -/
theorem DartChain.pred : ∀ {ds : List δ}, DartChain tl hd Back ds → ∀ x ∈ ds.tail,
    ∃ y ∈ ds, hd y = tl x ∧ ¬ Back y x
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | d :: d' :: ds, .cons chain forward rest, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d, List.mem_cons_self, chain.symm, forward⟩
      · obtain ⟨y, hy, h⟩ := rest.pred x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- In a chain, every traversal but the last has one after it, leaving where it arrives. -/
theorem DartChain.succ : ∀ {ds : List δ}, DartChain tl hd Back ds → ∀ x ∈ ds.dropLast,
    ∃ z ∈ ds, tl z = hd x
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | d :: d' :: ds, .cons chain _ rest, x, hx => by
      rw [List.dropLast_cons_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d', List.mem_cons_of_mem _ List.mem_cons_self, chain⟩
      · obtain ⟨z, hz, h⟩ := rest.succ x hx
        exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

/-- Around a cycle, every traversal has one before it, arriving where it leaves, which it does
not traverse back, and one after it, leaving where it arrives. -/
theorem DartCycle.pred_succ {cs : List δ} (h : DartCycle tl hd Back cs) {x : δ} (hx : x ∈ cs) :
    (∃ y ∈ cs, hd y = tl x ∧ ¬ Back y x) ∧ ∃ z ∈ cs, tl z = hd x := by
  obtain ⟨hne, hc, hcl, hf⟩ := h
  constructor
  · by_cases hxt : x ∈ cs.tail
    · exact hc.pred x hxt
    · have hx0 : x = cs.head hne := by
        match cs, hne, hx, hxt with
        | c :: cs', _, hx, hxt =>
            rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · exact absurd hx hxt
      subst hx0
      exact ⟨_, List.getLast_mem hne, hcl, hf⟩
  · by_cases hxd : x ∈ cs.dropLast
    · exact hc.succ x hxd
    · have hxl : x = cs.getLast hne := by
        rw [← List.dropLast_concat_getLast hne] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact absurd hx hxd
        · simpa using hx
      subst hxl
      exact ⟨_, List.head_mem hne, hcl.symm⟩

private theorem getLast_cons_concat {α : Type} :
    ∀ (d l : α) (mid : List α) (h : d :: (mid ++ [l]) ≠ []), (d :: (mid ++ [l])).getLast h = l
  | _, _, [], _ => rfl
  | _, l, x :: mid, _ => by
      simp only [List.cons_append]
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact getLast_cons_concat x l mid _

section Closed

variable (hends : ∀ a b, Back a b → tl b = hd a ∧ hd b = tl a)
  (hsymm : ∀ a b, Back a b → Back b a) (hirr : ∀ a, ¬ Back a a)

include hends hsymm hirr in
/-- Cutting both ends off a closed chain whose last traversal is its first traversed back. -/
private theorem exists_dartCycle_aux : ∀ (k : Nat) (mid : List δ), mid.length < k →
    ∀ {d l : δ}, DartChain tl hd Back (d :: (mid ++ [l])) → hd l = tl d →
      ∃ cs : List δ, DartCycle tl hd Back cs
  | 0, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, mid, hk, d, l, hc, hcl => by
      by_cases hb : Back l d
      · have hdl := hends l d hb
        rcases List.eq_nil_or_concat mid with rfl | ⟨mid₀, y, rfl⟩
        · cases hc with
          | cons _ forward _ => exact absurd (hsymm l d hb) forward
        · rw [List.concat_eq_append] at hc hk
          rcases mid₀ with _ | ⟨x, mid'⟩
          · -- the cycle is the loop `y`
            simp only [List.nil_append, List.cons_append] at hc
            cases hc with
            | cons chain _ rest =>
                obtain ⟨-, hl, -⟩ := DartChain.snoc_iff (ds := []).mp rest
                refine ⟨[y], List.cons_ne_nil _ _, .single y, ?_, hirr y⟩
                change hd y = tl y
                rw [← hl, chain, hdl.2]
          · -- cut off `d` and `l`
            simp only [List.cons_append] at hc
            cases hc with
            | cons chain _ rest =>
                have rest' : DartChain tl hd Back ((x :: mid') ++ [y, l]) := by
                  simpa [List.append_assoc] using rest
                obtain ⟨hy, hl, -⟩ := DartChain.snoc_iff.mp rest'
                simp only [List.cons_append, List.length_cons, List.length_append] at hk
                exact exists_dartCycle_aux k mid' (by omega) (d := x) (l := y)
                  (by simpa using hy) (by rw [chain, ← hl, hdl.2])
      · refine ⟨d :: (mid ++ [l]), List.cons_ne_nil _ _, hc, ?_, ?_⟩
        · rw [getLast_cons_concat]
          exact hcl
        · rw [getLast_cons_concat]
          exact hb

include hends hsymm hirr in
/-- **A closed chain can be cut to a cycle**: while its last traversal is its first traversed
back, cut both off. What remains is a cycle, possibly a single loop. -/
theorem exists_dartCycle_of_closed {d : δ} {ds : List δ} (hc : DartChain tl hd Back (d :: ds))
    (hcl : hd ((d :: ds).getLast (List.cons_ne_nil _ _)) = tl d) :
    ∃ cs : List δ, DartCycle tl hd Back cs := by
  rcases List.eq_nil_or_concat ds with rfl | ⟨mid, l, rfl⟩
  · exact ⟨[d], List.cons_ne_nil _ _, .single d, hcl, hirr d⟩
  · rw [List.concat_eq_append] at hc hcl
    rw [getLast_cons_concat] at hcl
    exact exists_dartCycle_aux hends hsymm hirr (mid.length + 1) mid (Nat.lt_succ_self _) hc hcl

end Closed

end DartLists

/-! ## Traversals and walks -/

namespace SwitchingGraph

variable (g : SwitchingGraph n)

/-- A **traversal** of an edge of a switching graph: the edge's place in the list of edges,
and `true` when it goes from the edge's second end to its first. -/
abbrev Dart := Fin g.edges.length × Bool

/-- The vertex a traversal leaves. -/
def tail (d : g.Dart) : Fin n := if d.2 then g.edges[d.1].2 else g.edges[d.1].1

/-- The vertex a traversal reaches. -/
def head (d : g.Dart) : Fin n := if d.2 then g.edges[d.1].1 else g.edges[d.1].2

/-- The traversal of the same edge the other way. -/
def reverse (d : g.Dart) : g.Dart := (d.1, !d.2)

/-- A **non-backtracking walk** in a switching graph, from its first traversal to its last:
each traversal leaves the vertex where the previous one arrived, and is not that one
reversed. -/
inductive Walk : g.Dart → g.Dart → Prop
  | single (d : g.Dart) : Walk d d
  | cons {d d' l : g.Dart} (chain : g.tail d' = g.head d) (forward : d' ≠ g.reverse d)
      (rest : Walk d' l) : Walk d l

/-- A switching graph **has a cycle** when a non-backtracking walk returns to the vertex it
left. A loop, or two parallel edges, is a cycle. -/
def HasCycle : Prop :=
  ∃ d l : g.Dart, g.Walk d l ∧ g.head l = g.tail d

/-- **Reachability**: two vertices joined by a path of edges, each traversed either way. -/
inductive Reach : Fin n → Fin n → Prop
  | refl (v : Fin n) : Reach v v
  | step (d : g.Dart) {w : Fin n} (rest : Reach (g.head d) w) : Reach (g.tail d) w

variable {g}

theorem tail_reverse (d : g.Dart) : g.tail (g.reverse d) = g.head d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

theorem head_reverse (d : g.Dart) : g.head (g.reverse d) = g.tail d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

theorem reverse_reverse (d : g.Dart) : g.reverse (g.reverse d) = d := by
  obtain ⟨i, b⟩ := d
  simp [reverse]

theorem reverse_ne (d : g.Dart) : g.reverse d ≠ d := by
  obtain ⟨i, b⟩ := d
  cases b <;> simp [reverse]

theorem Reach.trans {u v w : Fin n} (h₁ : g.Reach u v) (h₂ : g.Reach v w) : g.Reach u w := by
  induction h₁ with
  | refl => exact h₂
  | step d _ ih => exact .step d (ih h₂)

theorem Reach.single (d : g.Dart) : g.Reach (g.tail d) (g.head d) := .step d (.refl _)

theorem Reach.symm {u v : Fin n} (h : g.Reach u v) : g.Reach v u := by
  induction h with
  | refl v => exact .refl v
  | step d _ ih =>
      refine ih.trans ?_
      have := Reach.single (g.reverse d)
      rwa [tail_reverse, head_reverse] at this

/-! ## Walks as lists of traversals -/

/-- `d'` traverses back the edge that `d` traversed. -/
def Backtracks (d d' : g.Dart) : Prop := d' = g.reverse d

theorem backtracks_ends {d d' : g.Dart} (h : g.Backtracks d d') :
    g.tail d' = g.head d ∧ g.head d' = g.tail d := by
  rw [h, tail_reverse, head_reverse]
  exact ⟨rfl, rfl⟩

theorem Backtracks.symm {d d' : g.Dart} (h : g.Backtracks d d') : g.Backtracks d' d := by
  rw [Backtracks, h, reverse_reverse]

theorem not_backtracks_self (d : g.Dart) : ¬ g.Backtracks d d := fun h => reverse_ne d (Eq.symm h)

theorem Walk.exists_chain {d l : g.Dart} (h : g.Walk d l) :
    ∃ ds : List g.Dart, DartChain g.tail g.head g.Backtracks (d :: ds) ∧
      (d :: ds).getLast (List.cons_ne_nil _ _) = l := by
  induction h with
  | single d => exact ⟨[], .single d, rfl⟩
  | @cons d d' l chain forward _ ih =>
      obtain ⟨ds, hc, hl⟩ := ih
      exact ⟨d' :: ds, .cons chain forward hc, by
        rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl⟩

/-- A chain of traversals is a walk from its first traversal to its last. -/
theorem walk_of_chain : ∀ {d : g.Dart} {ds : List g.Dart},
    DartChain g.tail g.head g.Backtracks (d :: ds) →
      g.Walk d ((d :: ds).getLast (List.cons_ne_nil _ _))
  | d, [], _ => .single d
  | d, d' :: ds, .cons chain forward rest => by
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact .cons chain forward (walk_of_chain rest)

/-- **A cycle, as a list of traversals.** -/
theorem HasCycle.exists_dartCycle (h : g.HasCycle) :
    ∃ cs : List g.Dart, DartCycle g.tail g.head g.Backtracks cs := by
  obtain ⟨d, l, hw, hcl⟩ := h
  obtain ⟨ds, hc, hl⟩ := hw.exists_chain
  exact exists_dartCycle_of_closed (fun _ _ => backtracks_ends) (fun _ _ => Backtracks.symm)
    not_backtracks_self hc (hl ▸ hcl)

/-- **A cycle of traversals is a cycle.** -/
theorem hasCycle_of_dartCycle {cs : List g.Dart} (h : DartCycle g.tail g.head g.Backtracks cs) :
    g.HasCycle := by
  obtain ⟨hne, hc, hcl, -⟩ := h
  match cs, hne, hc, hcl with
  | c :: cs', _, hc, hcl => exact ⟨c, _, walk_of_chain hc, hcl⟩

/-! ## Degrees -/

/-- A traversal **inside** a list of vertices: both its ends are in it. -/
def Inside (s : List (Fin n)) (d : g.Dart) : Prop :=
  s.contains (g.tail d) = true ∧ s.contains (g.head d) = true

theorem Inside.reverse {s : List (Fin n)} {d : g.Dart} (h : g.Inside s d) :
    g.Inside s (g.reverse d) := by
  rw [Inside, tail_reverse, head_reverse]
  exact ⟨h.2, h.1⟩

/-- The contribution of one edge to a degree. -/
private def edgeDegree (s : List (Fin n)) (v : Fin n) (e : Edge n) : Nat :=
  if s.contains e.1 && s.contains e.2 then (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)
  else 0

private theorem foldl_edgeDegree (s : List (Fin n)) (v : Fin n) :
    ∀ (es : List (Edge n)) (a : Nat),
      es.foldl (fun k e => k + (if s.contains e.1 && s.contains e.2 then
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) else 0)) a =
        a + (es.map (edgeDegree s v)).sum
  | [], a => by simp
  | e :: es, a => by
      rw [List.foldl_cons, foldl_edgeDegree s v es, List.map_cons, List.sum_cons]
      unfold edgeDegree
      omega

private theorem degreeIn_eq_sum (s : List (Fin n)) (v : Fin n) :
    g.degreeIn s v = (g.edges.map (edgeDegree s v)).sum := by
  unfold degreeIn
  rw [foldl_edgeDegree, Nat.zero_add]

private theorem le_sum_map {α : Type} {f : α → Nat} :
    ∀ {L : List α} {i : Nat} (hi : i < L.length), f L[i] ≤ (L.map f).sum
  | _ :: _, 0, _ => by simp
  | _ :: L, i + 1, hi => by
      have := le_sum_map (f := f) (L := L) (i := i) (by simp at hi; omega)
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega

private theorem add_le_sum_map {α : Type} {f : α → Nat} :
    ∀ {L : List α} {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≠ j →
      f L[i] + f L[j] ≤ (L.map f).sum
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, hij => absurd rfl hij
  | _ :: L, 0, j + 1, _, hj, _ => by
      have := le_sum_map (f := f) (L := L) (i := j) (by simp at hj; omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega
  | _ :: L, i + 1, 0, hi, _, _ => by
      have := le_sum_map (f := f) (L := L) (i := i) (by simp at hi; omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega
  | _ :: L, i + 1, j + 1, hi, hj, hij => by
      have := add_le_sum_map (f := f) (L := L) (i := i) (j := j) (by simp at hi; omega)
        (by simp at hj; omega) (fun h => hij (by rw [h]))
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega

private theorem sum_map_eq_of_zero {α : Type} {f : α → Nat} :
    ∀ {L : List α} {i : Nat} (hi : i < L.length),
      (∀ (j : Nat) (hj : j < L.length), j ≠ i → f L[j] = 0) → (L.map f).sum = f L[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: L, 0, _, h => by
      have hz : (L.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact h (j + 1) (by simp; omega) (by omega)
      simp [hz]
  | a :: L, i + 1, hi, h => by
      have h0 := h 0 (by simp) (by omega)
      simp only [List.getElem_cons_zero] at h0
      have := sum_map_eq_of_zero (f := f) (L := L) (i := i) (by simp at hi; omega)
        (fun j hj hji => h (j + 1) (by simp; omega) (by omega))
      simp only [List.map_cons, List.sum_cons, h0, List.getElem_cons_succ]
      omega

theorem tail_false (j : Fin g.edges.length) : g.tail (j, false) = g.edges[j.val].1 := rfl

theorem tail_true (j : Fin g.edges.length) : g.tail (j, true) = g.edges[j.val].2 := rfl

theorem head_false (j : Fin g.edges.length) : g.head (j, false) = g.edges[j.val].2 := rfl

theorem head_true (j : Fin g.edges.length) : g.head (j, true) = g.edges[j.val].1 := rfl

private theorem inside_iff {s : List (Fin n)} (j : Fin g.edges.length) (b : Bool) :
    g.Inside s (j, b) ↔ (s.contains g.edges[j.val].1 && s.contains g.edges[j.val].2) = true := by
  cases b
  · simp only [Inside, tail_false, head_false, Bool.and_eq_true]
  · simp only [Inside, tail_true, head_true, Bool.and_eq_true]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- An edge counts towards a degree only through a traversal leaving the vertex inside the set. -/
private theorem exists_of_edgeDegree_ne_zero {s : List (Fin n)} {v : Fin n}
    {j : Fin g.edges.length} (h : edgeDegree s v g.edges[j.val] ≠ 0) :
    ∃ b, g.tail (j, b) = v ∧ g.Inside s (j, b) := by
  unfold edgeDegree at h
  cases hin : (s.contains g.edges[j.val].1 && s.contains g.edges[j.val].2)
  · rw [hin] at h
    exact absurd rfl h
  · rw [hin] at h
    by_cases h1 : g.edges[j.val].1 = v
    · exact ⟨false, h1, (inside_iff j false).mpr hin⟩
    · have h2 : g.edges[j.val].2 = v := by
        by_cases h2 : g.edges[j.val].2 = v
        · exact h2
        · simp only [h1, h2, ite_true, ite_false] at h
          exact absurd rfl h
      exact ⟨true, h2, (inside_iff j true).mpr hin⟩

private theorem edgeDegree_pos {s : List (Fin n)} {v : Fin n} {d : g.Dart}
    (hv : g.tail d = v) (hd : g.Inside s d) : 1 ≤ edgeDegree s v g.edges[d.1.val] := by
  obtain ⟨j, b⟩ := d
  have hin := (inside_iff j b).mp hd
  unfold edgeDegree
  rw [hin]
  cases b
  · rw [tail_false] at hv
    simp only [hv, ite_true]
    omega
  · rw [tail_true] at hv
    simp only [hv, ite_true]
    omega

/-- An edge counts twice towards a degree only as a loop at the vertex inside the set. -/
private theorem edgeDegree_eq_two {s : List (Fin n)} {v : Fin n} {j : Fin g.edges.length}
    (h : 2 ≤ edgeDegree s v g.edges[j.val]) :
    g.tail (j, false) = v ∧ g.tail (j, true) = v ∧ g.Inside s (j, false) := by
  unfold edgeDegree at h
  cases hin : (s.contains g.edges[j.val].1 && s.contains g.edges[j.val].2)
  · rw [hin] at h
    simp only [Bool.false_eq_true, ite_false] at h
    omega
  · rw [hin] at h
    by_cases h1 : g.edges[j.val].1 = v <;> by_cases h2 : g.edges[j.val].2 = v <;>
      simp only [h1, h2, ite_true, ite_false] at h
    · exact ⟨h1, h2, (inside_iff j false).mpr hin⟩
    all_goals omega

/-- **Two traversals leaving a vertex inside a set give it degree two there.** -/
theorem two_le_degreeIn {s : List (Fin n)} {v : Fin n} {x y : g.Dart} (hxy : x ≠ y)
    (hx : g.tail x = v) (hy : g.tail y = v) (hxs : g.Inside s x) (hys : g.Inside s y) :
    2 ≤ g.degreeIn s v := by
  rw [degreeIn_eq_sum]
  by_cases hi : x.1 = y.1
  · have hb : x.2 ≠ y.2 := fun hb => hxy (Prod.ext hi hb)
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    simp only at hi hb
    subst hi
    refine Nat.le_trans ?_ (le_sum_map (f := edgeDegree s v) j.isLt)
    have hin := (inside_iff j b).mp hxs
    unfold edgeDegree
    simp only [hin, ite_true]
    cases b <;> cases b'
    · exact absurd rfl hb
    · rw [tail_false] at hx
      rw [tail_true] at hy
      simp [hx, hy]
    · rw [tail_true] at hx
      rw [tail_false] at hy
      simp [hx, hy]
    · exact absurd rfl hb
  · have := add_le_sum_map (f := edgeDegree s v) x.1.isLt y.1.isLt
      (fun h => hi (Fin.ext h))
    have h1 := edgeDegree_pos hx hxs
    have h2 := edgeDegree_pos hy hys
    omega

/-- **A degree of two leaves a second way out**: beside any traversal, another one leaves a
vertex inside a set where it has degree at least two. -/
theorem exists_ne_of_two_le_degreeIn {s : List (Fin n)} {v : Fin n} (h : 2 ≤ g.degreeIn s v)
    (x : g.Dart) : ∃ y : g.Dart, y ≠ x ∧ g.tail y = v ∧ g.Inside s y := by
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ y : g.Dart, g.tail y = v → g.Inside s y → y = x := fun y hy hys =>
    Classical.byContradiction fun hyx => hne ⟨y, hyx, hy, hys⟩
  rw [degreeIn_eq_sum, sum_map_eq_of_zero (f := edgeDegree s v) x.1.isLt] at h
  · obtain ⟨hf, ht, hin⟩ := edgeDegree_eq_two (j := x.1) h
    have h1 := hall (x.1, false) hf hin
    have h2 := hall (x.1, true) ht ((inside_iff x.1 true).mpr ((inside_iff x.1 false).mp hin))
    exact Bool.false_ne_true (congrArg Prod.snd (h1.trans h2.symm))
  · intro j hj hji
    refine Classical.byContradiction fun hz => ?_
    obtain ⟨b, hb, hbs⟩ := exists_of_edgeDegree_ne_zero (j := ⟨j, hj⟩) hz
    exact hji (congrArg (fun d => d.1.val) (hall _ hb hbs))

/-- A vertex of positive degree inside a set is left by a traversal inside it. -/
theorem exists_of_degreeIn_pos {s : List (Fin n)} {v : Fin n} (h : 1 ≤ g.degreeIn s v) :
    ∃ x : g.Dart, g.tail x = v ∧ g.Inside s x := by
  refine Classical.byContradiction fun hne => ?_
  rw [degreeIn_eq_sum] at h
  have hz : (g.edges.map (edgeDegree s v)).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine Classical.byContradiction fun hz => ?_
    obtain ⟨b, hb, hbs⟩ := exists_of_edgeDegree_ne_zero (j := ⟨j, hj⟩) hz
    exact hne ⟨_, hb, hbs⟩
  omega

/-! ## Sets of vertices -/

theorem mem_allSubsets_of_sublist {α : Type} : ∀ {s l : List α}, s.Sublist l → s ∈ allSubsets l
  | _, _, .slnil => by simp [allSubsets]
  | _, _, .cons _ h => by
      simp only [allSubsets]
      exact List.mem_append_left _ (mem_allSubsets_of_sublist h)
  | _, _, .cons_cons _ h => by
      simp only [allSubsets]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_allSubsets_of_sublist h, rfl⟩)

theorem sublist_of_mem_allSubsets {α : Type} : ∀ {l s : List α}, s ∈ allSubsets l → s.Sublist l
  | [], s, h => by
      simp only [allSubsets, List.mem_singleton] at h
      subst h
      exact .slnil
  | x :: xs, s, h => by
      simp only [allSubsets, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨s', hs', rfl⟩
      · exact (sublist_of_mem_allSubsets h).cons x
      · exact (sublist_of_mem_allSubsets hs').cons_cons x

theorem tail_mem_of_edgesScoped (h : g.edgesScoped = true) (d : g.Dart) :
    g.tail d ∈ g.vertices := by
  have he := (List.all_eq_true.mp h) _ (List.getElem_mem d.1.isLt)
  rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at he
  obtain ⟨i, b⟩ := d
  cases b
  · exact he.1
  · exact he.2

theorem head_mem_of_edgesScoped (h : g.edgesScoped = true) (d : g.Dart) :
    g.head d ∈ g.vertices := by
  rw [← tail_reverse]
  exact tail_mem_of_edgesScoped h _

/-- Every traversal, in a list. -/
def darts : List g.Dart :=
  (List.finRange g.edges.length).flatMap fun i => [(i, false), (i, true)]

theorem mem_darts (d : g.Dart) : d ∈ g.darts := by
  obtain ⟨i, b⟩ := d
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  cases b <;> simp

/-! ## Acyclicity -/

/-- **The forest check is acyclicity**: it holds exactly when every edge joins two of the
graph's vertices and no non-backtracking walk returns to the vertex it left. -/
theorem forest_eq_true_iff : g.forest = true ↔ g.edgesScoped = true ∧ ¬ g.HasCycle := by
  constructor
  · intro h
    unfold forest at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hsc, hall⟩ := h
    refine ⟨hsc, fun hcyc => ?_⟩
    obtain ⟨cs, hcs⟩ := hcyc.exists_dartCycle
    classical
    let s := g.vertices.filter (fun v => decide (∃ x ∈ cs, g.tail x = v))
    have hmem : ∀ x ∈ cs, g.tail x ∈ s := fun x hx =>
      List.mem_filter.mpr ⟨tail_mem_of_edgesScoped hsc x, decide_eq_true ⟨x, hx, rfl⟩⟩
    have hs := hall s (mem_allSubsets_of_sublist List.filter_sublist)
    rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at hs
    rcases hs with hs | ⟨v, hv, hdeg⟩
    · obtain ⟨hne, -⟩ := hcs
      have := hmem _ (List.head_mem hne)
      rw [hs] at this
      exact List.not_mem_nil this
    · obtain ⟨-, x, hx, rfl⟩ := List.mem_filter.mp hv |>.imp id (of_decide_eq_true ·)
      obtain ⟨⟨y, hy, hyx, hxy⟩, ⟨z, hz, hzx⟩⟩ := hcs.pred_succ hx
      have h2 := two_le_degreeIn (s := s) (x := x) (y := g.reverse y) hxy rfl
        (by rw [tail_reverse, hyx])
        ⟨List.contains_iff_mem.mpr (hmem x hx), List.contains_iff_mem.mpr (hzx ▸ hmem z hz)⟩
        ⟨List.contains_iff_mem.mpr (by rw [tail_reverse, hyx]; exact hmem x hx),
          List.contains_iff_mem.mpr (by rw [head_reverse]; exact hmem y hy)⟩
      have := of_decide_eq_true hdeg
      omega
  · rintro ⟨hsc, hno⟩
    unfold forest
    rw [hsc, Bool.true_and, List.all_eq_true]
    intro s _
    refine Classical.byContradiction fun hbad => ?_
    rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at hbad
    have hne : s ≠ [] := fun h => hbad (Or.inl h)
    have hdeg : ∀ v ∈ s, 2 ≤ g.degreeIn s v := fun v hv => by
      have : ¬ g.degreeIn s v ≤ 1 := fun h => hbad (Or.inr ⟨v, hv, decide_eq_true h⟩)
      omega
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil s hne
    obtain ⟨x₀, -, hx₀s⟩ := exists_of_degreeIn_pos (g := g) (s := s) (v := v₀)
      (by have := hdeg v₀ hv₀; omega)
    have hnext : ∀ x : g.Dart, g.Inside s x →
        ∃ y, g.Inside s y ∧ g.tail y = g.head x ∧ y ≠ g.reverse x := by
      intro x hx
      obtain ⟨y, hyx, hy, hys⟩ :=
        exists_ne_of_two_le_degreeIn (hdeg _ (List.contains_iff_mem.mp hx.2)) (g.reverse x)
      exact ⟨y, hys, hy, hyx⟩
    classical
    let next : g.Dart → g.Dart := fun x =>
      if h : g.Inside s x then Classical.choose (hnext x h) else x
    let f : Nat → g.Dart := fun k => Nat.rec x₀ (fun _ x => next x) k
    have hf : ∀ k, g.Inside s (f k) ∧ g.tail (f (k + 1)) = g.head (f k) ∧
        f (k + 1) ≠ g.reverse (f k) := by
      intro k
      induction k with
      | zero =>
          have h := Classical.choose_spec (hnext x₀ hx₀s)
          refine ⟨hx₀s, ?_⟩
          change g.tail (next x₀) = g.head x₀ ∧ next x₀ ≠ g.reverse x₀
          simp only [next, hx₀s, dite_true]
          exact h.2
      | succ k ih =>
          obtain ⟨hin, -⟩ := ih
          have hspec := Classical.choose_spec (hnext (f k) hin)
          have hfk : f (k + 1) = Classical.choose (hnext (f k) hin) := by
            change next (f k) = _
            simp only [next, hin, dite_true]
          have hin' : g.Inside s (f (k + 1)) := hfk ▸ hspec.1
          have hspec' := Classical.choose_spec (hnext (f (k + 1)) hin')
          have hfk' : f (k + 1 + 1) = Classical.choose (hnext (f (k + 1)) hin') := by
            change next (f (k + 1)) = _
            simp only [next, hin', dite_true]
          rw [hfk']
          exact ⟨hin', hspec'.2⟩
    have hwalk : ∀ k a, g.Walk (f a) (f (a + k)) := by
      intro k
      induction k with
      | zero => exact fun a => .single _
      | succ k ih =>
          intro a
          have := ih (a + 1)
          rw [show a + 1 + k = a + (k + 1) by omega] at this
          exact .cons (hf a).2.1 (hf a).2.2 this
    obtain ⟨i, j, hij, hfij⟩ := exists_lt_eq f g.darts (fun k => mem_darts _)
    have hj : j = i + (j - 1 - i) + 1 := by omega
    refine hno ⟨f i, f (i + (j - 1 - i)), hwalk _ _, ?_⟩
    rw [← (hf _).2.1, ← hj, hfij]

/-! ## Connectivity -/

private theorem contains_eq_false_iff {s : List (Fin n)} {v : Fin n} :
    s.contains v = false ↔ v ∉ s := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

/-- A path from inside a set to outside it crosses it. -/
theorem Reach.exists_crossing {s : List (Fin n)} {u v : Fin n} (h : g.Reach u v) (hu : u ∈ s)
    (hv : v ∉ s) : ∃ d : g.Dart, g.tail d ∈ s ∧ g.head d ∉ s := by
  induction h with
  | refl => exact absurd hu hv
  | step d _ ih =>
      by_cases hd : g.head d ∈ s
      · exact ih hd hv
      · exact ⟨d, hu, hd⟩

/-- **The connectivity check is reachability**: for a graph whose edges join its vertices, it
holds exactly when any two vertices are joined by a path. -/
theorem connected_eq_true_iff (hsc : g.edgesScoped = true) :
    g.connected = true ↔ ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, g.Reach u v := by
  constructor
  · intro h u hu v hv
    unfold connected at h
    rw [List.all_eq_true] at h
    classical
    let s := g.vertices.filter (fun w => decide (g.Reach u w))
    have hmem : ∀ w, w ∈ s ↔ w ∈ g.vertices ∧ g.Reach u w := fun w => by
      simp only [s, List.mem_filter, decide_eq_true_eq]
    have hs := h s (mem_allSubsets_of_sublist List.filter_sublist)
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', contains_eq_false_iff, List.contains_iff_mem] at hs
    rcases hs with (hs | hs) | ⟨e, he, hcross⟩
    · have := (hmem u).mpr ⟨hu, .refl u⟩
      rw [hs] at this
      exact absurd this List.not_mem_nil
    · rw [List.filter_eq_nil_iff] at hs
      have := hs v hv
      rw [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at this
      exact ((hmem v).mp this).2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exfalso
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd := Reach.single (g := g) (⟨i, hi⟩, false)
        rw [tail_false, head_false] at hd
        exact h2 ((hmem _).mpr ⟨head_mem_of_edgesScoped hsc (⟨i, hi⟩, false),
          ((hmem _).mp h1).2.trans hd⟩)
      · have hd := Reach.single (g := g) (⟨i, hi⟩, true)
        rw [tail_true, head_true] at hd
        exact h2 ((hmem _).mpr ⟨head_mem_of_edgesScoped hsc (⟨i, hi⟩, true),
          ((hmem _).mp h1).2.trans hd⟩)
  · intro h
    unfold connected
    rw [List.all_eq_true]
    intro s hs
    rw [Bool.or_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff]
    by_cases hse : s = []
    · exact Or.inl (Or.inl hse)
    by_cases hce : g.vertices.filter (fun v => !s.contains v) = []
    · exact Or.inl (Or.inr hce)
    refine Or.inr ?_
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil s hse
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hce
    have huV : u ∈ g.vertices := (sublist_of_mem_allSubsets hs).subset hu
    rw [List.mem_filter, Bool.not_eq_true', contains_eq_false_iff] at hv
    obtain ⟨⟨i, b⟩, hd1, hd2⟩ := (h u huV v hv.1).exists_crossing hu hv.2
    refine List.any_eq_true.mpr ⟨g.edges[i], List.getElem_mem _, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem]
    cases b
    · rw [tail_false] at hd1
      rw [head_false] at hd2
      exact Or.inl ⟨hd1, hd2⟩
    · rw [tail_true] at hd1
      rw [head_true] at hd2
      exact Or.inr ⟨hd1, hd2⟩

/-! ## Trees -/

private theorem sum_map_erase {α : Type} [BEq α] [LawfulBEq α] {L : List α} {e : α} (he : e ∈ L)
    (f : α → Nat) : (L.map f).sum = f e + ((L.erase e).map f).sum := by
  rw [((List.perm_cons_erase he).map f).sum_nat, List.map_cons, List.sum_cons]

private theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ L : List α, (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: L => by
      simp only [List.map_cons, List.sum_cons, sum_map_add f g L]
      omega

private theorem sum_map_le {α : Type} {f g : α → Nat} :
    ∀ {L : List α}, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl _
  | x :: L, h => by
      simp only [List.map_cons, List.sum_cons]
      have := sum_map_le (L := L) fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      omega

private theorem sum_map_ite_eq' {v : Fin n} :
    ∀ L : List (Fin n), (L.map fun w => if v = w then 1 else 0).sum = L.count v
  | [] => rfl
  | w :: L => by
      simp only [List.map_cons, List.sum_cons, List.count_cons, sum_map_ite_eq' L]
      by_cases h : v = w
      · subst h
        simp only [ite_true, BEq.rfl]
        omega
      · simp only [h, ite_false, beq_iff_eq, Ne.symm h]
        omega

/-- In a graph whose edges join its vertices, an edge counts at its ends among all vertices. -/
private theorem edgeDegree_vertices (hsc : g.edgesScoped = true) {e : Edge n} (he : e ∈ g.edges)
    (v : Fin n) :
    edgeDegree g.vertices v e = (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
  have h := (List.all_eq_true.mp hsc) e he
  unfold edgeDegree
  rw [h]
  rfl

/-- **The handshake lemma**: the degrees of the vertices add up to twice the number of edges. -/
theorem sum_degreeIn_vertices (hsc : g.edgesScoped = true) (hnd : g.vertices.Nodup) :
    (g.vertices.map (g.degreeIn g.vertices)).sum = 2 * g.edges.length := by
  have hswap : ∀ (E : List (Edge n)), (∀ e ∈ E, e ∈ g.edges) →
      (g.vertices.map fun v => (E.map (edgeDegree g.vertices v)).sum).sum = 2 * E.length := by
    intro E
    induction E with
    | nil =>
        intro _
        simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero]
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro x hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        rfl
    | cons e E ih =>
        intro hE
        have he := hE e List.mem_cons_self
        simp only [List.map_cons, List.sum_cons]
        rw [sum_map_add (fun v => edgeDegree g.vertices v e)
          (fun v => (E.map (edgeDegree g.vertices v)).sum), ih fun e' he' => hE e'
            (List.mem_cons_of_mem _ he')]
        have hends := (List.all_eq_true.mp hsc) e he
        rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hends
        have h2 : (g.vertices.map fun v => edgeDegree g.vertices v e).sum = 2 := by
          simp only [edgeDegree_vertices hsc he]
          rw [sum_map_add, sum_map_ite_eq', sum_map_ite_eq', hnd.count_of_mem hends.1,
            hnd.count_of_mem hends.2]
        rw [h2, List.length_cons]
        omega
  have := hswap g.edges (fun e he => he)
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro v _
  exact degreeIn_eq_sum _ _

/-- A vertex's degree inside a set is at most its degree among all vertices. -/
private theorem degreeIn_le_vertices (hsc : g.edgesScoped = true) (s : List (Fin n)) (v : Fin n) :
    g.degreeIn s v ≤ g.degreeIn g.vertices v := by
  rw [degreeIn_eq_sum, degreeIn_eq_sum]
  refine sum_map_le fun e he => ?_
  rw [edgeDegree_vertices hsc he]
  unfold edgeDegree
  split <;> omega

/-- **A leaf**: `v` is an end of the edge `e` and of no other edge, and `e` is not a loop. -/
structure IsLeaf (g : SwitchingGraph n) (v : Fin n) (e : Edge n) : Prop where
  mem : e ∈ g.edges
  ends : (e.1 = v ∧ e.2 ≠ v) ∨ (e.2 = v ∧ e.1 ≠ v)
  others : ∀ e' ∈ g.edges.erase e, e'.1 ≠ v ∧ e'.2 ≠ v

/-- **A vertex of degree one is a leaf.** -/
theorem exists_isLeaf (hsc : g.edgesScoped = true) {v : Fin n} (h : g.degreeIn g.vertices v = 1) :
    ∃ e, g.IsLeaf v e := by
  rw [degreeIn_eq_sum] at h
  obtain ⟨e, he, hpos⟩ : ∃ e ∈ g.edges, 0 < edgeDegree g.vertices v e := by
    refine Classical.byContradiction fun hne => ?_
    have : (g.edges.map (edgeDegree g.vertices v)).sum = 0 := by
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro k hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact Nat.eq_zero_of_not_pos fun hp => hne ⟨e, he, hp⟩
    omega
  rw [sum_map_erase he] at h
  have hrest : ∀ e' ∈ g.edges.erase e, edgeDegree g.vertices v e' = 0 := by
    intro e' he'
    have : ((g.edges.erase e).map (edgeDegree g.vertices v)).sum = 0 := by omega
    rw [List.sum_eq_zero_iff_forall_eq_nat] at this
    exact this _ (List.mem_map.mpr ⟨e', he', rfl⟩)
  refine ⟨e, ⟨he, ?_, fun e' he' => ?_⟩⟩
  · have h1 : edgeDegree g.vertices v e = 1 := by omega
    rw [edgeDegree_vertices hsc he] at h1
    by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;> simp [h₁, h₂] at h1
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨h₂, h₁⟩
  · have h0 := hrest e' he'
    rw [edgeDegree_vertices hsc (List.mem_of_mem_erase he')] at h0
    by_cases h₁ : e'.1 = v <;> by_cases h₂ : e'.2 = v <;> simp [h₁, h₂] at h0
    exact ⟨h₁, h₂⟩

/-- The graph without a leaf and its edge. -/
def removeLeaf (g : SwitchingGraph n) (v : Fin n) (e : Edge n) : SwitchingGraph n :=
  ⟨g.vertices.erase v, g.edges.erase e⟩

private theorem degreeIn_removeLeaf {v : Fin n} {e : Edge n} (he : e ∈ g.edges)
    (s : List (Fin n)) (w : Fin n) :
    g.degreeIn s w = edgeDegree s w e + (g.removeLeaf v e).degreeIn s w := by
  rw [degreeIn_eq_sum, degreeIn_eq_sum, sum_map_erase he]
  rfl

theorem IsLeaf.edgesScoped {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true)
    (hl : g.IsLeaf v e) : (g.removeLeaf v e).edgesScoped = true := by
  unfold SwitchingGraph.edgesScoped removeLeaf
  rw [List.all_eq_true]
  intro e' he'
  have h := (List.all_eq_true.mp hsc) e' (List.mem_of_mem_erase he')
  rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h ⊢
  obtain ⟨h₁, h₂⟩ := hl.others e' he'
  exact ⟨(List.mem_erase_of_ne h₁).mpr h.1, (List.mem_erase_of_ne h₂).mpr h.2⟩

/-- The other end of a leaf's edge. -/
private theorem IsLeaf.exists_other {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true)
    (hl : g.IsLeaf v e) :
    ∃ x, x ≠ v ∧ x ∈ g.vertices ∧ ((e.1 = v ∧ e.2 = x) ∨ (e.2 = v ∧ e.1 = x)) := by
  have h := (List.all_eq_true.mp hsc) e hl.mem
  rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  rcases hl.ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨e.2, h₂, h.2, .inl ⟨h₁, rfl⟩⟩
  · exact ⟨e.1, h₂, h.1, .inr ⟨h₁, rfl⟩⟩

private theorem not_contains_iff {s : List (Fin n)} {v : Fin n} :
    (!s.contains v) = true ↔ v ∉ s := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]

/-- **Removing a leaf keeps a graph connected.** -/
theorem IsLeaf.connected {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true)
    (hnd : g.vertices.Nodup) (hl : g.IsLeaf v e) (hc : g.connected = true) :
    (g.removeLeaf v e).connected = true := by
  obtain ⟨x, hxv, hxV, hex⟩ := hl.exists_other hsc
  have hvV : v ∈ g.vertices := by
    have h := (List.all_eq_true.mp hsc) e hl.mem
    rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
    rcases hex with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact h₁ ▸ h.1
    · exact h₁ ▸ h.2
  unfold SwitchingGraph.connected at hc ⊢
  rw [List.all_eq_true] at hc ⊢
  intro s hs
  simp only [removeLeaf] at hs ⊢
  have hsV' := sublist_of_mem_allSubsets hs
  have hsV : s.Sublist g.vertices := hsV'.trans List.erase_sublist
  have hmemV' : ∀ {y}, y ∈ g.vertices.erase v ↔ y ≠ v ∧ y ∈ g.vertices := hnd.mem_erase_iff
  have hvs : v ∉ s := fun hv => (hmemV'.mp (hsV'.subset hv)).1 rfl
  rw [Bool.or_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff]
  by_cases hse : s = []
  · exact .inl (.inl hse)
  by_cases hce : (g.vertices.erase v).filter (fun y => !s.contains y) = []
  · exact .inl (.inr hce)
  refine .inr ?_
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil s hse
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hce
  rw [List.mem_filter, not_contains_iff, hmemV'] at hw
  have hcross : ∀ (t : List (Fin n)), t ∈ allSubsets g.vertices → (∃ y ∈ t, True) →
      (∃ y ∈ g.vertices, y ∉ t) →
        ∃ e' ∈ g.edges, (e'.1 ∈ t ∧ e'.2 ∉ t) ∨ (e'.2 ∈ t ∧ e'.1 ∉ t) := by
    rintro t ht ⟨y, hy, -⟩ ⟨y', hy', hy't⟩
    have h := hc t ht
    rw [Bool.or_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff,
      List.any_eq_true] at h
    rcases h with (h | h) | ⟨e', he', h⟩
    · rw [h] at hy
      exact absurd hy List.not_mem_nil
    · exact absurd (List.mem_filter.mpr ⟨hy', not_contains_iff.mpr hy't⟩) (h ▸ List.not_mem_nil)
    · refine ⟨e', he', ?_⟩
      simpa only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, not_contains_iff]
        using h
  have hgoal : ∀ e' ∈ g.edges.erase e, ((e'.1 ∈ s ∧ e'.2 ∉ s) ∨ (e'.2 ∈ s ∧ e'.1 ∉ s)) →
      (g.edges.erase e).any (fun e => (s.contains e.1 && !s.contains e.2) ||
        (s.contains e.2 && !s.contains e.1)) = true := by
    intro e' he' h
    refine List.any_eq_true.mpr ⟨e', he', ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, not_contains_iff]
      using h
  have hedge : ∀ e' ∈ g.edges, e' ≠ e → e' ∈ g.edges.erase e := fun e' he' hne =>
    (List.mem_erase_of_ne hne).mpr he'
  by_cases hx : x ∈ s
  · classical
    let t := g.vertices.filter (fun y => decide (y ∈ s ∨ y = v))
    have hmt : ∀ y, y ∈ t ↔ y ∈ g.vertices ∧ (y ∈ s ∨ y = v) := fun y => by
      simp only [t, List.mem_filter, decide_eq_true_eq]
    have hwt : w ∉ t := fun h => by
      rcases ((hmt w).mp h).2 with h | h
      · exact hw.2 h
      · exact hw.1.1 h
    obtain ⟨e', he', h⟩ := hcross t (mem_allSubsets_of_sublist List.filter_sublist)
      ⟨u, (hmt u).mpr ⟨hsV.subset hu, .inl hu⟩, trivial⟩ ⟨w, hw.1.2, hwt⟩
    have hne : e' ≠ e := by
      rintro rfl
      rcases hex with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        first
        | exact h ((hmt _).mpr ⟨by rw [h₁]; exact hvV, .inr h₁⟩)
        | exact h ((hmt _).mpr ⟨by rw [h₂]; exact hxV, .inl (h₂ ▸ hx)⟩)
    have he'' := hedge e' he' hne
    obtain ⟨h₁, h₂⟩ := hl.others e' he''
    have hiff : ∀ {y}, y ≠ v → (y ∈ t ↔ y ∈ s) := fun {y} hy =>
      ⟨fun h => ((hmt y).mp h).2.resolve_right hy, fun h => (hmt y).mpr ⟨hsV.subset h, .inl h⟩⟩
    refine hgoal e' he'' ?_
    rw [← hiff h₁, ← hiff h₂]
    exact h
  · obtain ⟨e', he', h⟩ := hcross s (mem_allSubsets_of_sublist hsV) ⟨u, hu, trivial⟩
      ⟨w, hw.1.2, hw.2⟩
    have hne : e' ≠ e := by
      rintro rfl
      rcases hex with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      all_goals
        first
        | exact hvs (h₁ ▸ h)
        | exact hx (h₂ ▸ h)
    exact hgoal e' (hedge e' he' hne) h

/-- A traversal leaving a vertex inside a set gives it degree one there. -/
theorem one_le_degreeIn {s : List (Fin n)} {v : Fin n} {x : g.Dart} (hx : g.tail x = v)
    (hxs : g.Inside s x) : 1 ≤ g.degreeIn s v := by
  rw [degreeIn_eq_sum]
  exact Nat.le_trans (edgeDegree_pos hx hxs) (le_sum_map (f := edgeDegree s v) x.1.isLt)

/-- A leaf has degree one. -/
theorem IsLeaf.degreeIn {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true) (hl : g.IsLeaf v e) :
    g.degreeIn g.vertices v = 1 := by
  rw [degreeIn_removeLeaf hl.mem, edgeDegree_vertices hsc hl.mem]
  have h0 : (g.removeLeaf v e).degreeIn g.vertices v = 0 := by
    rw [degreeIn_eq_sum, List.sum_eq_zero_iff_forall_eq_nat]
    intro k hk
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk
    have ⟨h₁, h₂⟩ := hl.others e' he'
    unfold edgeDegree
    rw [ite_eq_right h₁, ite_eq_right h₂]
    split <;> rfl
  rw [h0]
  rcases hl.ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- **Removing a leaf keeps a forest.** -/
theorem IsLeaf.forest {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true) (hl : g.IsLeaf v e)
    (hf : g.forest = true) : (g.removeLeaf v e).forest = true := by
  unfold SwitchingGraph.forest at hf ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hf ⊢
  refine ⟨hl.edgesScoped hsc, fun s hs => ?_⟩
  have hsV : s ∈ allSubsets g.vertices := mem_allSubsets_of_sublist
    ((sublist_of_mem_allSubsets hs).trans List.erase_sublist)
  have h := hf.2 s hsV
  rw [Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with h | ⟨y, hy, hdeg⟩
  · exact .inl h
  · refine .inr ⟨y, hy, decide_eq_true ?_⟩
    have := of_decide_eq_true hdeg
    rw [degreeIn_removeLeaf (v := v) hl.mem] at this
    omega

/-- **A forest after a leaf is removed was a forest.** -/
theorem IsLeaf.forest_of {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true)
    (hl : g.IsLeaf v e) (hf : (g.removeLeaf v e).forest = true) : g.forest = true := by
  unfold SwitchingGraph.forest at hf ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hf ⊢
  refine ⟨hsc, fun s hs => ?_⟩
  rw [Bool.or_eq_true, List.any_eq_true]
  by_cases hv : v ∈ s
  · refine .inr ⟨v, hv, decide_eq_true ?_⟩
    have := degreeIn_le_vertices hsc s v
    rw [hl.degreeIn hsc] at this
    exact this
  · have hs' : s ∈ allSubsets (g.removeLeaf v e).vertices := by
      refine mem_allSubsets_of_sublist ?_
      rw [← List.erase_of_not_mem hv]
      exact (sublist_of_mem_allSubsets hs).erase v
    have h := hf.2 s hs'
    rw [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨y, hy, hdeg⟩
    · exact .inl h
    · refine .inr ⟨y, hy, decide_eq_true ?_⟩
      have := of_decide_eq_true hdeg
      rw [degreeIn_removeLeaf (v := v) hl.mem]
      have he0 : edgeDegree s y e = 0 := by
        unfold edgeDegree
        have hnot : (s.contains e.1 && s.contains e.2) = false := by
          rcases hl.ends with ⟨h₁, -⟩ | ⟨h₁, -⟩
          · rw [h₁]
            simp [hv]
          · rw [h₁]
            simp [hv]
        rw [hnot]
        rfl
      omega

/-- A vertex of a connected graph with another vertex has degree at least one. -/
private theorem one_le_degreeIn_of_connected (hsc : g.edgesScoped = true) (hnd : g.vertices.Nodup)
    (hc : g.connected = true) (h2 : 2 ≤ g.vertices.length) {v : Fin n} (hv : v ∈ g.vertices) :
    1 ≤ g.degreeIn g.vertices v := by
  obtain ⟨w, hw, hwv⟩ := exists_ne_of_two_le hnd h2 v
  have hr := (connected_eq_true_iff hsc).mp hc v hv w hw
  obtain ⟨d, hd₁, -⟩ := hr.exists_crossing (s := [v]) (List.mem_singleton_self v)
    (fun h => hwv (List.mem_singleton.mp h))
  exact one_le_degreeIn (List.mem_singleton.mp hd₁)
    ⟨List.contains_iff_mem.mpr (tail_mem_of_edgesScoped hsc d),
      List.contains_iff_mem.mpr (head_mem_of_edgesScoped hsc d)⟩

/-- A connected graph has a leaf when some vertex of it has degree at most one. -/
private theorem exists_leaf (hsc : g.edgesScoped = true) (hnd : g.vertices.Nodup)
    (hc : g.connected = true) (h2 : 2 ≤ g.vertices.length) {v : Fin n} (hv : v ∈ g.vertices)
    (hdeg : g.degreeIn g.vertices v ≤ 1) : ∃ e, g.IsLeaf v e :=
  exists_isLeaf hsc (by have := one_le_degreeIn_of_connected hsc hnd hc h2 hv; omega)

private theorem removeLeaf_length {v : Fin n} {e : Edge n} (hl : g.IsLeaf v e)
    (hv : v ∈ g.vertices) :
    (g.removeLeaf v e).vertices.length + 1 = g.vertices.length ∧
      (g.removeLeaf v e).edges.length + 1 = g.edges.length := by
  simp only [removeLeaf]
  rw [List.length_erase_of_mem hv, List.length_erase_of_mem hl.mem]
  have h1 : 0 < g.vertices.length := List.length_pos_of_mem hv
  have h2 : 0 < g.edges.length := List.length_pos_of_mem hl.mem
  omega

private theorem IsLeaf.vertex_mem {v : Fin n} {e : Edge n} (hsc : g.edgesScoped = true)
    (hl : g.IsLeaf v e) : v ∈ g.vertices := by
  have h := (List.all_eq_true.mp hsc) e hl.mem
  rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  rcases hl.ends with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · exact h₁ ▸ h.1
  · exact h₁ ▸ h.2

/-- **A connected forest has one edge fewer than vertices.** -/
theorem edges_length_of_forest : ∀ (m : Nat) (g : SwitchingGraph n), g.vertices.length = m + 1 →
    g.edgesScoped = true → g.vertices.Nodup → g.connected = true → g.forest = true →
      g.edges.length = m
  | 0, g, hlen, hsc, _, _, hf => by
      obtain ⟨v, hV⟩ : ∃ v, g.vertices = [v] := by
        match h : g.vertices, hlen with
        | [v], _ => exact ⟨v, rfl⟩
      match hE : g.edges with
      | [] => rfl
      | e :: _ =>
          exfalso
          have he : e ∈ g.edges := by rw [hE]; exact List.mem_cons_self
          have hends := (List.all_eq_true.mp hsc) e he
          rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem, hV,
            List.mem_singleton, List.mem_singleton] at hends
          unfold SwitchingGraph.forest at hf
          rw [Bool.and_eq_true, List.all_eq_true] at hf
          have h := hf.2 [v] (by rw [← hV]; exact mem_allSubsets_of_sublist (List.Sublist.refl _))
          rw [Bool.or_eq_true, List.any_eq_true] at h
          rcases h with h | ⟨y, hy, hdeg⟩
          · cases h
          · rw [List.mem_singleton] at hy
            subst hy
            have h2 : 2 ≤ g.degreeIn [y] y := by
              rw [degreeIn_eq_sum, sum_map_erase he]
              unfold edgeDegree
              simp [hends.1, hends.2]
            have := of_decide_eq_true hdeg
            omega
  | m + 1, g, hlen, hsc, hnd, hc, hf => by
      unfold SwitchingGraph.forest at hf
      have hf' := hf
      rw [Bool.and_eq_true, List.all_eq_true] at hf'
      have h := hf'.2 g.vertices (mem_allSubsets_of_sublist (List.Sublist.refl _))
      rw [Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff] at h
      rcases h with h | ⟨v, hv, hdeg⟩
      · rw [h] at hlen
        cases hlen
      · obtain ⟨e, hl⟩ := exists_leaf hsc hnd hc (by omega) hv (of_decide_eq_true hdeg)
        obtain ⟨hv', he'⟩ := removeLeaf_length hl hv
        have := edges_length_of_forest m (g.removeLeaf v e) (by omega) (hl.edgesScoped hsc)
          (hnd.erase v) (hl.connected hsc hnd hc) (hl.forest hsc hf)
        omega

/-- **A connected graph with one edge fewer than vertices is a forest.** -/
theorem forest_of_edges_length : ∀ (m : Nat) (g : SwitchingGraph n), g.vertices.length = m + 1 →
    g.edgesScoped = true → g.vertices.Nodup → g.connected = true → g.edges.length = m →
      g.forest = true
  | 0, g, _, hsc, _, _, hE => by
      unfold SwitchingGraph.forest
      rw [hsc, Bool.true_and, List.all_eq_true]
      intro s _
      rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true]
      rcases s with _ | ⟨y, s⟩
      · exact .inl rfl
      · refine .inr ⟨y, List.mem_cons_self, decide_eq_true ?_⟩
        rw [degreeIn_eq_sum, List.length_eq_zero_iff.mp hE]
        simp
  | m + 1, g, hlen, hsc, hnd, hc, hE => by
      have hsum := sum_degreeIn_vertices hsc hnd
      obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ g.vertices, g.degreeIn g.vertices v ≤ 1 := by
        refine Classical.byContradiction fun hne => ?_
        have hge : (g.vertices.map fun _ => 2).sum ≤ (g.vertices.map (g.degreeIn g.vertices)).sum :=
          sum_map_le fun v hv => by
            have : ¬ g.degreeIn g.vertices v ≤ 1 := fun h => hne ⟨v, hv, h⟩
            omega
        have hconst : (g.vertices.map fun _ => 2).sum = 2 * g.vertices.length := by
          clear hge
          induction g.vertices with
          | nil => rfl
          | cons x L ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
              omega
        omega
      obtain ⟨e, hl⟩ := exists_leaf hsc hnd hc (by omega) hv hdeg
      obtain ⟨hv', he'⟩ := removeLeaf_length hl hv
      exact hl.forest_of hsc (forest_of_edges_length m (g.removeLeaf v e) (by omega)
        (hl.edgesScoped hsc) (hnd.erase v) (hl.connected hsc hnd hc) (by omega))

/-- **The tree check is "a connected forest"**: for a graph whose vertices are listed once,
`tree`'s count of edges holds, beside connectivity, exactly when there is no cycle. -/
theorem tree_eq_true_iff (hnd : g.vertices.Nodup) :
    g.tree = true ↔ g.forest = true ∧ g.connected = true ∧ g.vertices ≠ [] := by
  unfold SwitchingGraph.tree
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hsc, hne⟩, hc⟩, hlen⟩
    refine ⟨forest_of_edges_length (g.vertices.length - 1) g (by
      have := List.length_pos_iff.mpr hne; omega) hsc hnd hc (by omega), hc, hne⟩
  · rintro ⟨hf, hc, hne⟩
    have hsc : g.edgesScoped = true := by
      unfold SwitchingGraph.forest at hf
      exact (Bool.and_eq_true _ _).mp hf |>.1
    refine ⟨⟨⟨hsc, hne⟩, hc⟩, ?_⟩
    have := edges_length_of_forest (g.vertices.length - 1) g
      (by have := List.length_pos_iff.mpr hne; omega) hsc hnd hc hf
    have := List.length_pos_iff.mpr hne
    omega

end SwitchingGraph

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The switchings `allChoices` lists are the choices of one premise per par link.** -/
theorem mem_allChoices : ∀ {k : Nat} {c : List Bool}, c ∈ allChoices k ↔ c.length = k
  | 0, c => by
      simp only [allChoices, List.mem_singleton, List.length_eq_zero_iff]
  | k + 1, c => by
      simp only [allChoices, List.mem_append, List.mem_map, mem_allChoices]
      constructor
      · rintro (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) <;> simp [hc']
      · intro h
        match c, h with
        | false :: c', h => exact Or.inl ⟨c', by simpa using h, rfl⟩
        | true :: c', h => exact Or.inr ⟨c', by simpa using h, rfl⟩

/-- In a well-formed structure, every edge of a switching graph joins live positions. -/
theorem switching_edgesScoped (hwf : p.WellFormed = true) (c : List Bool) :
    (p.switching c).edgesScoped = true := by
  obtain ⟨-, hax, hlk, hcut, -⟩ := (wellFormed_iff p).mp hwf
  unfold SwitchingGraph.edgesScoped switching
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rintro e (((he | ⟨l, hl, he | he⟩) | ⟨⟨l, b⟩, hlb, rfl⟩) | he)
  · exact hax e he
  · subst he
    have := hlk l (List.mem_append_left _ hl)
    exact ⟨this.1, this.2.1⟩
  · subst he
    have := hlk l (List.mem_append_left _ hl)
    exact ⟨this.1, this.2.2⟩
  · have := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    cases b
    · exact ⟨this.1, this.2.1⟩
    · exact ⟨this.1, this.2.2⟩
  · exact ⟨(hcut e he).1, (hcut e he).2.1⟩

/-- **Correctness for MLL+MIX, in terms of cycles**: well formed, and no switching graph has a
cycle, for any choice of one premise per par link. -/
theorem correctMIX_iff : p.CorrectMIX = true ↔
    p.WellFormed = true ∧
      ∀ c : List Bool, c.length = p.pars.length → ¬ (p.switching c).HasCycle := by
  unfold CorrectMIX
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, fun c hc => ((p.switching c).forest_eq_true_iff.mp (h c (mem_allChoices.mpr hc))).2⟩
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, fun c hc => (p.switching c).forest_eq_true_iff.mpr
      ⟨switching_edgesScoped hwf c, h c (mem_allChoices.mp hc)⟩⟩

/-- **Correctness for MLL, as acyclicity and connectivity** (the form of ES2022 Thm 4.26's
condition): a structure passes the library's tree check on every switching graph exactly when
it is well formed, has a live position, and every switching graph is a forest and connected. -/
theorem correctMLL_iff : p.CorrectMLL = true ↔
    p.WellFormed = true ∧ p.live ≠ [] ∧ ∀ c : List Bool, c.length = p.pars.length →
      (p.switching c).forest = true ∧ (p.switching c).connected = true := by
  unfold CorrectMLL
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hwf, h⟩
    have hnd : (p.switching []).vertices.Nodup := ((wellFormed_iff p).mp hwf).1
    have htree : ∀ c : List Bool, c.length = p.pars.length →
        (p.switching c).forest = true ∧ (p.switching c).connected = true ∧ p.live ≠ [] :=
      fun c hc => ((p.switching c).tree_eq_true_iff hnd).mp (h c (mem_allChoices.mpr hc))
    exact ⟨hwf, (htree (List.replicate p.pars.length false) List.length_replicate).2.2,
      fun c hc => ⟨(htree c hc).1, (htree c hc).2.1⟩⟩
  · rintro ⟨hwf, hne, h⟩
    have hnd : (p.switching []).vertices.Nodup := ((wellFormed_iff p).mp hwf).1
    exact ⟨hwf, fun c hc => ((p.switching c).tree_eq_true_iff hnd).mpr
      ⟨(h c (mem_allChoices.mp hc)).1, (h c (mem_allChoices.mp hc)).2, hne⟩⟩

end ProofStructure

end TranscendentalSyntax.MLL
