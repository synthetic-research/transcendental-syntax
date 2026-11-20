import TranscendentalSyntax.Sequentialisation

/-!
# Every cut-free MLL+MIX derivation is `CorrectMIX`, independently of the semantics

The converse direction that #323's review (section 3) asked for in #58's C3 programme: the
structure of every cut-free MLL+MIX derivation passes the library's Danos–Regnier criterion for
MLL+MIX. A reconstruction (#58's evidence label 6): the derivations are #321's minimal cut-free
calculus (`Derivation`: axiom, ⅋, ⊗, MIX, adjacent exchange), the structures are #315's
(`structureOf Γ L`, `Γ`'s syntax trees with one axiom per pair of `L`), and correctness is
`ProofStructure.CorrectMIX`, every switching graph of ES2022 Def 4.23 (each par link reduced to
the edge to its chosen premise) without a cycle.

**The proof is independent of the semantics.** It is graph theory on named vertices and on the
library's switching graphs: no constellation, execution, behaviour, orthogonality or basis is
used, nor #315's membership-to-correctness bridge or #321's soundness. Before this module the
statement was known only through the semantics (`LocatedBasis.correctMIX_of_derivation`, over a
basis with atomic adequacy and #307's atomic test condition).

**Multigraph forests** (`MultiForest`). An edge list on sequent addresses is a forest when
removing *one copy* of any edge disconnects its ends. Two parallel copies of an edge, in either
direction, and a loop, are cycles, which #323's `EdgeForest` (removing every copy, in both
directions) does not detect (#323's review, section 1); a `MultiForest` is an `EdgeForest`
(`MultiForest.edgeForest`), and has no repeated edge (`MultiForest.nodup`). It is kept by
permutations and reorientations of the edges (`MultiForest.perm`, `MultiForest.reorient`), and two
of them sharing at most one vertex glue to one (`MultiForest.append`): a path through the second
is collapsed onto the shared vertex. A linking is **acyclic at a placement as a multigraph**
(`MultiAcyclic`) when, for every switching, its pairs and the switched syntax forest make one; this
implies #323's `Acyclic` (`MultiAcyclic.acyclic`).

**Every derivation is acyclic** (`Derivation.multiForest_links`, `Derivation.multiAcyclic`), at
every placement of its conclusions at pairwise apart addresses (#321's `PlacedApart`), by
induction on the derivation, with #321's top-down links:
- **ax**: one edge, between two distinct addresses;
- **⅋**: the premise's edges and one edge from the conclusion's address `w` to the kept premise;
  `w` lies above none of the premise's entries, so the edge goes to a new vertex;
- **⊗**: each premise's edges with the edge from `w` into it; the two premises' placements are
  apart, so the two parts share only `w`;
- **MIX**: two parts at apart placements, which share no vertex;
- **exchange**: the same edges, permuted.

**The bridge back** (`ProofLikeStructure.correctMIX_of_multiAcyclic`), the converse of #323's
`acyclic_of_correctMIX` for multigraphs: for a linking `L` of the leaves of `⊢ Γ` joining dual
atoms, `MultiAcyclic (rootPlacement Γ 0) L` gives `(structureOf Γ L).CorrectMIX`. For a switching
graph of the structure, chosen through #314's `switchingOf`, the names (#216) of its edges are a
permutation of the named edges: every named edge names an edge (as in #323's bridge), there are as
many of each (two edges per tensor, one per par, `length_placedEdges_root`), and the named edges
are distinct. A cycle of the switching graph has an edge whose ends are joined without it
(`SwitchingGraph.HasCycle.exists_avoid`, the converse of #323's `hasCycle_of_avoid`: cut a closed
non-backtracking path where its first edge recurs), and the names carry that path to the named
multigraph without that copy of the edge.

**Proved.**
- `Derivation.correctMIX`: for every `d : Derivation Γ`, `(structureOf Γ d.linking).CorrectMIX`.
  No hypothesis `Γ ≠ []` is needed.
- `Derivation.correctMIX_of_linkEquiv`: the same for every linking of the leaves joining dual
  atoms that equals a derivation's up to the orientation and the order of its pairs (#323's
  `LinkEquiv`).
- `Derivation.acyclic`: a derivation's linking satisfies #323's `Acyclic`, the hypothesis of its
  sequentialisation.
- `correctMIX_iff_exists_derivation`, #323's equivalence on the syntax alone: for a nonempty
  `⊢ Γ` whose formulas have no ⅋ under a ⊗ (#323's `Formula.ParsBelowTensors`) and a linking `L`
  of its leaves joining dual atoms, `structureOf Γ L` is `CorrectMIX` exactly when `L` is a
  derivation's linking up to orientation and order. No basis. #323's semantic corollaries then need
  a basis only for membership: `LocatedBasis.correctMIX_iff_exists_derivation` follows from this
  theorem with no hypothesis on the basis.

**Not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites from
Fleury–Retoré and Danos–Regnier and the library does not prove; that `structureOf Γ d.linking` is
Figure 24's translation of `d`; correctness for MLL without MIX (`CorrectMLL`, connectedness), not
attempted here; sequentialisation outside #323's class; cut.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

/-! ## Paths along a map of vertices -/

namespace Conn

variable {V : Type} {E E' : V → V → Prop}

/-- **A path maps along a map of vertices** that sends each edge to an edge or collapses it. -/
theorem map {W : Type} {E' : W → W → Prop} {r : V → W} (hr : ∀ x y, E x y → E' (r x) (r y) ∨ r x = r y) {x y : V}
    (h : Conn E x y) : Conn E' (r x) (r y) := by
  induction h with
  | refl => exact .refl _
  | fwd e _ ih =>
      rcases hr _ _ e with h | h
      · exact .fwd h ih
      · rw [h]; exact ih
  | bwd e _ ih =>
      rcases hr _ _ e with h | h
      · exact .bwd h ih
      · rw [← h]; exact ih

/-- **A path along edges each of which is an edge of `E'` either way** is a path of `E'`. -/
theorem mono_either (hE : ∀ x y, E x y → E' x y ∨ E' y x) {x y : V} (h : Conn E x y) :
    Conn E' x y := by
  induction h with
  | refl => exact .refl _
  | fwd e _ ih =>
      rcases hE _ _ e with h | h
      · exact .fwd h ih
      · exact .bwd h ih
  | bwd e _ ih =>
      rcases hE _ _ e with h | h
      · exact .bwd h ih
      · exact .fwd h ih

/-- **With no edges**, a path stays where it is. -/
theorem eq_of_empty (hE : ∀ x y, ¬ E x y) {x y : V} (h : Conn E x y) : x = y := by
  induction h with
  | refl => rfl
  | fwd e _ _ => exact absurd e (hE _ _)
  | bwd e _ _ => exact absurd e (hE _ _)

end Conn

/-! ## Forests of edges, as multigraphs -/

/-- **The vertices an edge list touches**: the ends of its edges. -/
def Touches (E : Links) (x : SequentVertex) : Prop := ∃ f ∈ E, f.1 = x ∨ f.2 = x

theorem touches_append {E₁ E₂ : Links} {x : SequentVertex} :
    Touches (E₁ ++ E₂) x ↔ Touches E₁ x ∨ Touches E₂ x := by
  simp only [Touches, List.mem_append]
  constructor
  · rintro ⟨f, hf | hf, hx⟩
    · exact .inl ⟨f, hf, hx⟩
    · exact .inr ⟨f, hf, hx⟩
  · rintro (⟨f, hf, hx⟩ | ⟨f, hf, hx⟩)
    · exact ⟨f, .inl hf, hx⟩
    · exact ⟨f, .inr hf, hx⟩

theorem touches_single {u v x : SequentVertex} : Touches [(u, v)] x ↔ x = u ∨ x = v := by
  simp only [Touches, List.mem_singleton, exists_eq_left]
  constructor <;> rintro (h | h) <;> first | exact .inl h.symm | exact .inr h.symm

/-- **A forest, as a multigraph**: removing one copy of any edge disconnects its two ends. Unlike
#323's `EdgeForest`, which removes every copy of the edge in either direction, two parallel copies
of an edge, in the same direction or in opposite ones, make a cycle here, and so does a loop. -/
def MultiForest (E : Links) : Prop :=
  ∀ e ∈ E, ¬ Conn (fun x y => (x, y) ∈ E.erase e) e.1 e.2

/-- **Removing one copy of an edge** at a given place leaves the rest, up to order. -/
theorem erase_perm_of_eq {E A B : Links} {e : SequentVertex × SequentVertex}
    (h : E = A ++ e :: B) : (E.erase e).Perm (A ++ B) := by
  have he : e ∈ E := by rw [h]; simp
  have p : E.Perm (e :: (A ++ B)) := by rw [h]; exact List.perm_middle
  exact ((List.perm_cons_erase he).symm.trans p).cons_inv

/-- **A list without its `j`-th entry**, up to order. -/
theorem erase_getElem_perm {α : Type} [BEq α] [LawfulBEq α] (l : List α) {j : Nat}
    (hj : j < l.length) : (l.erase l[j]).Perm (l.take j ++ l.drop (j + 1)) := by
  have e : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have he : l[j] ∈ l := List.getElem_mem hj
  have p : l.Perm (l[j] :: (l.take j ++ l.drop (j + 1))) := by
    refine (List.Perm.of_eq e).trans ?_
    exact List.perm_middle
  exact ((List.perm_cons_erase he).symm.trans p).cons_inv

/-- **Every other entry of a list survives removing its `j`-th entry.** -/
theorem getElem_mem_take_append_drop {α : Type} (l : List α) {i j : Nat} (hi : i < l.length)
    (hij : i ≠ j) : l[i] ∈ l.take j ++ l.drop (j + 1) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine List.mem_append_left _ ?_
    have e : (l.take j)[i]'(by simp; omega) = l[i] := List.getElem_take
    rw [← e]
    exact List.getElem_mem _
  · refine List.mem_append_right _ ?_
    have e : (l.drop (j + 1))[i - (j + 1)]'(by simp; omega) = l[i] := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [← e]
    exact List.getElem_mem _

/-- **A list with no repetition, contained in a list no longer than it, is a permutation of it.** -/
theorem perm_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {N M : List α}, N.Nodup → (∀ x ∈ N, x ∈ M) → M.length ≤ N.length → N.Perm M
  | [], M, _, _, hl => by
      have : M = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
      subst this
      exact .nil
  | a :: N, M, hn, hs, hl => by
      have ha : a ∈ M := hs a List.mem_cons_self
      obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hn
      have ih : N.Perm (M.erase a) := perm_of_nodup_subset hnd
        (fun x hx => (List.mem_erase_of_ne fun e => hna (by rw [← e]; exact hx)).mpr
          (hs x (List.mem_cons_of_mem _ hx)))
        (by rw [List.length_erase_of_mem ha]; simp at hl; omega)
      exact (ih.cons a).trans (List.perm_cons_erase ha).symm

namespace MultiForest

/-- **A multigraph forest is one up to the order of its edges.** -/
theorem perm {E E' : Links} (p : E.Perm E') (h : MultiForest E) : MultiForest E' :=
  fun e he hc => h e (p.mem_iff.mpr he) (hc.mono fun _ _ hxy => (p.erase e).mem_iff.mpr hxy)

/-- **The first edge of a multigraph forest has no other copy.** -/
theorem not_mem_of_cons {e : SequentVertex × SequentVertex} {E : Links}
    (h : MultiForest (e :: E)) : e ∉ E := fun he =>
  h e List.mem_cons_self (Conn.single (by rw [List.erase_cons_head]; exact he))

/-- **A multigraph forest without one edge is a multigraph forest.** -/
theorem tail {e : SequentVertex × SequentVertex} {E : Links} (h : MultiForest (e :: E)) :
    MultiForest E := fun f hf hc =>
  h f (List.mem_cons_of_mem _ hf) (hc.mono fun x y hxy => by
    rw [List.erase_cons]
    split
    · exact List.mem_of_mem_erase hxy
    · exact List.mem_cons_of_mem _ hxy)

/-- **A multigraph forest has no repeated edge.** -/
theorem nodup : ∀ {E : Links}, MultiForest E → E.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => List.nodup_cons.mpr ⟨h.not_mem_of_cons, nodup h.tail⟩

/-- **One edge between two distinct vertices** is a multigraph forest. -/
theorem single {u v : SequentVertex} (h : u ≠ v) : MultiForest [(u, v)] := by
  intro e he hc
  rw [List.mem_singleton] at he
  subst he
  rw [List.erase_cons_head] at hc
  exact h (hc.eq_of_empty fun _ _ h => by cases h)

/-- **A multigraph forest is a forest in #323's sense** (`EdgeForest`): removing every copy of an
edge, in either direction, removes at least one. -/
theorem edgeForest {E : Links} (h : MultiForest E) : EdgeForest E := fun e he hc =>
  h e he (hc.mono fun _ _ ⟨hm, hne, _⟩ => (List.mem_erase_of_ne hne).mpr hm)

/-- **A path that crosses into a part sharing at most one vertex `z` with the rest** can be
shortened to a path of the rest: collapse the part onto `z`. -/
theorem conn_retract {X Y : Links} {S : SequentVertex → Prop} {z : SequentVertex}
    (hX : ∀ f ∈ X, S f.1 ∧ S f.2) (hz : ∀ x, S x → Touches Y x → x = z) {a b : SequentVertex}
    (ha : S a) (hb : S b) (h : Conn (fun x y => (x, y) ∈ X ++ Y) a b) :
    Conn (fun x y => (x, y) ∈ X) a b := by
  classical
  let r : SequentVertex → SequentVertex := fun x => if Touches Y x then z else x
  have hr : ∀ x, S x → r x = x := fun x hx => by
    by_cases ht : Touches Y x
    · simp only [r, ht, ite_true]
      exact (hz x hx ht).symm
    · simp only [r, ht, ite_false]
  have hm := h.map (r := r) (E' := fun x y => (x, y) ∈ X) fun x y hxy => by
    rcases List.mem_append.mp hxy with hxy | hxy
    · left
      rw [hr x (hX _ hxy).1, hr y (hX _ hxy).2]
      exact hxy
    · right
      have h₁ : Touches Y x := ⟨_, hxy, .inl rfl⟩
      have h₂ : Touches Y y := ⟨_, hxy, .inr rfl⟩
      simp only [r, h₁, h₂, ite_true]
  rwa [hr a ha, hr b hb] at hm

/-- **Two multigraph forests sharing at most one vertex make a multigraph forest.** -/
theorem append {E₁ E₂ : Links} {z : SequentVertex} (h₁ : MultiForest E₁) (h₂ : MultiForest E₂)
    (hz : ∀ x, Touches E₁ x → Touches E₂ x → x = z) : MultiForest (E₁ ++ E₂) := by
  intro e he hc
  have hS : ∀ {E : Links}, ∀ f ∈ E.erase e, Touches E f.1 ∧ Touches E f.2 := fun f hf =>
    ⟨⟨f, List.mem_of_mem_erase hf, .inl rfl⟩, ⟨f, List.mem_of_mem_erase hf, .inr rfl⟩⟩
  by_cases he₁ : e ∈ E₁
  · rw [List.erase_append_left _ he₁] at hc
    exact h₁ e he₁ (conn_retract hS hz ⟨e, he₁, .inl rfl⟩ ⟨e, he₁, .inr rfl⟩ hc)
  · have he₂ : e ∈ E₂ := (List.mem_append.mp he).resolve_left he₁
    rw [List.erase_append_right _ he₁] at hc
    have hc' : Conn (fun x y => (x, y) ∈ E₂.erase e ++ E₁) e.1 e.2 := hc.mono fun _ _ hxy => by
      rcases List.mem_append.mp hxy with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    exact h₂ e he₂ (conn_retract hS (fun x hx ht => hz x ht hx) ⟨e, he₂, .inl rfl⟩
      ⟨e, he₂, .inr rfl⟩ hc')

/-- **An edge to a new vertex** keeps a multigraph forest. -/
theorem pendant {E : Links} (h : MultiForest E) {u v : SequentVertex} (huv : u ≠ v)
    (hu : ¬ Touches E u) : MultiForest ([(u, v)] ++ E) :=
  (single huv).append h (z := v) fun x hx hE => by
    rcases touches_single.mp hx with rfl | rfl
    · exact absurd hE hu
    · rfl

/-- **The pairs of a reoriented list, read back.** -/
theorem _root_.TranscendentalSyntax.MLL.Reorient.mem {X X' : Links} (h : Reorient X X')
    {f : SequentVertex × SequentVertex} (hf : f ∈ X') : f ∈ X ∨ (f.2, f.1) ∈ X := by
  induction h with
  | nil => cases hf
  | @cons e f₀ L L' hfe _ ih =>
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases hfe with rfl | rfl
        · exact .inl List.mem_cons_self
        · exact .inr List.mem_cons_self
      · rcases ih hf with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr (List.mem_cons_of_mem _ h)

/-- **A reoriented list splits where the original does.** -/
theorem _root_.TranscendentalSyntax.MLL.Reorient.split :
    ∀ {X : Links} (A' : Links) {e' : SequentVertex × SequentVertex} {B' : Links},
      Reorient X (A' ++ e' :: B') → ∃ A e B, X = A ++ e :: B ∧ Reorient A A' ∧
        (e' = e ∨ e' = (e.2, e.1)) ∧ Reorient B B'
  | _, [], _, _, h => by
      cases h with
      | cons hfe rest => exact ⟨[], _, _, rfl, .nil, hfe, rest⟩
  | _, a' :: A', _, _, h => by
      cases h with
      | cons hfe rest =>
          obtain ⟨A, e, B, rfl, hA, he, hB⟩ := Reorient.split A' rest
          exact ⟨_ :: A, e, B, rfl, .cons hfe hA, he, hB⟩

/-- **A multigraph forest is one up to the orientation of its edges.** -/
theorem reorient {E E' : Links} (hr : Reorient E E') (h : MultiForest E) : MultiForest E' := by
  intro e' he' hc
  obtain ⟨A', B', hE'⟩ := List.append_of_mem he'
  rw [hE'] at hr
  obtain ⟨A, e, B, hE, hA, he, hB⟩ := hr.split A'
  have hc₁ : Conn (fun x y => (x, y) ∈ A' ++ B') e'.1 e'.2 :=
    hc.mono fun _ _ hxy => (erase_perm_of_eq hE').mem_iff.mp hxy
  have hc₂ : Conn (fun x y => (x, y) ∈ E.erase e) e'.1 e'.2 := hc₁.mono_either fun x y hxy => by
    have hm : ∀ {f : SequentVertex × SequentVertex}, f ∈ A ++ B → f ∈ E.erase e := fun hf =>
      (erase_perm_of_eq hE).mem_iff.mpr hf
    rcases List.mem_append.mp hxy with hxy | hxy
    · rcases hA.mem hxy with h | h
      · exact .inl (hm (List.mem_append_left _ h))
      · exact .inr (hm (List.mem_append_left _ h))
    · rcases hB.mem hxy with h | h
      · exact .inl (hm (List.mem_append_right _ h))
      · exact .inr (hm (List.mem_append_right _ h))
  have heE : e ∈ E := by rw [hE]; simp
  rcases he with rfl | rfl
  · exact h _ heE hc₂
  · exact h _ heE hc₂.symm

end MultiForest

/-- **A linking is acyclic at a placement as a multigraph**: for every switching `ϕ`, the
linking's pairs and the placement's syntax forest switched by `ϕ` make a multigraph forest. This
implies #323's `Acyclic` (`MultiAcyclic.acyclic`). -/
def MultiAcyclic (Θ : Placement) (L : Links) : Prop :=
  ∀ ϕ : Switching, MultiForest (L ++ placedEdges ϕ Θ)

theorem MultiAcyclic.acyclic {Θ : Placement} {L : Links} (h : MultiAcyclic Θ L) : Acyclic Θ L :=
  fun ϕ => (h ϕ).edgeForest

/-! ## A cycle of a switching graph has an edge whose ends are joined without it -/

namespace SwitchingGraph

variable {n : Nat} {g : SwitchingGraph n}

/-- **A non-backtracking path splits** at any point into two. -/
theorem DPath.split : ∀ {l₁ l₂ : List g.Dart} {u v : Fin n}, g.DPath u v (l₁ ++ l₂) →
    ∃ m, g.DPath u m l₁ ∧ g.DPath m v l₂
  | [], _, u, _, h => ⟨u, .nil u, h⟩
  | d :: l₁, l₂, u, v, h => by
      rw [List.cons_append] at h
      cases h with
      | cons _ ht rest hnb =>
          obtain ⟨m, h₁, h₂⟩ := DPath.split rest
          refine ⟨m, .cons d ht h₁ fun d' hd' => hnb d' ?_, h₂⟩
          cases l₁ with
          | nil => cases hd'
          | cons x xs => simpa using hd'

/-- **A path avoiding the `j`-th edge** joins its ends without it. -/
theorem conn_avoid_of_dPath {j : Nat} {u v : Fin n} {ds : List g.Dart} (h : g.DPath u v ds) :
    (∀ d ∈ ds, d.1.val ≠ j) → Conn (g.AvoidAdj j) u v := by
  induction h with
  | nil u => exact fun _ => .refl u
  | cons d ht _ _ ih =>
      intro hds
      subst ht
      have hj := hds d List.mem_cons_self
      have hc := ih fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
      obtain ⟨i, b⟩ := d
      cases b
      · exact .fwd ⟨i.val, i.isLt, hj, by simp [tail, head]⟩ hc
      · exact .bwd ⟨i.val, i.isLt, hj, by simp [tail, head]⟩ hc

/-- **A non-backtracking walk is a non-backtracking path** from its first traversal's tail to its
last traversal's head. -/
theorem dPath_of_walk {d l : g.Dart} (h : g.Walk d l) :
    ∃ ds, g.DPath (g.tail d) (g.head l) (d :: ds) := by
  induction h with
  | single d => exact ⟨[], .cons d rfl (.nil _) (by simp)⟩
  | @cons d d' l chain forward _ ih =>
      obtain ⟨ds, hp⟩ := ih
      exact ⟨d' :: ds, .cons d rfl (chain ▸ hp) (by simpa using forward)⟩

/-- **A closed non-backtracking path has an edge whose ends are joined without it**: if the first
traversal's edge recurs, cut the path there, forwards or backwards, and recurse on the shorter
closed path; otherwise the rest of the path avoids it. -/
theorem exists_avoid_of_closed : ∀ (k : Nat) {u : Fin n} {d : g.Dart} {ds : List g.Dart},
    ds.length < k → g.DPath u u (d :: ds) →
      ∃ (j : Nat) (hj : j < g.edges.length), Conn (g.AvoidAdj j) (g.edges[j]).1 (g.edges[j]).2
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, u, d, ds, hk, h => by
      by_cases hx : ∃ x ∈ ds, x.1 = d.1
      · obtain ⟨x, hx, hxd⟩ := hx
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
        have hlen : pre.length < k := by simp at hk; omega
        have h' : g.DPath u u ((d :: pre) ++ (x :: post)) := by simpa using h
        obtain ⟨m, h₁, h₂⟩ := DPath.split h'
        have hm : g.tail x = m := h₂.tail_eq
        have hxr : x = d ∨ x = g.reverse d := by
          obtain ⟨xi, xb⟩ := x
          obtain ⟨di, db⟩ := d
          simp only at hxd
          subst hxd
          cases xb <;> cases db <;> simp [reverse]
        rcases hxr with rfl | rfl
        · have hu : g.tail x = u := h₁.tail_eq
          have e : m = u := hm.symm.trans hu
          subst e
          exact exists_avoid_of_closed k hlen h₁
        · cases h₁ with
          | cons _ _ rest _ =>
              have e : m = g.head d := by rw [← hm, tail_reverse]
              subst e
              cases pre with
              | nil =>
                  simp only [List.nil_append] at h
                  cases h with
                  | cons _ _ _ hnb => exact absurd rfl (hnb _ rfl)
              | cons p pre' =>
                  exact exists_avoid_of_closed k (by simp at hlen; omega) rest
      · cases h with
        | cons _ ht rest _ =>
            have hc := conn_avoid_of_dPath (j := d.1.val) rest
              fun x hxm e => hx ⟨x, hxm, Fin.ext e⟩
            refine ⟨d.1.val, d.1.isLt, ?_⟩
            subst ht
            obtain ⟨i, b⟩ := d
            cases b
            · simpa [tail, head] using hc.symm
            · simpa [tail, head] using hc

/-- **A switching graph with a cycle has an edge whose ends are joined without it**, the converse
of #323's `SwitchingGraph.hasCycle_of_avoid`. -/
theorem HasCycle.exists_avoid (h : g.HasCycle) :
    ∃ (j : Nat) (hj : j < g.edges.length), Conn (g.AvoidAdj j) (g.edges[j]).1 (g.edges[j]).2 := by
  obtain ⟨d, l, hw, hcl⟩ := h
  obtain ⟨ds, hp⟩ := dPath_of_walk hw
  rw [hcl] at hp
  exact exists_avoid_of_closed _ (Nat.lt_succ_self _) hp

end SwitchingGraph

/-! ## The bridge back: named multigraph acyclicity gives `CorrectMIX` -/

namespace ProofLikeStructure

variable {Γ : List Formula} {L : Links}

open EtaStructure in
/-- **The edges of a switched syntax tree**: two for each tensor, one for each par. -/
theorem length_treeEdges (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) (o : Nat),
    (treeEdges ϕ C w).length = 2 * ((links 0 false C o).filter (·.1)).length +
      ((links 0 false C o).filter fun l => !l.1).length
  | .atom _, _, _ | .negAtom _, _, _ => rfl
  | .tensor A B, w, o | .par A B, w, o => by
      have ha := length_treeEdges ϕ A (child w .left) o
      have hb := length_treeEdges ϕ B (child w .right) (o + A.size)
      simp only [treeEdges, links, node, List.filter_append, List.length_append, List.length_cons,
        List.filter_cons, List.filter_nil, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, List.length_nil] at ha hb ⊢
      omega

/-- **The edges of the switched syntax forest of `⊢ Δ`**: two for each tensor link, one for each
par link of its structure. -/
theorem length_placedEdges_root (ϕ : Switching) : ∀ (Δ : List Formula) (k o : Nat),
    (placedEdges ϕ (rootPlacement Δ k)).length = 2 * ((seqLinks Δ o).filter (·.1)).length +
      ((seqLinks Δ o).filter fun l => !l.1).length
  | [], _, _ => rfl
  | A :: Δ, k, o => by
      have h₁ := length_treeEdges ϕ A (k, []) o
      have h₂ := length_placedEdges_root ϕ Δ (k + 1) (o + A.size)
      simp only [placedEdges, rootPlacement, List.flatMap_cons, seqLinks, List.filter_append,
        List.length_append] at h₂ ⊢
      omega

theorem length_flatMap_two {β : Type} {n : Nat} (x y : β → Edge n) : ∀ K : List β,
    (K.flatMap fun l => [x l, y l]).length = 2 * K.length
  | [] => rfl
  | l :: K => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        length_flatMap_two x y K]
      omega

/-- **The bridge back**: if a linking `L` of `⊢ Γ` joining dual atoms is acyclic at the root
placement as a multigraph, its structure `structureOf Γ L` is `CorrectMIX`. The names (#216) send
the edges of each switching graph onto the named edges, one to one: every named edge is the name of
an edge (as in `acyclic_of_correctMIX`), there are as many of each, and the named edges are all
distinct. A cycle of the switching graph has an edge whose ends are joined without it, and its
names give the same in the named multigraph. -/
theorem correctMIX_of_multiAcyclic (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (h : MultiAcyclic (rootPlacement Γ 0) L) : (structureOf Γ L).CorrectMIX = true := by
  have hwf := wellFormed hL
  have hcut : (structureOf Γ L).cuts = [] := cuts_eq
  have hty := wellTyped hL rfl hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Γ) = Γ := conclusions_label rfl
  refine ProofStructure.correctMIX_iff.mpr ⟨hwf, fun c hc hcyc => ?_⟩
  obtain ⟨ϕ, rfl⟩ := ProofStructure.exists_switchingOf hwf hcut hty hc
  let nm : Edge (total Γ + 1) → SequentVertex × SequentVertex := fun a =>
    ((structureOf Γ L).nameOf a.1, (structureOf Γ L).nameOf a.2)
  let g := (structureOf Γ L).switching ((structureOf Γ L).switchingOf ϕ)
  have hsub : ∀ f ∈ L ++ placedEdges ϕ (rootPlacement Γ 0), f ∈ g.edges.map nm := by
    intro f hf
    have hex : ∃ a ∈ g.edges, (structureOf Γ L).nameOf a.1 = f.1 ∧
        (structureOf Γ L).nameOf a.2 = f.2 := by
      rcases List.mem_append.mp hf with hf | hf
      · have hax : axiomOf Γ f ∈ (structureOf Γ L).axioms := List.mem_map_of_mem hf
        have hat : ∀ v, v = (axiomOf Γ f).1 ∨ v = (axiomOf Γ f).2 →
            (structureOf Γ L).IsAtom v = true := fun v hv => by
          unfold ProofStructure.IsAtom
          rw [List.any_eq_true]
          exact ⟨axiomOf Γ f, hax, by rcases hv with rfl | rfl <;> simp⟩
        obtain ⟨h₁, h₂⟩ := mem_leafVertices hL hf
        refine ⟨axiomOf Γ f, ?_, nameOf_leaf hL h₁ (hat _ (.inl rfl)),
          nameOf_leaf hL h₂ (hat _ (.inr rfl))⟩
        show _ ∈ ((structureOf Γ L).switching _).edges
        rw [ProofStructure.switching_edges]
        exact List.mem_append_left _ hax
      · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
        obtain ⟨a, ha, -, -, h₁, h₂⟩ := ProofStructure.exists_edge_of_treeEdges hwf hcut hty hΓ ϕ
          c.1 c.2 (isVertex_of_mem_rootPlacement hc) f hf
        exact ⟨a, ha, h₁, h₂⟩
    obtain ⟨a, ha, h₁, h₂⟩ := hex
    exact List.mem_map.mpr ⟨a, ha, Prod.ext h₁ h₂⟩
  have hlen : (g.edges.map nm).length ≤ (L ++ placedEdges ϕ (rootPlacement Γ 0)).length := by
    have e₁ := length_placedEdges_root ϕ Γ 0 0
    simp only [List.length_map, List.length_append, g, ProofStructure.switching, List.length_zip,
      ProofStructure.switchingOf_length, Nat.min_self, length_flatMap_two, List.length_nil,
      structureOf] at e₁ ⊢
    omega
  have hperm := perm_of_nodup_subset (h ϕ).nodup hsub hlen
  have hM := (h ϕ).perm hperm
  obtain ⟨j, hj, hconn⟩ := hcyc.exists_avoid
  have hj' : j < (g.edges.map nm).length := by simpa using hj
  have hsplit := erase_getElem_perm (g.edges.map nm) hj'
  refine hM ((g.edges.map nm)[j]) (List.getElem_mem hj') ?_
  have hc := hconn.map (r := (structureOf Γ L).nameOf)
    (E' := fun x y => (x, y) ∈ (g.edges.map nm).erase (g.edges.map nm)[j]) fun x y hxy => by
      obtain ⟨i, hi, hij, hie⟩ := hxy
      left
      refine hsplit.mem_iff.mpr ?_
      have hi' : i < (g.edges.map nm).length := by simpa using hi
      have := getElem_mem_take_append_drop (g.edges.map nm) hi' hij
      rwa [List.getElem_map, hie] at this
  simpa [List.getElem_map, nm] using hc

end ProofLikeStructure

/-! ## Every derivation is acyclic, by induction -/

namespace Derivation

/-- **The ends of a derivation's edges at a placement lie above its entries.** -/
theorem touches_links {Γ : List Formula} (d : Derivation Γ) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = Γ) (ϕ : Switching) {x : SequentVertex}
    (h : Touches (d.links Θ ++ placedEdges ϕ Θ) x) : ∃ c ∈ Θ, Ext c.2 x := by
  obtain ⟨f, hf, hx⟩ := h
  rcases List.mem_append.mp hf with hf | hf
  · have hmem : x ∈ linkEnds (d.links Θ) :=
      List.mem_flatMap.mpr ⟨f, hf, by rcases hx with rfl | rfl <;> simp⟩
    obtain ⟨c, hc, π, -, rfl⟩ := mem_placedLeaves.mp ((links_ends d Θ hΘ).mem_iff.mp hmem)
    exact ⟨c, hc, π, rfl⟩
  · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
    have := ext_of_mem_treeEdges ϕ c.1 c.2 hf
    refine ⟨c, hc, ?_⟩
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2

/-- **The premise placements of a ⅋ or ⊗ do not reach its conclusion's address.** -/
theorem not_touches_principal {Γ : List Formula} (d : Derivation Γ) {D : Formula}
    {w : SequentVertex} {b : Branch} {Θ' : Placement} (hΘ : ((D, child w b) :: Θ').map Prod.fst = Γ)
    (h' : ∀ c ∈ Θ', ¬ Ext c.2 w) (ϕ : Switching) :
    ¬ Touches (d.links ((D, child w b) :: Θ') ++ placedEdges ϕ ((D, child w b) :: Θ')) w :=
  fun ht => by
    obtain ⟨c, hc, hcw⟩ := touches_links d hΘ ϕ ht
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Ext.ne_of_child hcw rfl
    · exact h' c hc hcw

/-- **At every placement of its conclusions at apart addresses, a derivation's links and the
switched syntax forest make a multigraph forest, for every switching.** By induction on the
derivation: the axiom is one edge between distinct addresses; ⅋ adds one edge to its new vertex;
⊗ joins its two premises' forests, which share no vertex, by one new vertex with an edge into each;
MIX is a disjoint union; exchange permutes the placement. -/
theorem multiForest_links : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → PlacedApart Θ → ∀ ϕ : Switching,
      MultiForest (d.links Θ ++ placedEdges ϕ Θ)
  | _, .ax i, Θ, hΘ, hap, ϕ => by
      match Θ, hΘ, hap with
      | [(a, u), (b, v)], hΘ, hap =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have huv : u ≠ v := fun e =>
          Ext.apart (hap.head _ List.mem_cons_self) (Ext.refl u) (by rw [e]; exact Ext.refl v)
        simpa [Derivation.links, placedEdges, treeEdges] using MultiForest.single huv
  | _, .par (A := A) (B := B) (Γ := Δ) d, Θ, hΘ, hap, ϕ => by
      match Θ, hΘ, hap with
      | (C, w) :: Θ, hΘ, hap =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hΘ' : ((A, child w .left) :: (B, child w .right) :: Θ).map Prod.fst = A :: B :: Δ := by
          simp [hΘ]
        have ih := multiForest_links d _ hΘ' hap.children ϕ
        have hfresh : ¬ Touches (d.links ((A, child w .left) :: (B, child w .right) :: Θ) ++
            placedEdges ϕ ((A, child w .left) :: (B, child w .right) :: Θ)) w := fun ht => by
          obtain ⟨c, hc, hcw⟩ := touches_links d hΘ' ϕ ht
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · exact Ext.ne_of_child hcw rfl
          · exact Ext.ne_of_child hcw rfl
          · exact Ext.apart (hap.head c hc) (Ext.refl w) hcw
        have hne : w ≠ child w (kept ϕ w) := fun e =>
          Ext.ne_of_child (Ext.refl (child w (kept ϕ w))) e.symm
        refine MultiForest.perm ?_ (ih.pendant hne hfresh)
        show List.Perm _ (d.links ((A, child w .left) :: (B, child w .right) :: Θ) ++ _)
        simp only [placedEdges, List.flatMap_cons, treeEdges, List.cons_append, List.append_assoc,
          List.nil_append]
        exact List.perm_middle.symm
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d₁ d₂, Θ, hΘ, hap, ϕ => by
      match Θ, hΘ, hap with
      | (C, w) :: Θ, hΘ, hap =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hΘ₁ : ((A, child w .left) :: Θ.take Γ.length).map Prod.fst = A :: Γ := by
          simp only [List.map_cons, map_fst_take hΘ]
        have hΘ₂ : ((B, child w .right) :: Θ.drop Γ.length).map Prod.fst = B :: Δ := by
          simp only [List.map_cons, map_fst_drop hΘ]
        have hap₁ := hap.child .left A (fun c hc => List.mem_of_mem_take hc) (hap.tail.take Γ.length)
        have hap₂ := hap.child .right B (fun c hc => List.mem_of_mem_drop hc) (hap.tail.drop Γ.length)
        have ih₁ := multiForest_links d₁ _ hΘ₁ hap₁ ϕ
        have ih₂ := multiForest_links d₂ _ hΘ₂ hap₂ ϕ
        have hp : (((A, child w .left) :: Θ.take Γ.length) ++
            ((B, child w .right) :: Θ.drop Γ.length)).Perm
              ((A, child w .left) :: (B, child w .right) :: Θ) := by
          refine List.Perm.cons _ ?_
          have := List.perm_middle (a := (B, child w .right)) (l₁ := Θ.take Γ.length)
            (l₂ := Θ.drop Γ.length)
          rwa [List.take_append_drop] at this
        have cross := (List.pairwise_append.mp (PlacedApart.perm hp hap.children)).2.2
        have hw : ∀ c ∈ Θ, ¬ Ext c.2 w := fun c hc => Ext.apart (hap.head c hc) (Ext.refl w)
        have hf₁ := not_touches_principal d₁ hΘ₁
          (fun c hc => hw c (List.mem_of_mem_take hc)) ϕ
        have hf₂ := not_touches_principal d₂ hΘ₂
          (fun c hc => hw c (List.mem_of_mem_drop hc)) ϕ
        have hne : ∀ b, w ≠ child w b := fun b e => Ext.ne_of_child (Ext.refl (child w b)) e.symm
        have side : ∀ {Γ' : List Formula} (d' : Derivation Γ') (D : Formula) (b : Branch)
            (Θ' : Placement), ((D, child w b) :: Θ').map Prod.fst = Γ' → ∀ x,
              Touches ([(w, child w b)] ++ (d'.links ((D, child w b) :: Θ') ++
                placedEdges ϕ ((D, child w b) :: Θ'))) x →
              x = w ∨ ∃ c ∈ (D, child w b) :: Θ', Ext c.2 x := by
          intro Γ' d' D b Θ' hΘ' x hx
          rcases touches_append.mp hx with hx | hx
          · rcases touches_single.mp hx with rfl | rfl
            · exact .inl rfl
            · exact .inr ⟨_, List.mem_cons_self, Ext.refl _⟩
          · exact .inr (touches_links d' hΘ' ϕ hx)
        refine MultiForest.perm ?_ ((ih₁.pendant (hne .left) hf₁).append
          (ih₂.pendant (hne .right) hf₂) (z := w) fun x hx₁ hx₂ => ?_)
        · show List.Perm _ ((d₁.links _ ++ d₂.links _) ++ _)
          have e : placedEdges ϕ Θ =
              placedEdges ϕ (Θ.take Γ.length) ++ placedEdges ϕ (Θ.drop Γ.length) := by
            rw [placedEdges, placedEdges, placedEdges, ← List.flatMap_append, List.take_append_drop]
          simp only [placedEdges, List.flatMap_cons, treeEdges] at e ⊢
          rw [e]
          refine List.perm_iff_count.mpr fun a => ?_
          simp only [List.count_append, List.count_cons, List.singleton_append]
          omega
        · rcases side d₁ A .left _ hΘ₁ x hx₁ with h₁ | ⟨c₁, hc₁, e₁⟩
          · exact h₁
          rcases side d₂ B .right _ hΘ₂ x hx₂ with h₂ | ⟨c₂, hc₂, e₂⟩
          · exact h₂
          exact (Ext.apart (cross c₁ hc₁ c₂ hc₂) e₁ e₂).elim
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ, hap, ϕ => by
      have hΘ₁ := map_fst_take hΘ
      have hΘ₂ := map_fst_drop hΘ
      have ih₁ := multiForest_links d₁ _ hΘ₁ (hap.take _) ϕ
      have ih₂ := multiForest_links d₂ _ hΘ₂ (hap.drop _) ϕ
      have hap' : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
        rw [List.take_append_drop]; exact hap
      have cross := (List.pairwise_append.mp hap').2.2
      refine MultiForest.perm ?_ (ih₁.append ih₂ (z := (0, [])) fun x hx₁ hx₂ => ?_)
      · show List.Perm _ ((d₁.links _ ++ d₂.links _) ++ _)
        have e : placedEdges ϕ Θ =
            placedEdges ϕ (Θ.take Γ.length) ++ placedEdges ϕ (Θ.drop Γ.length) := by
          rw [placedEdges, placedEdges, placedEdges, ← List.flatMap_append, List.take_append_drop]
        rw [e]
        refine List.perm_iff_count.mpr fun a => ?_
        simp only [List.count_append]
        omega
      · obtain ⟨c₁, hc₁, e₁⟩ := touches_links d₁ hΘ₁ ϕ hx₁
        obtain ⟨c₂, hc₂, e₂⟩ := touches_links d₂ hΘ₂ ϕ hx₂
        exact (Ext.apart (cross c₁ hc₁ c₂ hc₂) e₁ e₂).elim
  | _, .exch Γ d, Θ, hΘ, hap, ϕ => by
      have ih := multiForest_links d (swapAt Γ.length Θ) (by rw [map_swapAt, hΘ, swapAt_append])
        (PlacedApart.perm (swapAt_perm Γ.length Θ) hap) ϕ
      refine MultiForest.perm ?_ ih
      show List.Perm (d.links _ ++ _) (d.links _ ++ _)
      exact List.Perm.append_left _ ((swapAt_perm Γ.length Θ).flatMap_right _)

variable {Γ : List Formula} (d : Derivation Γ)

/-- **A derivation's linking is acyclic at the root placement, as a multigraph.** -/
theorem multiAcyclic : MultiAcyclic (rootPlacement Γ 0) d.linking :=
  multiForest_links d _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)

/-- **A derivation's linking is acyclic in #323's sense** (`Acyclic`), the hypothesis of #323's
sequentialisation. -/
theorem acyclic : Acyclic (rootPlacement Γ 0) d.linking := d.multiAcyclic.acyclic

/-- **The structure of every cut-free MLL+MIX derivation is `CorrectMIX`**, proved on the syntax
alone: no constellation, behaviour, orthogonality or basis is used. -/
theorem correctMIX : (structureOf Γ d.linking).CorrectMIX = true :=
  correctMIX_of_multiAcyclic d.isLinking d.joinsDual d.multiAcyclic

/-- **A linking equal to a derivation's up to the orientation and the order of its pairs is
`CorrectMIX`**, on the syntax alone. -/
theorem correctMIX_of_linkEquiv {L : Links} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (hdL : LinkEquiv d.linking L) : (structureOf Γ L).CorrectMIX = true := by
  obtain ⟨L₀, hr, hp⟩ := hdL
  refine correctMIX_of_multiAcyclic hL hd fun ϕ => ?_
  exact ((d.multiAcyclic ϕ).reorient (hr.append (Reorient.refl _))).perm (hp.append_right _)

end Derivation

/-- **The typed correct linkings are exactly the derivable ones**, for formulas in which no ⅋
occurs under a ⊗, on the syntax alone: a linking of dual atoms of a nonempty `⊢ Γ` is
`CorrectMIX` exactly when it is the linking of a cut-free MLL+MIX derivation of `⊢ Γ`, up to the
orientation and the order of its pairs. #323's sequentialisation for one direction,
`Derivation.correctMIX_of_linkEquiv` for the other; no basis. -/
theorem correctMIX_iff_exists_derivation {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  ⟨exists_derivation hne hΓ hL hd, fun ⟨d, hdL⟩ => d.correctMIX_of_linkEquiv hL hd hdL⟩

end TranscendentalSyntax.MLL
