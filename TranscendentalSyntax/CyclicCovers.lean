import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.Orthogonality
import TranscendentalSyntax.RayInjectiveSaturation

/-!
# Unfolding a cycle of links

ES2022's proofs of Thm 4.31 and Cor 4.32 (thesis Thm 68.19 and Cor 68.21) rest on one
step: "the presence of cycles in correctness hypergraphs is linked to the generation of
infinitely many correct saturated diagrams". Example 4.21 unfolds the cycles of
`D[Φ^comp_S]` into "infinitely many saturated correct diagrams, all actualising into
`[]`", and Figure 30 (thesis Figure 68.3) unfolds the cycle of Figure 29 twice. This
module proves the step for any correct saturated diagram with an edge on a cycle, by
covers.

- **Edges on a cycle** (`FiniteMultigraph.OnCycle`): an edge lies on a cycle when a walk
  that does not use it (`FiniteMultigraph.AvoidingWalk`) joins its two ends. A loop lies
  on a cycle. Every walk can then avoid the edge (`FiniteMultigraph.OnCycle.avoidingWalk`).
- **Walks with no edge on a cycle**, moved here from `DiagramAutomorphisms` by #58 record
  7552934197. In a multigraph with no edge on a cycle, a walk through a sequence of vertices
  (`FiniteMultigraph.VertexWalk`) that never comes straight back (`x i ≠ x (i + 2)`) visits no
  vertex twice (`FiniteMultigraph.VertexWalk.ne_of_not_onCycle`): the first edge of the walk
  between two visits to one vertex would close a loop, or lie on a cycle with the rest of the
  walk. So the walk is shorter than the number of vertices
  (`FiniteMultigraph.VertexWalk.lt_vertexCount_of_not_onCycle`, by `fin_le_of_injective`).
- **The cyclic cover** with `n` levels along an edge `e₀` (`FiniteMultigraph.cyclicCover`):
  `n` copies of the graph, in which the copy of `e₀` leaving a level arrives at the next,
  cyclically (`arrivalLevel`, `nextLevel`), and every other edge stays in its level. The
  copy at the level `i` of a vertex or an edge `a` is `pairIndex i a`, which `pairLevel`
  and `pairBase` read back. Along an edge on a cycle, the cover of a connected graph is
  connected (`FiniteMultigraph.cyclicCover_connected`).
- **The cover of a diagram** (`DiagramPresentation.cyclicCover`, and with `k + 1` levels
  `PresentedDiagram.cyclicCover` and `DiagramOver.cyclicCover`) labels each copy of a
  vertex by the vertex's star and each copy of an edge by the edge's link. It keeps:
  - simple ray links and ray-injectivity (`DiagramPresentation.cyclicCover_simple`,
    `DiagramOver.cyclicCover_rayInjective`);
  - correctness: a solution of the diagram's equations, read at the base of each copy,
    solves the cover's (`DiagramOver.cyclicCover_correct`);
  - incidence and freedom, port by port (`DiagramOver.cyclicCover_portIncident_iff`,
    `DiagramOver.cyclicCover_freePort_iff`), and so saturation by #185's criterion, since
    a port's linkability depends only on its star and position
    (`DiagramOver.cyclicCover_saturated`).

  It has `k + 1` copies of each vertex and of each free port
  (`DiagramOver.cyclicCover_vertexCount`, `DiagramOver.cyclicCoverFreePorts`,
  `DiagramOver.cyclicCover_freePortList_length`).
- **Infinitely many classes.** Covers with different numbers of levels are different
  classes, since an isomorphism keeps the number of vertices
  (`RayInjectiveCorrectSaturatedDiagram.cyclicCover`,
  `RayInjectiveCorrectSaturatedDiagram.cyclicCover_injective`). So the classes lie in no
  list (`RawConstellation.not_finiteClasses_of_onCycle`), and `⊥^fin` counting classes
  fails across such a cycle (`not_orthogonalFinClasses_of_onCycle`). Covers with different
  numbers of levels are already different diagrams up to isomorphism, with no saturation
  (`DiagramOver.sourceDiagramOf_cyclicCover_injective`, moved here from
  `EnrichedExecutionTrees` by #58 record 7552934197).
- **Infinitely many entries, through a free ray.** The entry of the cover with `k + 1`
  levels has `k + 1` rays for each free ray of the diagram
  (`rayInjectiveExecution_cyclicCover_size`; `UnorderedAlphaStar.size` counts the rays of
  a star). With a free ray the entries are pairwise different
  (`not_finiteEntries_of_onCycle`), and `⊥^fin` on sets of entries fails
  (`not_orthogonalFin_of_onCycle`). Without one, every cover is closed and its entry is
  `[]`: counted as a set, Example 4.21's `Σ_{i=1}^∞ []` is the one entry `[]`
  (`CyclicCoversExamples.loop_singleEntry`).
- **Counting**, in general: an index bijection between `Fin`s (`IndexBijection.eq_of_fin`,
  through `Indexing`'s `fin_le_of_injective`), and an injective sequence in no list
  (`List.not_forall_mem_of_injective`).

Scope: general stellar mathematics on the ray-injective reconstruction of ES2022's
execution, the entries under `hMGU`. Classes are counted up to diagram isomorphism, and
entries are stars up to α and reindexing. The hypothesis is a correct saturated diagram
with an edge on a cycle. `DependencyCycles` finds one from a cycle of `D[Φ; B]` under
bounded support, unique partners and correct diagrams: the diagram of the cycle's
component (`RawConstellation.exists_onCycle_of_closedWalk`,
`RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect`). Outside those
conditions, that a cycle of `D[Φ]` gives such a diagram is not proved.
`CyclicCoversExamples` builds one explicitly for Figure 29. Not here: Thm 4.31 and
Cor 4.32, which `StellarCorrectness` assembles, and Prop 4.30, false as printed (#30).
New implementation mathematics: the sources unfold cycles by hand.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Counting -/

section Counting

/-- **An index bijection between `Fin m` and `Fin n` has `m = n`.** -/
theorem IndexBijection.eq_of_fin {m n : Nat} (π : IndexBijection (Fin m) (Fin n)) : m = n :=
  Nat.le_antisymm (fin_le_of_injective π.forward π.forward_injective)
    (fin_le_of_injective π.backward π.backward_injective)

/-- **The number of rays of a star**, which its variants share. -/
def UnorderedAlphaStar.size : UnorderedAlphaStar σ → Nat :=
  Quotient.lift (fun a => a.1) fun _ _ h => by
    obtain ⟨π, -⟩ := h
    exact π.eq_of_fin

/-- **An injective sequence does not lie in a list**: its first `L.length + 1` terms
would have distinct positions in `L`. -/
theorem List.not_forall_mem_of_injective {α : Type} {f : Nat → α} (hf : Function.Injective f)
    (L : List α) : ¬ ∀ k, f k ∈ L := by
  intro h
  classical
  refine no_injection_fin_succ L.length
    (fun i => ⟨L.idxOf (f i.val), List.idxOf_lt_length_of_mem (h i.val)⟩) fun i j hij => ?_
  have hget := congrArg L.get hij
  simp only [List.get_eq_getElem, List.getElem_idxOf] at hget
  exact Fin.ext (hf hget)

end Counting

/-! ## Edges on a cycle -/

namespace FiniteMultigraph

/-- A **walk that does not use the edge `e₀`**. -/
inductive AvoidingWalk (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) :
    Fin g.vertexCount → Fin g.vertexCount → Prop where
  | refl (v : Fin g.vertexCount) : AvoidingWalk g e₀ v v
  | step (e : Fin g.edgeCount) (avoids : e ≠ e₀) {u v w : Fin g.vertexCount}
      (adjacent :
        (u = g.source e ∧ v = g.target e) ∨
        (u = g.target e ∧ v = g.source e))
      (tail : AvoidingWalk g e₀ v w) : AvoidingWalk g e₀ u w

theorem AvoidingWalk.trans {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    {u v w : Fin g.vertexCount} (p : g.AvoidingWalk e₀ u v) (q : g.AvoidingWalk e₀ v w) :
    g.AvoidingWalk e₀ u w := by
  induction p with
  | refl _ => exact q
  | step e he adjacent _ ih => exact .step e he adjacent (ih q)

theorem AvoidingWalk.symm {g : FiniteMultigraph} {e₀ : Fin g.edgeCount}
    {u v : Fin g.vertexCount} (p : g.AvoidingWalk e₀ u v) : g.AvoidingWalk e₀ v u := by
  induction p with
  | refl v => exact .refl v
  | step e he adjacent _ ih =>
      refine ih.trans (.step e he ?_ (.refl _))
      rcases adjacent with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩

/-- An edge **lies on a cycle** when a walk that does not use it joins its two ends. In a
connected graph, these are the edges whose removal leaves it connected. A loop lies on a
cycle. -/
def OnCycle (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) : Prop :=
  g.AvoidingWalk e₀ (g.source e₀) (g.target e₀)

/-- **Every walk can avoid an edge on a cycle**: each use of the edge is replaced by the
cycle's other way round. -/
theorem OnCycle.avoidingWalk {g : FiniteMultigraph} {e₀ : Fin g.edgeCount} (h : g.OnCycle e₀)
    {u v : Fin g.vertexCount} (p : g.Walk u v) : g.AvoidingWalk e₀ u v := by
  induction p with
  | refl v => exact .refl v
  | step e adjacent _ ih =>
      by_cases he : e = e₀
      · have hc : g.AvoidingWalk e₀ (g.source e) (g.target e) := by
          rw [he]
          exact h
        rcases adjacent with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu]
          rw [hv] at ih
          exact hc.trans ih
        · rw [hu]
          rw [hv] at ih
          exact hc.symm.trans ih
      · exact .step e he adjacent ih

variable {g : FiniteMultigraph}

/-- **In a graph with no edge on a cycle, a walk that never comes straight back visits no
vertex twice.** By induction on the distance between two visits: two visits one step apart
are the ends of a loop, and two visits two steps apart a return. Further apart, the walk
between them goes from the second vertex back to the first without the edge between those,
since it visits no vertex twice in between, so that edge lies on a cycle. -/
theorem VertexWalk.ne_of_not_onCycle (hT : ∀ e, ¬ g.OnCycle e) {x : Nat → Fin g.vertexCount}
    {n : Nat} (hw : g.VertexWalk x n) (hr : ∀ i, i + 2 ≤ n → x i ≠ x (i + 2)) :
    ∀ k i, i + k + 1 ≤ n → x i ≠ x (i + k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hle heq
    obtain ⟨e₀, h₀⟩ := hw i (by omega)
    match k, ih, hle, heq with
    | 0, _, _, heq =>
        apply hT e₀
        have hloop : g.source e₀ = g.target e₀ := by
          rcases h₀ with ⟨hs, ht⟩ | ⟨ht, hs⟩
          · rw [← hs, ← ht]
            exact heq
          · rw [← hs, ← ht]
            exact heq.symm
        unfold OnCycle
        rw [hloop]
        exact .refl _
    | 1, _, hle, heq => exact hr i (by omega) heq
    | k + 2, ih, hle, heq =>
        -- the walk from `x (i + 1)` on avoids `e₀`
        have avoid : ∀ l, l ≤ k + 2 → g.AvoidingWalk e₀ (x (i + 1)) (x (i + 1 + l)) := by
          intro l
          induction l with
          | zero => intro _; exact .refl _
          | succ l ihl =>
              intro hl
              obtain ⟨e, he⟩ := hw (i + 1 + l) (by omega)
              have hne : e ≠ e₀ := by
                intro hee
                subst hee
                -- the ends of `e` are `x i` and `x (i + 1)`, and also `x p` and `x (p + 1)`
                have key : x (i + 1 + l) = x i ∨
                    (x (i + 1 + l) = x (i + 1) ∧ x (i + 1 + l + 1) = x i) := by
                  rcases h₀ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases he with ⟨b1, b2⟩ | ⟨b1, b2⟩
                  · exact Or.inl (b1.trans a1.symm)
                  · exact Or.inr ⟨b1.trans a2.symm, b2.trans a1.symm⟩
                  · exact Or.inr ⟨b1.trans a2.symm, b2.trans a1.symm⟩
                  · exact Or.inl (b1.trans a1.symm)
                rcases key with hk | ⟨hk1, hk2⟩
                · have := ih l (by omega) i (by omega)
                  rw [show i + l + 1 = i + 1 + l by omega] at this
                  exact this hk.symm
                · cases l with
                  | zero =>
                      apply hr i (by omega)
                      rw [show i + 2 = i + 1 + 0 + 1 by omega]
                      exact hk2.symm
                  | succ l =>
                      have := ih l (by omega) (i + 1) (by omega)
                      rw [show i + 1 + l + 1 = i + 1 + (l + 1) by omega] at this
                      exact this hk1.symm
              refine (ihl (by omega)).trans (.step e hne ?_ (.refl _))
              rw [show i + 1 + (l + 1) = i + 1 + l + 1 by omega]
              exact he
        have hcyc : g.AvoidingWalk e₀ (x (i + 1)) (x i) := by
          have := avoid (k + 2) (Nat.le_refl _)
          rw [show i + 1 + (k + 2) = i + (k + 2) + 1 by omega, ← heq] at this
          exact this
        apply hT e₀
        unfold OnCycle
        rcases h₀ with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [← hs, ← ht]
          exact hcyc.symm
        · rw [← hs, ← ht]
          exact hcyc

/-- **So such a walk is shorter than the number of vertices**: its `n + 1` visits are to
different vertices. -/
theorem VertexWalk.lt_vertexCount_of_not_onCycle (hT : ∀ e, ¬ g.OnCycle e)
    {x : Nat → Fin g.vertexCount} {n : Nat} (hw : g.VertexWalk x n)
    (hr : ∀ i, i + 2 ≤ n → x i ≠ x (i + 2)) : n < g.vertexCount := by
  have hinj : Function.Injective fun i : Fin (n + 1) => x i.val := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · have := hw.ne_of_not_onCycle hT hr (b.val - a.val - 1) a.val (by omega)
      rw [show a.val + (b.val - a.val - 1) + 1 = b.val by omega] at this
      exact absurd hab this
    · exact h
    · have := hw.ne_of_not_onCycle hT hr (a.val - b.val - 1) b.val (by omega)
      rw [show b.val + (a.val - b.val - 1) + 1 = a.val by omega] at this
      exact absurd hab.symm this
  exact fin_le_of_injective _ hinj

end FiniteMultigraph

/-! ## Levels -/

section Levels

/-- The pair `(i, a)` as an index of `Fin (n * m)`: `a + m·i`. -/
def pairIndex {n m : Nat} (i : Fin n) (a : Fin m) : Fin (n * m) :=
  ⟨a.val + m * i.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have h := Nat.mul_le_mul_left m hi
    rw [Nat.mul_add_one, Nat.mul_comm m n] at h
    have ha := a.isLt
    omega⟩

private theorem pos_of_fin_mul {n m : Nat} (x : Fin (n * m)) : 0 < m :=
  Nat.pos_of_ne_zero fun h => by
    have hx : x.val < n * m := x.isLt
    have h0 : n * m = 0 := by rw [h, Nat.mul_zero]
    omega

/-- The **level** of an index of `Fin (n * m)`. -/
def pairLevel {n m : Nat} (x : Fin (n * m)) : Fin n :=
  ⟨x.val / m, (Nat.div_lt_iff_lt_mul (pos_of_fin_mul x)).mpr x.isLt⟩

/-- Its **place** within the level. -/
def pairBase {n m : Nat} (x : Fin (n * m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ (pos_of_fin_mul x)⟩

theorem pairLevel_pairIndex {n m : Nat} (i : Fin n) (a : Fin m) :
    pairLevel (pairIndex i a) = i := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  apply Fin.ext
  show (a.val + m * i.val) / m = i.val
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt a.isLt, Nat.zero_add]

theorem pairBase_pairIndex {n m : Nat} (i : Fin n) (a : Fin m) : pairBase (pairIndex i a) = a := by
  apply Fin.ext
  show (a.val + m * i.val) % m = a.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

theorem pairIndex_pairLevel_pairBase {n m : Nat} (x : Fin (n * m)) :
    pairIndex (pairLevel x) (pairBase x) = x :=
  Fin.ext (Nat.mod_add_div x.val m)

theorem eq_of_pairLevel_pairBase {n m : Nat} {x y : Fin (n * m)} (hl : pairLevel x = pairLevel y)
    (hb : pairBase x = pairBase y) : x = y := by
  rw [← pairIndex_pairLevel_pairBase x, ← pairIndex_pairLevel_pairBase y, hl, hb]

/-- The **next level**, cyclically: `i + 1`, and `0` after the last. -/
def nextLevel {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The **previous level**, cyclically. -/
def prevLevel {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem nextLevel_prevLevel {n : Nat} (i : Fin n) : nextLevel (prevLevel i) = i := by
  have hi := i.isLt
  apply Fin.ext
  show ((i.val + (n - 1)) % n + 1) % n = i.val
  rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

theorem prevLevel_nextLevel {n : Nat} (i : Fin n) : prevLevel (nextLevel i) = i := by
  have hi := i.isLt
  apply Fin.ext
  show ((i.val + 1) % n + (n - 1)) % n = i.val
  rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

theorem nextLevel_of_lt {n m : Nat} (h : m + 1 < n) :
    nextLevel (⟨m, Nat.lt_of_succ_lt h⟩ : Fin n) = ⟨m + 1, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

/-- The level at which the copy of the edge `e` leaving the level `i` arrives: the next
level for `e₀`, the same level for any other edge. -/
def arrivalLevel {E n : Nat} (e₀ e : Fin E) (i : Fin n) : Fin n :=
  if e = e₀ then nextLevel i else i

theorem arrivalLevel_injective {E n : Nat} (e₀ e : Fin E) :
    Function.Injective (arrivalLevel (n := n) e₀ e) := by
  intro i j h
  by_cases he : e = e₀
  · simp only [arrivalLevel, he] at h
    rw [← prevLevel_nextLevel i, ← prevLevel_nextLevel j]
    simp only [ite_true] at h
    rw [h]
  · simpa [arrivalLevel, he] using h

theorem exists_arrivalLevel {E n : Nat} (e₀ e : Fin E) (i : Fin n) :
    ∃ j, arrivalLevel e₀ e j = i := by
  by_cases he : e = e₀
  · exact ⟨prevLevel i, by simp [arrivalLevel, he, nextLevel_prevLevel]⟩
  · exact ⟨i, by simp [arrivalLevel, he]⟩

end Levels

/-! ## The cyclic cover of a graph -/

namespace FiniteMultigraph

/-- The **cyclic cover with `n` levels along the edge `e₀`**: `n` copies of the graph, in
which the copy of `e₀` leaving each level arrives at the next, cyclically, and every
other edge stays in its level. The copy at the level `i` of a vertex or an edge `a` is
`pairIndex i a`. -/
def cyclicCover (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) (n : Nat) : FiniteMultigraph where
  vertexCount := n * g.vertexCount
  edgeCount := n * g.edgeCount
  source a := pairIndex (pairLevel a) (g.source (pairBase a))
  target a := pairIndex (arrivalLevel e₀ (pairBase a) (pairLevel a)) (g.target (pairBase a))

theorem cyclicCover_source (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) {n : Nat} (i : Fin n)
    (e : Fin g.edgeCount) :
    (g.cyclicCover e₀ n).source (pairIndex i e) = pairIndex i (g.source e) := by
  show pairIndex (pairLevel (pairIndex i e)) (g.source (pairBase (pairIndex i e))) = _
  rw [pairLevel_pairIndex, pairBase_pairIndex]

theorem cyclicCover_target (g : FiniteMultigraph) (e₀ : Fin g.edgeCount) {n : Nat} (i : Fin n)
    (e : Fin g.edgeCount) :
    (g.cyclicCover e₀ n).target (pairIndex i e) = pairIndex (arrivalLevel e₀ e i) (g.target e) := by
  show pairIndex (arrivalLevel e₀ (pairBase (pairIndex i e)) (pairLevel (pairIndex i e)))
    (g.target (pairBase (pairIndex i e))) = _
  rw [pairLevel_pairIndex, pairBase_pairIndex]

/-- **The cover of a connected graph along an edge on a cycle is connected**: a walk
that avoids `e₀` stays in its level, the copy of `e₀` leaving a level followed by the
cycle back climbs one level, and every level is reached from the first. -/
theorem cyclicCover_connected {g : FiniteMultigraph} {e₀ : Fin g.edgeCount} (hc : g.Connected)
    (hcyc : g.OnCycle e₀) (k : Nat) : (g.cyclicCover e₀ (k + 1)).Connected := by
  have lift : ∀ (i : Fin (k + 1)) {u v : Fin g.vertexCount}, g.AvoidingWalk e₀ u v →
      (g.cyclicCover e₀ (k + 1)).Walk (pairIndex i u) (pairIndex i v) := by
    intro i u v p
    induction p with
    | refl v => exact .refl _
    | step e he adjacent _ ih =>
        refine .step (pairIndex i e) ?_ ih
        rw [cyclicCover_source, cyclicCover_target]
        have harr : arrivalLevel e₀ e i = i := by simp [arrivalLevel, he]
        rw [harr]
        rcases adjacent with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨by rw [hu], by rw [hv]⟩
        · exact Or.inr ⟨by rw [hu], by rw [hv]⟩
  have up : ∀ i : Fin (k + 1), (g.cyclicCover e₀ (k + 1)).Walk (pairIndex i (g.source e₀))
      (pairIndex (nextLevel i) (g.source e₀)) := by
    intro i
    have harr : arrivalLevel e₀ e₀ i = nextLevel i := by simp [arrivalLevel]
    refine .step (pairIndex i e₀) (Or.inl ⟨(cyclicCover_source g e₀ i e₀).symm, ?_⟩)
      (lift (nextLevel i) hcyc.symm)
    rw [cyclicCover_target, harr]
  have levels : ∀ (m : Nat) (hm : m < k + 1), (g.cyclicCover e₀ (k + 1)).Walk
      (pairIndex ⟨0, Nat.succ_pos k⟩ (g.source e₀)) (pairIndex ⟨m, hm⟩ (g.source e₀)) := by
    intro m
    induction m with
    | zero => exact fun _ => .refl _
    | succ m ih =>
        intro hm
        have h := up ⟨m, Nat.lt_of_succ_lt hm⟩
        rw [nextLevel_of_lt hm] at h
        exact (ih (Nat.lt_of_succ_lt hm)).trans h
  have reach : ∀ x, (g.cyclicCover e₀ (k + 1)).Walk
      (pairIndex ⟨0, Nat.succ_pos k⟩ (g.source e₀)) x := by
    intro x
    rw [← pairIndex_pairLevel_pairBase x]
    exact (levels (pairLevel x).val (pairLevel x).isLt).trans
      (lift (pairLevel x) (hcyc.avoidingWalk (hc.2 (g.source e₀) (pairBase x))))
  exact ⟨Nat.mul_pos (Nat.succ_pos k) hc.1, fun x y => (reach x).symm.trans (reach y)⟩

end FiniteMultigraph

/-! ## The cyclic cover of a diagram -/

section Presentation

variable {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

namespace DiagramPresentation

/-- The **cyclic cover of a diagram presentation** along `e₀`: the cover of its graph,
each copy of a vertex labelled by the vertex's star, and each copy of an edge by the
edge's link. -/
def cyclicCover (δ : DiagramPresentation Φ A) (e₀ : Fin δ.graph.edgeCount) (n : Nat) :
    DiagramPresentation Φ A where
  graph := δ.graph.cyclicCover e₀ n
  map :=
    { vertex := fun x => δ.map.vertex (pairBase x)
      vertexDefined := fun x => δ.map.vertexDefined (pairBase x)
      edge := fun a => δ.map.edge (pairBase a)
      preservesSource := fun a => by
        show (δ.map.edge (pairBase a)).source =
          δ.map.vertex (pairBase (pairIndex (pairLevel a) (δ.graph.source (pairBase a))))
        rw [pairBase_pairIndex]
        exact δ.map.preservesSource _
      preservesTarget := fun a => by
        show (δ.map.edge (pairBase a)).target =
          δ.map.vertex (pairBase (pairIndex (arrivalLevel e₀ (pairBase a) (pairLevel a))
            (δ.graph.target (pairBase a))))
        rw [pairBase_pairIndex]
        exact δ.map.preservesTarget _ }

variable (δ : DiagramPresentation Φ A) (e₀ : Fin δ.graph.edgeCount) (n : Nat)

/-- The port of `δ` that a port of the cover copies. -/
def coverBase (p : RayPort (δ.cyclicCover e₀ n).graph) : RayPort δ.graph :=
  ⟨pairBase p.vertex, p.position⟩

/-- The copy of a port of `δ` at a level of the cover. -/
def coverLift (i : Fin n) (q : RayPort δ.graph) : RayPort (δ.cyclicCover e₀ n).graph :=
  ⟨pairIndex i q.vertex, q.position⟩

theorem coverBase_coverLift (i : Fin n) (q : RayPort δ.graph) :
    δ.coverBase e₀ n (δ.coverLift e₀ n i q) = q := by
  show (⟨pairBase (pairIndex i q.vertex), q.position⟩ : RayPort δ.graph) = q
  rw [pairBase_pairIndex]

theorem coverLift_coverBase (p : RayPort (δ.cyclicCover e₀ n).graph) :
    δ.coverLift e₀ n (pairLevel p.vertex) (δ.coverBase e₀ n p) = p := by
  cases p with
  | mk v j =>
      exact congrArg (fun w => (⟨w, j⟩ : RayPort (δ.cyclicCover e₀ n).graph))
        (pairIndex_pairLevel_pairBase v)

theorem cyclicCover_leftPort (i : Fin n) (e : Fin δ.graph.edgeCount) :
    (δ.cyclicCover e₀ n).leftPort (pairIndex i e) = δ.coverLift e₀ n i (δ.leftPort e) := by
  show (⟨(δ.graph.cyclicCover e₀ n).source (pairIndex i e),
      (δ.map.edge (pairBase (pairIndex i e))).left.index.val⟩ :
        RayPort (δ.graph.cyclicCover e₀ n)) =
    ⟨pairIndex i (δ.graph.source e), (δ.map.edge e).left.index.val⟩
  rw [FiniteMultigraph.cyclicCover_source, pairBase_pairIndex]

theorem cyclicCover_rightPort (i : Fin n) (e : Fin δ.graph.edgeCount) :
    (δ.cyclicCover e₀ n).rightPort (pairIndex i e) =
      δ.coverLift e₀ n (arrivalLevel e₀ e i) (δ.rightPort e) := by
  show (⟨(δ.graph.cyclicCover e₀ n).target (pairIndex i e),
      (δ.map.edge (pairBase (pairIndex i e))).right.index.val⟩ :
        RayPort (δ.graph.cyclicCover e₀ n)) =
    ⟨pairIndex (arrivalLevel e₀ e i) (δ.graph.target e), (δ.map.edge e).right.index.val⟩
  rw [FiniteMultigraph.cyclicCover_target, pairBase_pairIndex]

theorem coverBase_leftPort (a : Fin (δ.cyclicCover e₀ n).graph.edgeCount) :
    δ.coverBase e₀ n ((δ.cyclicCover e₀ n).leftPort a) = δ.leftPort (pairBase a) := by
  show (⟨pairBase (pairIndex (pairLevel a) (δ.graph.source (pairBase a))),
      (δ.map.edge (pairBase a)).left.index.val⟩ : RayPort δ.graph) = _
  rw [pairBase_pairIndex]
  rfl

theorem coverBase_rightPort (a : Fin (δ.cyclicCover e₀ n).graph.edgeCount) :
    δ.coverBase e₀ n ((δ.cyclicCover e₀ n).rightPort a) = δ.rightPort (pairBase a) := by
  show (⟨pairBase (pairIndex (arrivalLevel e₀ (pairBase a) (pairLevel a))
      (δ.graph.target (pairBase a))), (δ.map.edge (pairBase a)).right.index.val⟩ :
        RayPort δ.graph) = _
  rw [pairBase_pairIndex]
  rfl

theorem pairLevel_leftPort (a : Fin (δ.cyclicCover e₀ n).graph.edgeCount) :
    pairLevel ((δ.cyclicCover e₀ n).leftPort a).vertex = pairLevel a :=
  pairLevel_pairIndex _ _

theorem pairLevel_rightPort (a : Fin (δ.cyclicCover e₀ n).graph.edgeCount) :
    pairLevel ((δ.cyclicCover e₀ n).rightPort a).vertex =
      arrivalLevel e₀ (pairBase a) (pairLevel a) :=
  pairLevel_pairIndex _ _

/-- **The cover keeps simple ray links**: two copies of one edge leave different levels,
so their left ends differ, and the two ends of one copy, or two copies of different
edges forming one link, would give the same at `δ`. -/
theorem cyclicCover_simple {δ : DiagramPresentation Φ A} {e₀ : Fin δ.graph.edgeCount} {n : Nat}
    (h : SimpleRayLinks δ) : SimpleRayLinks (δ.cyclicCover e₀ n) := by
  refine ⟨fun a ha => h.1 (pairBase a) ?_, fun a b hab hsame => ?_⟩
  · have k := congrArg (δ.coverBase e₀ n) ha
    rwa [coverBase_leftPort, coverBase_rightPort] at k
  · by_cases hbase : pairBase a = pairBase b
    · rcases hsame with ⟨hl, -⟩ | ⟨hl, -⟩
      · apply hab
        have k : pairLevel ((δ.cyclicCover e₀ n).leftPort a).vertex =
            pairLevel ((δ.cyclicCover e₀ n).leftPort b).vertex := by rw [hl]
        rw [pairLevel_leftPort, pairLevel_leftPort] at k
        exact eq_of_pairLevel_pairBase k hbase
      · have k := congrArg (δ.coverBase e₀ n) hl
        rw [coverBase_leftPort, coverBase_rightPort, ← hbase] at k
        exact h.1 _ k
    · refine h.2 _ _ hbase ?_
      rcases hsame with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · have kl := congrArg (δ.coverBase e₀ n) hl
        have kr := congrArg (δ.coverBase e₀ n) hr
        rw [coverBase_leftPort, coverBase_leftPort] at kl
        rw [coverBase_rightPort, coverBase_rightPort] at kr
        exact Or.inl ⟨kl, kr⟩
      · have kl := congrArg (δ.coverBase e₀ n) hl
        have kr := congrArg (δ.coverBase e₀ n) hr
        rw [coverBase_leftPort, coverBase_rightPort] at kl
        rw [coverBase_rightPort, coverBase_leftPort] at kr
        exact Or.inr ⟨kl, kr⟩

end DiagramPresentation

/-- The **cyclic cover with `k + 1` levels** of a diagram along an edge `e₀` on a cycle:
connected by the cycle, and with simple ray links. -/
abbrev PresentedDiagram.cyclicCover (δ : PresentedDiagram Φ A)
    (e₀ : Fin δ.presentation.graph.edgeCount) (hcyc : δ.presentation.graph.OnCycle e₀)
    (k : Nat) : PresentedDiagram Φ A where
  presentation := δ.presentation.cyclicCover e₀ (k + 1)
  connected := FiniteMultigraph.cyclicCover_connected δ.connected hcyc k
  rayLinksSimple := DiagramPresentation.cyclicCover_simple δ.rayLinksSimple

end Presentation

/-! ## The cover over a constellation -/

section Over

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The **cyclic cover with `k + 1` levels** of a diagram over `Ψ`, on the same raw
constellation. -/
abbrev DiagramOver.cyclicCover (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (k : Nat) : DiagramOver Ψ A where
  raw := δ.raw
  identifies := δ.identifies
  diagram := δ.diagram.cyclicCover e₀ hcyc k

variable (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
  (hcyc : δ.graph.OnCycle e₀) (k : Nat)

/-- **It has `k + 1` copies of each vertex.** -/
theorem DiagramOver.cyclicCover_vertexCount :
    (δ.cyclicCover e₀ hcyc k).graph.vertexCount =
      (k + 1) * δ.graph.vertexCount :=
  rfl

/-- **A port is used by a copy of an edge only where the edge uses its base port.** -/
private theorem portUsedBy_base {p : RayPort (δ.cyclicCover e₀ hcyc k).graph}
    {a : Fin (δ.cyclicCover e₀ hcyc k).graph.edgeCount}
    (h : PortUsedBy (δ.cyclicCover e₀ hcyc k) p a) :
    PortUsedBy δ (δ.diagram.presentation.coverBase e₀ (k + 1) p) (pairBase a) := by
  rcases h with h | h
  · exact Or.inl ((δ.diagram.presentation.coverBase_leftPort e₀ (k + 1) a).symm.trans
      (congrArg _ h))
  · exact Or.inr ((δ.diagram.presentation.coverBase_rightPort e₀ (k + 1) a).symm.trans
      (congrArg _ h))

/-- **The cover of a ray-injective diagram is ray-injective**: two copies of edges at
one port copy one edge of `δ`, and they leave one level, since a copy's two ends do not
share a port. -/
theorem DiagramOver.cyclicCover_rayInjective (hi : DiagramRayInjective δ) :
    DiagramRayInjective (δ.cyclicCover e₀ hcyc k) := by
  intro p a b ha hb
  have hbase := hi _ _ _ (portUsedBy_base δ e₀ hcyc k ha) (portUsedBy_base δ e₀ hcyc k hb)
  apply eq_of_pairLevel_pairBase _ hbase
  have hloop := δ.diagram.rayLinksSimple.1
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have la : pairLevel p.vertex = pairLevel a := by
      rw [← ha]
      exact DiagramPresentation.pairLevel_leftPort δ.diagram.presentation e₀ (k + 1) a
    have lb : pairLevel p.vertex = pairLevel b := by
      rw [← hb]
      exact DiagramPresentation.pairLevel_leftPort δ.diagram.presentation e₀ (k + 1) b
    exact la.symm.trans lb
  · have k' := congrArg (δ.diagram.presentation.coverBase e₀ (k + 1)) (ha.trans hb.symm)
    rw [DiagramPresentation.coverBase_leftPort, DiagramPresentation.coverBase_rightPort,
      ← hbase] at k'
    exact (hloop _ k').elim
  · have k' := congrArg (δ.diagram.presentation.coverBase e₀ (k + 1)) (hb.trans ha.symm)
    rw [DiagramPresentation.coverBase_leftPort, DiagramPresentation.coverBase_rightPort,
      hbase] at k'
    exact (hloop _ k').elim
  · have la : pairLevel p.vertex = arrivalLevel e₀ (pairBase a) (pairLevel a) := by
      rw [← ha]
      exact DiagramPresentation.pairLevel_rightPort δ.diagram.presentation e₀ (k + 1) a
    have lb : pairLevel p.vertex = arrivalLevel e₀ (pairBase b) (pairLevel b) := by
      rw [← hb]
      exact DiagramPresentation.pairLevel_rightPort δ.diagram.presentation e₀ (k + 1) b
    rw [hbase] at la
    exact arrivalLevel_injective _ _ (la.symm.trans lb)

/-- A substitution read through a map of scopes `b`, with its values moved by `f`. -/
theorem ScopedTerm.subst_fromTerm_pullback {ι κ : Type} (θ : κ → Nat → ScopedTerm σ κ)
    (b : ι → κ) (f : κ → ι) (x : ι) (t : Term σ) :
    ScopedTerm.subst (fun y m => ScopedTerm.mapScope f (θ (b y) m)) (ScopedTerm.fromTerm x t) =
      ScopedTerm.mapScope f (ScopedTerm.subst θ (ScopedTerm.fromTerm (b x) t)) := by
  induction t with
  | var y => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst
          (fun y m => ScopedTerm.mapScope f (θ (b y) m)) (ScopedTerm.fromTerm x (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.mapScope f
          (ScopedTerm.subst θ (ScopedTerm.fromTerm (b x) (args i))))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **The cover of a correct diagram is correct**: a solution of `δ`'s equations, read
at the base of each copy, solves the cover's, its values moved to the first level. -/
theorem DiagramOver.cyclicCover_correct (hc : δ.correct2022) :
    (δ.cyclicCover e₀ hcyc k).correct2022 := by
  obtain ⟨θ, hθ⟩ := hc
  let f : Fin δ.graph.vertexCount →
      Fin ((k + 1) * δ.graph.vertexCount) :=
    pairIndex ⟨0, Nat.succ_pos k⟩
  have key : ∀ (x : Fin ((k + 1) * δ.graph.vertexCount)) (t : Term σ),
      ScopedTerm.subst (fun y m => ScopedTerm.mapScope f (θ (pairBase y) m))
          (ScopedTerm.fromTerm x t) =
        ScopedTerm.mapScope f (ScopedTerm.subst θ (ScopedTerm.fromTerm (pairBase x) t)) :=
    fun x t => ScopedTerm.subst_fromTerm_pullback θ pairBase f x t
  refine ⟨fun x m => ScopedTerm.mapScope f (θ (pairBase x) m), fun a => ?_⟩
  refine (key (pairIndex (pairLevel a) (δ.graph.source (pairBase a)))
    _).trans (Eq.trans ?_ (key (pairIndex (arrivalLevel e₀ (pairBase a) (pairLevel a))
      (δ.graph.target (pairBase a))) _).symm)
  rw [pairBase_pairIndex, pairBase_pairIndex]
  exact congrArg (ScopedTerm.mapScope f) (hθ (pairBase a))

/-- **A port of the cover is incident exactly when its base port is**: a link at the base
port has a copy ending at the port, leaving its level or the level before. -/
theorem DiagramOver.cyclicCover_portIncident_iff
    (p : RayPort (δ.cyclicCover e₀ hcyc k).graph) :
    PortIncident (δ.cyclicCover e₀ hcyc k) p ↔
      PortIncident δ (δ.diagram.presentation.coverBase e₀ (k + 1) p) := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨pairBase a, portUsedBy_base δ e₀ hcyc k h⟩
  · rintro ⟨e, h | h⟩
    · refine ⟨pairIndex (pairLevel p.vertex) e, Or.inl ?_⟩
      rw [DiagramPresentation.cyclicCover_leftPort, h]
      exact δ.diagram.presentation.coverLift_coverBase e₀ (k + 1) p
    · obtain ⟨j, hj⟩ := exists_arrivalLevel e₀ e (pairLevel p.vertex)
      refine ⟨pairIndex j e, Or.inr ?_⟩
      rw [DiagramPresentation.cyclicCover_rightPort, hj, h]
      exact δ.diagram.presentation.coverLift_coverBase e₀ (k + 1) p

/-- **A port of the cover is free exactly when its base port is**: it has the same star
and position. -/
theorem DiagramOver.cyclicCover_freePort_iff
    (p : RayPort (δ.cyclicCover e₀ hcyc k).graph) :
    FreePort (δ.cyclicCover e₀ hcyc k) p ↔
      FreePort δ (δ.diagram.presentation.coverBase e₀ (k + 1) p) :=
  and_congr Iff.rfl (not_congr (δ.cyclicCover_portIncident_iff e₀ hcyc k p))

/-- **The cover of a saturated diagram is saturated** (#185's criterion): a port of the
cover is linkable exactly when its base port is, and incident exactly when it is. -/
theorem DiagramOver.cyclicCover_saturated (hi : DiagramRayInjective δ)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (δ.cyclicCover e₀ hcyc k),
      δ.cyclicCover_rayInjective e₀ hcyc k hi⟩ : RayInjectiveDiagram Ψ A) := by
  have h := (rayInjectiveSaturated_iff_not_linkable δ hi).mp hsat
  exact rayInjectiveSaturated_of_not_linkable _ _ fun p hp =>
    h _ fun hq => hp ((δ.cyclicCover_portIncident_iff e₀ hcyc k p).mpr hq)

/-- **The free ports of the cover are the free ports of `δ` at each level**, numbered
level by level. -/
noncomputable def DiagramOver.cyclicCoverFreePorts :
    IndexBijection {p // FreePort (δ.cyclicCover e₀ hcyc k) p}
      (Fin ((k + 1) * δ.freePortList.length)) where
  forward p := pairIndex (pairLevel p.val.vertex)
    (δ.freePortOrder.backward ⟨δ.diagram.presentation.coverBase e₀ (k + 1) p.val,
      (δ.cyclicCover_freePort_iff e₀ hcyc k p.val).mp p.property⟩)
  backward y := ⟨δ.diagram.presentation.coverLift e₀ (k + 1) (pairLevel y)
      (δ.freePortOrder.forward (pairBase y)).val,
    (δ.cyclicCover_freePort_iff e₀ hcyc k _).mpr (by
      rw [DiagramPresentation.coverBase_coverLift]
      exact (δ.freePortOrder.forward (pairBase y)).property)⟩
  leftInv p := by
    apply Subtype.ext
    show δ.diagram.presentation.coverLift e₀ (k + 1) (pairLevel (pairIndex _ _))
      (δ.freePortOrder.forward (pairBase (pairIndex _ _))).val = p.val
    rw [pairLevel_pairIndex, pairBase_pairIndex, δ.freePortOrder.rightInv]
    exact δ.diagram.presentation.coverLift_coverBase e₀ (k + 1) p.val
  rightInv y := by
    have hq : δ.freePortOrder.backward ⟨δ.diagram.presentation.coverBase e₀ (k + 1)
        (δ.diagram.presentation.coverLift e₀ (k + 1) (pairLevel y)
          (δ.freePortOrder.forward (pairBase y)).val), by
            rw [DiagramPresentation.coverBase_coverLift]
            exact (δ.freePortOrder.forward (pairBase y)).property⟩ = pairBase y :=
      (congrArg δ.freePortOrder.backward (Subtype.ext
        (δ.diagram.presentation.coverBase_coverLift e₀ (k + 1) _ _))).trans
        (δ.freePortOrder.leftInv (pairBase y))
    show pairIndex (pairLevel (pairIndex (pairLevel y) _)) (δ.freePortOrder.backward _) = y
    rw [pairLevel_pairIndex, hq, pairIndex_pairLevel_pairBase]

/-- **The cover has `k + 1` free ports for each free port of `δ`.** -/
theorem DiagramOver.cyclicCover_freePortList_length :
    (δ.cyclicCover e₀ hcyc k).freePortList.length = (k + 1) * δ.freePortList.length :=
  ((δ.cyclicCover e₀ hcyc k).freePortOrder.trans (δ.cyclicCoverFreePorts e₀ hcyc k)).eq_of_fin

end Over

/-! ## Infinitely many classes -/

/-- **Covers with different numbers of levels are different diagrams**: an isomorphism keeps
the number of vertices, `k + 1` times `δ`'s. -/
theorem DiagramOver.sourceDiagramOf_cyclicCover_injective {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) :
    Function.Injective fun k => sourceDiagramOf (δ.cyclicCover e₀ hcyc k) := by
  intro k k' h
  obtain ⟨iso⟩ := Quotient.exact h
  have hV : (k + 1) * δ.graph.vertexCount = (k' + 1) * δ.graph.vertexCount :=
    iso.vertex.eq_of_fin
  have := Nat.eq_of_mul_eq_mul_right δ.diagram.connected.1 hV
  omega

section Classes

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}
  (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ)
  (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram Ψ A))
  (hc : δ.correct2022) (e₀ : Fin δ.graph.edgeCount)
  (hcyc : δ.graph.OnCycle e₀)

/-- The **correct saturated class of the cover with `k + 1` levels** of a correct
saturated ray-injective diagram along an edge on a cycle. -/
def RayInjectiveCorrectSaturatedDiagram.cyclicCover (k : Nat) :
    RayInjectiveCorrectSaturatedDiagram Ψ A :=
  ⟨⟨sourceDiagramOf (δ.cyclicCover e₀ hcyc k), δ.cyclicCover_rayInjective e₀ hcyc k hi⟩,
    δ.cyclicCover_saturated e₀ hcyc k hi hsat, δ.cyclicCover_correct e₀ hcyc k hc⟩

/-- **Covers with different numbers of levels are different classes**: an isomorphism
keeps the number of vertices, `(k + 1)` times `δ`'s. -/
theorem RayInjectiveCorrectSaturatedDiagram.cyclicCover_injective :
    Function.Injective (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc) := by
  intro k k' h
  have h' : sourceDiagramOf (δ.cyclicCover e₀ hcyc k) =
      sourceDiagramOf (δ.cyclicCover e₀ hcyc k') :=
    congrArg (fun d : RayInjectiveCorrectSaturatedDiagram Ψ A => d.val.val) h
  obtain ⟨iso⟩ := Quotient.exact h'
  have hV : (k + 1) * δ.graph.vertexCount =
      (k' + 1) * δ.graph.vertexCount :=
    iso.vertex.eq_of_fin
  have := Nat.eq_of_mul_eq_mul_right δ.diagram.connected.1 hV
  omega

/-- **The entry of the cover with `k + 1` levels has `k + 1` rays for each free ray of
`δ`**: it is the output star of the cover itself, with a principal solution of its
equations, and is indexed by its free ports. -/
theorem rayInjectiveExecution_cyclicCover_size
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (k : Nat) :
    (rayInjectiveExecution hMGU
      (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc k)).size =
      (k + 1) * δ.freePortList.length := by
  obtain ⟨u⟩ := (δ.cyclicCover e₀ hcyc k).principalProblemSolution_exists_of_singleMGU
    (δ.cyclicCover_correct e₀ hcyc k hc) (hMGU _)
  rw [rayInjectiveExecution_eq hMGU (⟨δ.cyclicCover e₀ hcyc k, rfl, u⟩ :
    (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc k).Presentation)]
  exact δ.cyclicCover_freePortList_length e₀ hcyc k

end Classes

section Infinite

variable {R : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **A cycle of links gives infinitely many correct saturated classes**: if a correct
saturated ray-injective diagram has an edge on a cycle, its covers are infinitely many
classes, so they lie in no list. -/
theorem RawConstellation.not_finiteClasses_of_onCycle (δ : DiagramOver (quotientOfRaw R) A)
    (hi : DiagramRayInjective δ)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) A))
    (hc : δ.correct2022) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) : ¬ R.FiniteClasses A :=
  fun ⟨L, hL⟩ => List.not_forall_mem_of_injective
    (RayInjectiveCorrectSaturatedDiagram.cyclicCover_injective δ hi hsat hc e₀ hcyc) L
    fun _ => hL _

/-- **With a free ray, a cycle of links gives infinitely many entries**: the entries of
the covers have `k + 1` times as many rays as `δ` has free rays, so they are pairwise
different. -/
theorem not_finiteEntries_of_onCycle
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (δ : DiagramOver (quotientOfRaw R) A) (hi : DiagramRayInjective δ)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) A))
    (hc : δ.correct2022) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (hfree : HasFreePort δ) :
    ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU R A) := by
  rintro ⟨L, hL⟩
  obtain ⟨p, hp⟩ := hfree
  have hpos : 0 < δ.freePortList.length :=
    List.length_pos_of_mem (DiagramOver.mem_freePortList.mpr hp)
  refine List.not_forall_mem_of_injective (f := fun k => rayInjectiveExecution hMGU
    (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc k)) ?_ L
    fun k => hL _ ⟨_, rfl⟩
  intro k k' h
  have hs : (rayInjectiveExecution hMGU
        (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc k)).size =
      (rayInjectiveExecution hMGU
        (RayInjectiveCorrectSaturatedDiagram.cyclicCover δ hi hsat hc e₀ hcyc k')).size :=
    congrArg UnorderedAlphaStar.size h
  rw [rayInjectiveExecution_cyclicCover_size, rayInjectiveExecution_cyclicCover_size] at hs
  have := Nat.eq_of_mul_eq_mul_right hpos hs
  omega

/-- **`⊥^fin` counting classes fails across a cycle of links** (thesis §69.4's reading). -/
theorem not_orthogonalFinClasses_of_onCycle {Φ₁ Φ₂ : RawConstellation σ}
    (δ : DiagramOver (quotientOfRaw (Φ₁.disjointUnion Φ₂)) A) (hi : DiagramRayInjective δ)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Φ₁.disjointUnion Φ₂)) A))
    (hc : δ.correct2022) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) : ¬ OrthogonalFinClasses A Φ₁ Φ₂ :=
  RawConstellation.not_finiteClasses_of_onCycle δ hi hsat hc e₀ hcyc

/-- **`⊥^fin` on sets of entries fails across a cycle of links through a free ray**
(ES2022 Def 5.1's reading). -/
theorem not_orthogonalFin_of_onCycle
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Φ₁ Φ₂ : RawConstellation σ}
    (δ : DiagramOver (quotientOfRaw (Φ₁.disjointUnion Φ₂)) A) (hi : DiagramRayInjective δ)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Φ₁.disjointUnion Φ₂)) A))
    (hc : δ.correct2022) (e₀ : Fin δ.graph.edgeCount)
    (hcyc : δ.graph.OnCycle e₀) (hfree : HasFreePort δ) :
    ¬ OrthogonalFin hMGU A Φ₁ Φ₂ :=
  not_finiteEntries_of_onCycle hMGU δ hi hsat hc e₀ hcyc hfree

end Infinite

end TranscendentalSyntax.SourceStellar
