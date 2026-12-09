import TranscendentalSyntax.CyclicCovers

/-!
# Automorphisms of diagrams

The paper's Lemma `lem:rigidity`, "a ray-injective diagram over an objective constellation whose
multigraph is a finite tree has no automorphism other than the identity", for diagrams over any
constellation, in the two steps of its proof: an automorphism that fixes a vertex is the identity,
and every automorphism of a diagram with no edge on a cycle fixes a vertex. The second step is
proved without the centre of a tree.

- **Walks through sequences of vertices**, which the second step uses, are in `Diagrams`
  (`FiniteMultigraph.VertexWalk`, `FiniteMultigraph.Adjacent`,
  `FiniteMultigraph.Walk.exists_vertexWalk`), and their bound in a multigraph with no edge on a
  cycle in `CyclicCovers` (`FiniteMultigraph.VertexWalk.ne_of_not_onCycle`,
  `FiniteMultigraph.VertexWalk.lt_vertexCount_of_not_onCycle`), moved there by #58 record
  7552934197.
- **The identity.** That a bijection that fixes every element is the identity is in `Indexing`
  (`IndexBijection.eq_identity`), and that an isomorphism of diagrams that fixes every vertex and
  every edge is the identity (`DiagramOverIsomorphism.eq_refl`), and that an isomorphism keeps
  adjacency (`DiagramOverIsomorphism.adjacent`), are in `DiagramQuotient`, moved there by #58
  record 7552934197.
- **An automorphism that fixes a vertex** of a ray-injective diagram is the identity
  (`DiagramOverIsomorphism.eq_refl_of_fixes`). Fixing an end of an edge, it fixes the port where
  the edge meets that end, since it keeps positions; the edge is the only edge at that port, so it
  is fixed, with its other end (`DiagramOverIsomorphism.fixes_edge_of_fixes_end`). The diagram is
  connected, so every vertex is fixed (`FiniteMultigraph.Connected.forall_of_closed`).
- **Automorphisms of trees.** No automorphism exchanges the ends of an edge on no cycle
  (`DiagramOverIsomorphism.not_exchanges_ends`): it would fix the edge, whose ends would then be
  one position of one star, so the edge would link a ray to itself (`not_dual_self`). Every
  automorphism `α` of a diagram with no edge on a cycle fixes a vertex
  (`DiagramOverIsomorphism.exists_fixed_of_not_onCycle`), by induction on the length `d` of a walk
  `x` from `x 0` to `α (x 0)`. A walk of length `0` ends at a fixed vertex, and a walk that comes
  straight back somewhere shortens by two. If `α (x 1) = x (d - 1)`, the walk from `x 1` to
  `x (d - 1)` is shorter by two, or, for `d = 1`, `α` exchanges the ends of an edge. Otherwise the
  walk, followed by its image under `α`, by the image of that, and so on, makes walks that never
  come straight back, of every length (`DiagramOverIsomorphism.exists_vertexWalk_of_not_turn`),
  against the count of vertices. So a ray-injective diagram with no edge on a cycle has no
  automorphism other than the identity (`DiagramOverIsomorphism.eq_refl_of_not_onCycle`).

**Source contract.** Lemma `lem:rigidity` and its proof. `eq_refl_of_fixes` is the step "An
automorphism `α` that fixes a vertex `v` is the identity", with `fixes_edge_of_fixes_end` its
sentences on ports and edges. `exists_fixed_of_not_onCycle` is the step "Every automorphism `α`
fixes a vertex", by another argument than the paper's centre (see the choices), and
`not_exchanges_ends` is that step's last case: "`α(e)` is an edge between `u` and `w`, hence `e`
itself … Then `r ⫫ r`, which is impossible". `eq_refl_of_not_onCycle` is the lemma. Theorem
`thm:HA` uses it "read on labels", in `EnrichedExecutionTrees`.

**Hypotheses.** `eq_refl_of_fixes` uses ray-injectivity, and the connectivity that every
`DiagramOver` has. `exists_fixed_of_not_onCycle` uses that no edge lies on a cycle, and
connectivity for a first walk; `not_exchanges_ends`, only that its edge lies on no cycle.
`eq_refl_of_not_onCycle` uses ray-injectivity and that no edge lies on a cycle. None uses the
lemma's objective constellation, since `not_dual_self` holds for every ray, nor saturation,
correctness, or anything of the constellation or the selection.

**Not claimed.** The centre of a tree, and the statement for bare multigraphs, that every
automorphism of a finite tree fixes a vertex or exchanges the ends of an edge: the proof excludes
the exchange on the diagram, where it meets it. Anything about diagrams with an edge on a cycle,
whose automorphisms need not be the identity (the `2`-cycle of Example `ex:symmetry`).

**Choices.** The lemma's "finite tree" is read as no edge of `δ.graph` on a cycle
(`FiniteMultigraph.OnCycle`, `EnrichedClass.Tree`'s reading), on the connected multigraph of a
diagram: no loop, no parallel edges and no cycle. The step "every automorphism fixes a vertex"
takes the displacement route rather than the paper's centre, since it needs only walks through
sequences of vertices and the count of vertices, where centres need distances, eccentricities or
repeated removal of leaves, which the library lacks. The induction is on the length of any walk
from a vertex to its image, rather than on a vertex of least displacement with a shortest walk, so
no minimum is taken. The long walks are built without powers of `α`: the walk of `k + 2` copies is
the walk, followed by the image of the walk of `k + 1` copies. Walks are sequences
`Nat → Fin g.vertexCount` with a length, read up to the length. `fixes_edge_of_fixes_end` repeats
the four cases of `DiagramOverIsomorphism.portUsedBy_forward`, to keep this module off the imports
of `WireFusion`, where that theorem was; it is in `DiagramAdmissibility` now, moved there by #58
record 7552934197.

**`Classical.choice`.** None: every declaration depends on `propext` and `Quot.sound` at most.

Scope: general stellar mathematics on diagrams over a constellation, with the library's
isomorphisms of diagrams (`DiagramOverIsomorphism`: bijections of vertices and edges that keep
stars, positions and links). New mathematics: the paper proves the lemma through the centre of a
tree; this proof is original (M6 of hiding adequacy, #58 records 7540076431 and 7545856257).
-/

namespace TranscendentalSyntax.SourceStellar

namespace DiagramOverIsomorphism

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

variable {δ : DiagramOver Ψ A}

/-! ## An automorphism that fixes a vertex -/

/-- **An automorphism of a ray-injective diagram that fixes an end of an edge fixes the edge
and both its ends.** It fixes the port where the edge meets that end, since it keeps
positions; by ray-injectivity the edge is the only one there, so the edge's image is the edge.
Its other end then goes to an end of the edge, which is the other end, or the fixed end when
the edge is a loop. -/
theorem fixes_edge_of_fixes_end (hi : DiagramRayInjective δ) (α : DiagramOverIsomorphism δ δ)
    {e : Fin δ.graph.edgeCount}
    (h : α.vertex.forward (δ.graph.source e) = δ.graph.source e ∨
      α.vertex.forward (δ.graph.target e) = δ.graph.target e) :
    α.edge.forward e = e ∧ α.vertex.forward (δ.graph.source e) = δ.graph.source e ∧
      α.vertex.forward (δ.graph.target e) = δ.graph.target e := by
  have hfix : α.edge.forward e = e := by
    obtain ⟨p, hpe, hp⟩ : ∃ p, PortUsedBy δ p e ∧ mapRayPort α.vertex p = p := by
      rcases h with h | h
      · refine ⟨δ.diagram.presentation.leftPort e, Or.inl rfl, ?_⟩
        show (⟨α.vertex.forward (δ.graph.source e), _⟩ : RayPort δ.graph) = ⟨δ.graph.source e, _⟩
        rw [h]
        rfl
      · refine ⟨δ.diagram.presentation.rightPort e, Or.inr rfl, ?_⟩
        show (⟨α.vertex.forward (δ.graph.target e), _⟩ : RayPort δ.graph) = ⟨δ.graph.target e, _⟩
        rw [h]
        rfl
    refine hi p _ _ ?_ hpe
    rcases α.rayLink e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hpe with hpe | hpe
    · exact Or.inl (hl.symm.trans ((congrArg (mapRayPort α.vertex) hpe).trans hp))
    · exact Or.inr (hr.symm.trans ((congrArg (mapRayPort α.vertex) hpe).trans hp))
    · exact Or.inr (hl.symm.trans ((congrArg (mapRayPort α.vertex) hpe).trans hp))
    · exact Or.inl (hr.symm.trans ((congrArg (mapRayPort α.vertex) hpe).trans hp))
  refine ⟨hfix, ?_⟩
  rcases α.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : α.vertex.forward (δ.graph.source e) = δ.graph.source (α.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : α.vertex.forward (δ.graph.target e) = δ.graph.target (α.edge.forward e) :=
      congrArg RayPort.vertex h2
    rw [hfix] at e1 e2
    exact ⟨e1, e2⟩
  · have e1 : α.vertex.forward (δ.graph.source e) = δ.graph.target (α.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : α.vertex.forward (δ.graph.target e) = δ.graph.source (α.edge.forward e) :=
      congrArg RayPort.vertex h2
    rw [hfix] at e1 e2
    rcases h with h | h
    · have hst : δ.graph.source e = δ.graph.target e := h.symm.trans e1
      rw [← hst]
      exact ⟨h, h⟩
    · have hts : δ.graph.target e = δ.graph.source e := h.symm.trans e2
      rw [hts]
      rw [hts] at h
      exact ⟨h, h⟩

/-- **An automorphism of a ray-injective diagram that fixes one vertex is the identity**: the
fixed vertices are closed along every edge (`fixes_edge_of_fixes_end`), so by connectivity
every vertex is fixed, and with it every edge. This is the first step of the proof of Lemma
`lem:rigidity`. -/
theorem eq_refl_of_fixes (hi : DiagramRayInjective δ) (α : DiagramOverIsomorphism δ δ)
    {v₀ : Fin δ.graph.vertexCount} (h₀ : α.vertex.forward v₀ = v₀) :
    α = DiagramOverIsomorphism.refl δ := by
  have hv : ∀ v, α.vertex.forward v = v :=
    δ.diagram.connected.forall_of_closed (fun v => α.vertex.forward v = v) v₀ h₀ fun e =>
      ⟨fun h => (α.fixes_edge_of_fixes_end hi (Or.inl h)).2.2,
        fun h => (α.fixes_edge_of_fixes_end hi (Or.inr h)).2.1⟩
  exact α.eq_refl hv fun e => (α.fixes_edge_of_fixes_end hi (Or.inl (hv _))).1

/-! ## Automorphisms of trees -/

/-- **No automorphism exchanges the ends of an edge that lies on no cycle.** The image of the
edge joins the same two vertices, so it is the edge itself: another edge would close a cycle
with it. Since the automorphism keeps positions, the edge's two ends are then one position of
one star, and the edge links a ray to itself, which no duality allows (`not_dual_self`). A loop
lies on a cycle. -/
theorem not_exchanges_ends (α : DiagramOverIsomorphism δ δ) {e : Fin δ.graph.edgeCount}
    (he : ¬ δ.graph.OnCycle e)
    (hs : α.vertex.forward (δ.graph.source e) = δ.graph.target e)
    (ht : α.vertex.forward (δ.graph.target e) = δ.graph.source e) : False := by
  have hloop : δ.graph.source e ≠ δ.graph.target e := fun h => he (by
    unfold FiniteMultigraph.OnCycle
    rw [h]
    exact .refl _)
  have hfix : α.edge.forward e = e := by
    by_cases h : α.edge.forward e = e
    · exact h
    · refine absurd (.step (α.edge.forward e) h ?_ (.refl _)) he
      rcases α.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : α.vertex.forward (δ.graph.source e) = δ.graph.source (α.edge.forward e) :=
          congrArg RayPort.vertex h1
        have e2 : α.vertex.forward (δ.graph.target e) = δ.graph.target (α.edge.forward e) :=
          congrArg RayPort.vertex h2
        exact Or.inr ⟨ht.symm.trans e2, hs.symm.trans e1⟩
      · have e1 : α.vertex.forward (δ.graph.source e) = δ.graph.target (α.edge.forward e) :=
          congrArg RayPort.vertex h1
        have e2 : α.vertex.forward (δ.graph.target e) = δ.graph.source (α.edge.forward e) :=
          congrArg RayPort.vertex h2
        exact Or.inl ⟨ht.symm.trans e2, hs.symm.trans e1⟩
  rcases α.rayLink e with ⟨h1, -⟩ | ⟨h1, -⟩
  · have e1 : α.vertex.forward (δ.graph.source e) = δ.graph.source (α.edge.forward e) :=
      congrArg RayPort.vertex h1
    rw [hfix, hs] at e1
    exact hloop e1.symm
  · have hpos : (δ.diagram.presentation.map.edge e).left.index.val =
        (δ.diagram.presentation.map.edge e).right.index.val := by
      have k : (δ.diagram.presentation.map.edge e).left.index.val =
          (δ.diagram.presentation.map.edge (α.edge.forward e)).right.index.val :=
        congrArg RayPort.position h1
      rw [hfix] at k
      exact k
    have hidx : (δ.diagram.presentation.map.edge e).source =
        (δ.diagram.presentation.map.edge e).target := by
      rw [δ.diagram.presentation.map.preservesSource, δ.diagram.presentation.map.preservesTarget,
        α.starLabel (δ.graph.source e), hs]
    have hval : (δ.diagram.presentation.map.edge e).left.value =
        (δ.diagram.presentation.map.edge e).right.value :=
      IndexedRay.value_eq_of_position ((δ.diagram.presentation.map.edge e).left.castOcc hidx) _
        hpos
    have hd := (δ.diagram.presentation.map.edge e).dual
    rw [hval] at hd
    exact not_dual_self A _ hd

/-- **Walks of every length that never come straight back**, from a walk `x` from `x 0` to
`α (x 0)` that never comes straight back, when `α` does not send `x 1` back to `x (d - 1)`:
the walk, followed by its image under `α`, by the image of that under `α`, and so on. Where
two copies meet, the vertices before and after the meeting are `αᵏ (x (d - 1))` and
`αᵏ (α (x 1))`, which differ. -/
theorem exists_vertexWalk_of_not_turn (α : DiagramOverIsomorphism δ δ) {d : Nat} (hd : 1 ≤ d)
    {x : Nat → Fin δ.graph.vertexCount} (hw : δ.graph.VertexWalk x d)
    (hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2)) (hend : x d = α.vertex.forward (x 0))
    (hturn : x (d - 1) ≠ α.vertex.forward (x 1)) (k : Nat) :
    ∃ y : Nat → Fin δ.graph.vertexCount, δ.graph.VertexWalk y ((k + 1) * d) ∧
      (∀ i, i + 2 ≤ (k + 1) * d → y i ≠ y (i + 2)) ∧ y 0 = x 0 ∧ y 1 = x 1 := by
  induction k with
  | zero => exact ⟨x, by rw [Nat.zero_add, Nat.one_mul]; exact hw,
      by rw [Nat.zero_add, Nat.one_mul]; exact hr, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨y, hyw, hyr, hy0, hy1⟩ := ih
      have hlen : (k + 1 + 1) * d = d + (k + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      let z : Nat → Fin δ.graph.vertexCount := fun m =>
        if m ≤ d then x m else α.vertex.forward (y (m - d))
      have hlow : ∀ m, m ≤ d → z m = x m := fun m hm => ite_eq_left hm
      have hhigh : ∀ m, d ≤ m → z m = α.vertex.forward (y (m - d)) := by
        intro m hm
        by_cases hmd : m ≤ d
        · have hm' : m = d := Nat.le_antisymm hmd hm
          subst hm'
          rw [hlow _ (Nat.le_refl _), hend, Nat.sub_self, hy0]
        · exact ite_eq_right hmd
      refine ⟨z, ?_, ?_, hlow 0 (Nat.zero_le _), hlow 1 hd⟩
      · intro m hm
        rw [hlen] at hm
        by_cases hmd : m < d
        · rw [hlow m (Nat.le_of_lt hmd), hlow (m + 1) hmd]
          exact hw m hmd
        · rw [hhigh m (by omega), hhigh (m + 1) (by omega),
            show m + 1 - d = m - d + 1 by omega]
          exact α.adjacent (hyw (m - d) (by omega))
      · intro m hm
        rw [hlen] at hm
        by_cases hmd : m + 2 ≤ d
        · rw [hlow m (by omega), hlow (m + 2) hmd]
          exact hr m hmd
        · by_cases hmd' : m + 1 = d
          · rw [hlow m (by omega), hhigh (m + 2) (by omega), show m + 2 - d = 1 by omega, hy1,
              show m = d - 1 by omega]
            exact hturn
          · rw [hhigh m (by omega), hhigh (m + 2) (by omega),
              show m + 2 - d = m - d + 2 by omega]
            exact fun h => hyr (m - d) (by omega) (α.vertex.forward_injective h)

/-- **An automorphism of a diagram with no edge on a cycle fixes a vertex.** By induction on
the length of a walk `x` from `x 0` to `α (x 0)`. A walk of length `0` ends at a fixed vertex.
A walk that comes straight back somewhere shortens by two. Otherwise, if `α` sends `x 1` to
`x (d - 1)`, the walk from `x 1` to `x (d - 1)` is shorter by two, or, for `d = 1`, `α`
exchanges the ends of an edge, which `not_exchanges_ends` excludes. If not, the walk and its
images under `α` make walks of every length that never come straight back
(`exists_vertexWalk_of_not_turn`), longer than the number of vertices allows
(`FiniteMultigraph.VertexWalk.lt_vertexCount_of_not_onCycle`). This replaces the centre of
the tree in the proof of Lemma `lem:rigidity`. -/
theorem exists_fixed_of_not_onCycle (hT : ∀ e, ¬ δ.graph.OnCycle e)
    (α : DiagramOverIsomorphism δ δ) : ∃ v, α.vertex.forward v = v := by
  have main : ∀ (d : Nat) (x : Nat → Fin δ.graph.vertexCount), δ.graph.VertexWalk x d →
      x d = α.vertex.forward (x 0) → ∃ v, α.vertex.forward v = v := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x hw hend
      by_cases h0 : d = 0
      · subst h0
        exact ⟨x 0, hend.symm⟩
      by_cases hret : ∃ i, i < d - 1 ∧ x i = x (i + 2)
      · obtain ⟨i, hi, hxi⟩ := hret
        let z : Nat → Fin δ.graph.vertexCount := fun j => if j ≤ i then x j else x (j + 2)
        have hzl : ∀ j, j ≤ i → z j = x j := fun j hj => ite_eq_left hj
        have hzh : ∀ j, ¬ j ≤ i → z j = x (j + 2) := fun j hj => ite_eq_right hj
        refine ih (d - 2) (by omega) z ?_ ?_
        · intro j hj
          by_cases hji : j + 1 ≤ i
          · rw [hzl j (by omega), hzl (j + 1) hji]
            exact hw j (by omega)
          · by_cases hji' : j = i
            · subst hji'
              rw [hzl j (Nat.le_refl _), hzh (j + 1) (by omega), hxi]
              exact hw (j + 2) (by omega)
            · rw [hzh j (by omega), hzh (j + 1) (by omega), show j + 1 + 2 = j + 2 + 1 by omega]
              exact hw (j + 2) (by omega)
        · rw [hzl 0 (Nat.zero_le _)]
          by_cases hdi : d - 2 ≤ i
          · rw [hzl (d - 2) hdi, show d - 2 = i by omega, hxi, show i + 2 = d by omega]
            exact hend
          · rw [hzh (d - 2) hdi, show d - 2 + 2 = d by omega]
            exact hend
      have hr : ∀ i, i + 2 ≤ d → x i ≠ x (i + 2) := fun i hi h => hret ⟨i, by omega, h⟩
      by_cases hturn : x (d - 1) = α.vertex.forward (x 1)
      · by_cases h1 : d = 1
        · subst h1
          obtain ⟨e, he⟩ := hw 0 Nat.zero_lt_one
          have h01 : α.vertex.forward (x 0) = x 1 := hend.symm
          have h10 : α.vertex.forward (x 1) = x 0 := hturn.symm
          exfalso
          rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
          · rw [hs, ht] at h01 h10
            exact α.not_exchanges_ends (hT e) h01 h10
          · rw [hs, ht] at h01 h10
            exact α.not_exchanges_ends (hT e) h10 h01
        · refine ih (d - 2) (by omega) (fun j => x (j + 1)) (fun j hj => hw (j + 1) (by omega)) ?_
          show x (d - 2 + 1) = α.vertex.forward (x (0 + 1))
          rw [show d - 2 + 1 = d - 1 by omega]
          exact hturn
      · obtain ⟨y, hyw, hyr, -, -⟩ := α.exists_vertexWalk_of_not_turn (by omega) hw hr hend hturn
          δ.graph.vertexCount
        have hlt := hyw.lt_vertexCount_of_not_onCycle hT hyr
        have hge : δ.graph.vertexCount + 1 ≤ (δ.graph.vertexCount + 1) * d :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
  obtain ⟨n, x, hw, h0, hn⟩ := (δ.diagram.connected.2 ⟨0, δ.diagram.connected.1⟩
    (α.vertex.forward ⟨0, δ.diagram.connected.1⟩)).exists_vertexWalk
  exact main n x hw (hn.trans (congrArg α.vertex.forward h0.symm))

/-- **A ray-injective diagram with no edge on a cycle has no automorphism other than the
identity** (Lemma `lem:rigidity`): every automorphism fixes a vertex
(`exists_fixed_of_not_onCycle`), and so is the identity (`eq_refl_of_fixes`). -/
theorem eq_refl_of_not_onCycle (hi : DiagramRayInjective δ) (hT : ∀ e, ¬ δ.graph.OnCycle e)
    (α : DiagramOverIsomorphism δ δ) : α = DiagramOverIsomorphism.refl δ :=
  let ⟨_, hv⟩ := α.exists_fixed_of_not_onCycle hT
  α.eq_refl_of_fixes hi hv

end DiagramOverIsomorphism

end TranscendentalSyntax.SourceStellar
