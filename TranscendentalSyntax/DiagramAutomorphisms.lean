import TranscendentalSyntax.CyclicCovers

/-!
# Automorphisms of diagrams (draft)
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Walks through sequences of vertices -/

namespace FiniteMultigraph

variable {g : FiniteMultigraph}

/-- Two vertices are **adjacent** when an edge joins them, either way round. -/
def Adjacent (g : FiniteMultigraph) (u v : Fin g.vertexCount) : Prop :=
  ∃ e, (u = g.source e ∧ v = g.target e) ∨ (u = g.target e ∧ v = g.source e)

/-- **The walk of length `n` through `x 0, x 1, …, x n`**: each vertex is adjacent to the next.
The values of `x` beyond `n` are not read. -/
def VertexWalk (g : FiniteMultigraph) (x : Nat → Fin g.vertexCount) (n : Nat) : Prop :=
  ∀ i, i < n → g.Adjacent (x i) (x (i + 1))

/-- **A walk passes through a sequence of vertices.** -/
theorem Walk.exists_vertexWalk {u v : Fin g.vertexCount} (p : g.Walk u v) :
    ∃ (n : Nat) (x : Nat → Fin g.vertexCount), g.VertexWalk x n ∧ x 0 = u ∧ x n = v := by
  induction p with
  | refl v => exact ⟨0, fun _ => v, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  | @step e u v w adjacent _ ih =>
      obtain ⟨n, x, hx, h0, hn⟩ := ih
      refine ⟨n + 1, fun | 0 => u | i + 1 => x i, fun i hi => ?_, rfl, hn⟩
      cases i with
      | zero =>
          show g.Adjacent u (x 0)
          rw [h0]
          exact ⟨e, adjacent⟩
      | succ i => exact hx i (by omega)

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

/-! ## The identity -/

/-- **A bijection of a type onto itself that fixes every element is the identity**: its
inverse fixes every element too. -/
theorem IndexBijection.eq_identity {α : Type} (f : IndexBijection α α) (h : ∀ x, f.forward x = x) :
    f = IndexBijection.identity α := by
  cases f with
  | mk forward backward leftInv rightInv =>
      have hf : forward = id := funext h
      subst hf
      have hb : backward = id := funext leftInv
      subst hb
      rfl

namespace DiagramOverIsomorphism

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **An isomorphism that fixes every vertex and every edge is the identity.** -/
theorem eq_refl {δ : DiagramOver Ψ A} (α : DiagramOverIsomorphism δ δ)
    (hv : ∀ v, α.vertex.forward v = v) (he : ∀ e, α.edge.forward e = e) :
    α = DiagramOverIsomorphism.refl δ := by
  cases α with
  | mk vertex edge starLabel rayLink =>
      have h1 : vertex = IndexBijection.identity _ := vertex.eq_identity hv
      have h2 : edge = IndexBijection.identity _ := edge.eq_identity he
      subst h1
      subst h2
      rfl

/-- **An isomorphism keeps adjacency**: it sends the ends of an edge to the ends of its
image, up to reversal. -/
theorem adjacent {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    {u v : Fin δ.graph.vertexCount} (huv : δ.graph.Adjacent u v) :
    ε.graph.Adjacent (h.vertex.forward u) (h.vertex.forward v) := by
  obtain ⟨e, he⟩ := huv
  refine ⟨h.edge.forward e, ?_⟩
  rcases h.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e1, (congrArg h.vertex.forward a2).trans e2⟩
    · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e2, (congrArg h.vertex.forward a2).trans e1⟩
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e1, (congrArg h.vertex.forward a2).trans e2⟩
    · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e2, (congrArg h.vertex.forward a2).trans e1⟩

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

end DiagramOverIsomorphism

end TranscendentalSyntax.SourceStellar
