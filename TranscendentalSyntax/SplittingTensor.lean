import TranscendentalSyntax.UniqueMatchingBridge

/-!
# The splitting lemma, and sequentialisation for all of MLL+MIX

The splitting property that #323 left open (`SplittingProperty (fun _ => True)`), so #323's
sequentialisation for all formulas, in #58's C3 programme. What is proved is about syntax: #321's
cut-free MLL+MIX calculus (`Derivation`) against the library's Danos–Regnier criterion
`ProofStructure.CorrectMIX` on #315's structures (`structureOf Γ L`). Nothing here uses the
semantics except the last section's corollaries.

**The splitting lemma** (`splittingProperty_all`): for a placement at pairwise apart addresses with
no ⅋ entry and some ⊗ entry, and a linking `L` of its leaves acyclic in #323's sense (`Acyclic`),
some ⊗ entry is a splitting tensor (`TensorSplit`). The classical statement (Danos–Regnier;
Girard's splitting tensor); the proof is neither the empire argument nor Danos's contraction but
a reduction to a graph-theoretic theorem on matchings (`UniqueMatchingBridge`, Kotzig's theorem):
- **Ports.** Each ⊗ entry at `w` has two ports, its premises `w·l` and `w·r`; a leaf's port is the
  premise of the ⊗ entry it is above, or itself for an atom entry (`portOf`). The ports' pairs
  (`tensorPorts`) are the red edges, a matching (`isMatching_tensorPorts`); the pairs of `L`, each
  end sent to its port, are the blue edges (`portLinks`), and an atom leaf has one at most
  (`pendant_portLinks`).
- **No alternating cycle** (`noAlt_portLinks`). Around an alternating cycle each ⊗ is entered at
  one premise and left at the other. Choose, for each port, the leaf of the pair of `L` the cycle
  uses there, and the switching keeping the routes to those leaves (`towards`, `kept_towards`):
  the ⅋s above a port are where a path through the port's subtree would otherwise need both
  premises. The cycle then gives a path, in the library's switched syntax forest with `L`, between
  the two premises of the first ⊗ avoiding it, against `Acyclic`. Only that one switching is used,
  so the path through a ⅋ by both premises that #323 identified never arises.
- **A red bridge splits** (`tensorSplit_of_bridge`). Kotzig's theorem gives a ⊗ entry whose two
  ports are joined only through it; with no ⅋ entry, every other entry's leaves have joined ports,
  so the entries and the pairs of `L` divide by whether their ports are joined to `w·l`. A MIX split
  is never needed: the splitting tensor exists whenever a ⊗ entry does, connected or not.
- **Parallel edges.** The port graph is a multigraph (a pair of `L` parallel to a ⊗'s ports is an
  alternating cycle of length two), and `UniqueMatchingBridge` counts it. The switched syntax forest
  is only used through paths avoiding a vertex, where #323's simple-edge `EdgeForest` suffices.
  On typed linkings at the root placement, #323's `Acyclic` and #325's multigraph `MultiAcyclic`
  coincide (`multiAcyclic_of_acyclic`), both being `CorrectMIX`
  (`ProofLikeStructure.correctMIX_iff_acyclic`, `ProofLikeStructure.correctMIX_iff_multiAcyclic`);
  `MultiForest.of_edgeForest` gives the converse of #325's `MultiForest.edgeForest` for edge lists
  with no repeated unoriented edge.

**Sequentialisation for all formulas** (`exists_derivation_of_correctMIX`): for a nonempty `⊢ Γ`
and a linking `L` of its leaves joining dual atoms with `structureOf Γ L` `CorrectMIX`, some
`d : Derivation Γ` has `d.linking` equal to `L` up to the orientation and the order of its pairs
(#323's `LinkEquiv`). With #325, `CorrectMIX` is exactly derivability on the syntax alone
(`correctMIX_iff_derivable`), no basis. `Γ ≠ []` is needed: the empty structure is `CorrectMIX`
and no derivation has an empty conclusion.

**Corollaries in the located linear semantics**, a reconstruction (#58's evidence label 6: at the
stable sites, in #292's linear base, counting classes, on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, over #302's located bases), now for all formulas:
- **soundness for every typed correct axiom-only structure**
  (`LocatedBasis.linkingVehicle_mem_of_correctMIX`): over a basis realising every atomic axiom, the
  vehicle of a `CorrectMIX` linking of dual atoms lies in `⟦⊢ Γ⟧`, by #321's soundness;
- **membership is correctness** (`LocatedBasis.linkingVehicle_mem_iff_correctMIX`) and **membership
  is derivability** (`LocatedBasis.linkingVehicle_mem_iff_derivable`), over a basis that also meets
  #307's atomic test condition (`oneRayBasis` in the calibration), with #315's bridge.

**What is not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites
from Fleury–Retoré and Danos–Regnier; Figure 24's translation (`structureOf Γ d.linking` is #315's
structure, not shown to be the figure's); every well-typed `CorrectMIX` proof structure being some
`structureOf Γ L` (the theorem is for #315's axiom-only structures); MLL without MIX
(`CorrectMLL`, connectedness); cut; ES2022 Thm 6.7 as printed.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure UniqueMatching

/-! ## Addresses above the premises of the ⊗ entries -/

theorem Ext.trans {u v x : SequentVertex} (h : Ext u v) (h' : Ext v x) : Ext u x := by
  obtain ⟨ρ, rfl⟩ := h
  obtain ⟨σ, rfl⟩ := h'
  exact ⟨ρ ++ σ, by simp⟩

/-- **An address is above at most one premise of a vertex.** -/
theorem Ext.child_eq {w x : SequentVertex} {b b' : Branch} (h : Ext (child w b) x)
    (h' : Ext (child w b') x) : b = b' := by
  obtain ⟨ρ, rfl⟩ := h
  obtain ⟨σ, e⟩ := h'
  simp only [child, List.append_assoc, List.cons_append, List.nil_append, Prod.mk.injEq,
    List.append_cancel_left_eq, List.cons.injEq, true_and] at e
  exact e.1

/-- **`x` is at or above the premise `p` of a ⊗ entry of `Θ`.** -/
def AbovePort (Θ : Placement) (x p : SequentVertex) : Prop :=
  ∃ A B w b, (Formula.tensor A B, w) ∈ Θ ∧ p = child w b ∧ Ext p x

theorem AbovePort.unique {Θ : Placement} (ha : PlacedApart Θ) {x p p' : SequentVertex}
    (h : AbovePort Θ x p) (h' : AbovePort Θ x p') : p = p' := by
  obtain ⟨A, B, w, b, hc, rfl, hx⟩ := h
  obtain ⟨A', B', w', b', hc', rfl, hx'⟩ := h'
  have := ha.eq_of_ext hc hc' hx.of_child hx'.of_child
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl⟩ := this
  rw [hx.child_eq hx']

/-- **The port of an address**: the premise of a ⊗ entry it is above, or the address itself when
there is none (the leaf of an atom entry). -/
noncomputable def portOf (Θ : Placement) (x : SequentVertex) : SequentVertex := by
  classical exact if h : ∃ p, AbovePort Θ x p then h.choose else x

theorem portOf_eq {Θ : Placement} (ha : PlacedApart Θ) {x p : SequentVertex}
    (h : AbovePort Θ x p) : portOf Θ x = p := by
  have hex : ∃ p, AbovePort Θ x p := ⟨p, h⟩
  unfold portOf
  split
  · next h' => exact AbovePort.unique ha h'.choose_spec h
  · next h' => exact absurd hex h'

theorem portOf_of_not {Θ : Placement} {x : SequentVertex} (h : ¬ ∃ p, AbovePort Θ x p) :
    portOf Θ x = x := by
  unfold portOf
  split
  · next h' => exact absurd h' h
  · rfl

/-- **The two premise ports of an entry**, if it is a ⊗. -/
def premisePorts : Formula → SequentVertex → List (SequentVertex × SequentVertex)
  | .tensor _ _, w => [(child w .left, child w .right)]
  | _, _ => []

/-- **The ports of the ⊗ entries of a placement**, a pair for each. -/
def tensorPorts (Θ : Placement) : List (SequentVertex × SequentVertex) :=
  Θ.flatMap fun c => premisePorts c.1 c.2

theorem mem_tensorPorts {Θ : Placement} {e : SequentVertex × SequentVertex} :
    e ∈ tensorPorts Θ ↔
      ∃ A B w, (Formula.tensor A B, w) ∈ Θ ∧ e = (child w .left, child w .right) := by
  simp only [tensorPorts, List.mem_flatMap]
  constructor
  · rintro ⟨⟨C, w⟩, hc, he⟩
    cases C <;> simp only [premisePorts, List.mem_singleton, List.not_mem_nil] at he
    exact ⟨_, _, w, hc, he⟩
  · rintro ⟨A, B, w, hc, rfl⟩
    exact ⟨_, hc, by simp [premisePorts]⟩

theorem mem_ends_tensorPorts {Θ : Placement} {p : SequentVertex} :
    p ∈ ends (tensorPorts Θ) ↔ ∃ A B w b, (Formula.tensor A B, w) ∈ Θ ∧ p = child w b := by
  rw [UniqueMatching.mem_ends]
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨A, B, w, hc, rfl⟩ := mem_tensorPorts.mp he
    rcases hp with rfl | rfl
    · exact ⟨A, B, w, .left, hc, rfl⟩
    · exact ⟨A, B, w, .right, hc, rfl⟩
  · rintro ⟨A, B, w, b, hc, rfl⟩
    refine ⟨_, mem_tensorPorts.mpr ⟨A, B, w, hc, rfl⟩, ?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl

theorem abovePort_of_mem_ends {Θ : Placement} {p : SequentVertex}
    (h : p ∈ ends (tensorPorts Θ)) : AbovePort Θ p p := by
  obtain ⟨A, B, w, b, hc, rfl⟩ := mem_ends_tensorPorts.mp h
  exact ⟨A, B, w, b, hc, rfl, Ext.refl _⟩

/-- **The ports of a placement at apart addresses form a matching.** -/
theorem isMatching_tensorPorts : ∀ {Θ : Placement}, PlacedApart Θ → IsMatching (tensorPorts Θ)
  | [], _ => List.nodup_nil
  | c :: Θ, h => by
      unfold IsMatching
      have e : tensorPorts (c :: Θ) = premisePorts c.1 c.2 ++ tensorPorts Θ := List.flatMap_cons
      rw [e, ends_append]
      refine List.nodup_append.mpr ⟨?_, isMatching_tensorPorts h.tail, fun x hx y hy hxy => ?_⟩
      · obtain ⟨C, w⟩ := c
        cases C <;> simp [premisePorts, ends, child]
      · have hxc : Ext c.2 x := by
          obtain ⟨C, w⟩ := c
          cases C <;> simp only [premisePorts, ends, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨[.left], rfl⟩
          · exact ⟨[.right], rfl⟩
        obtain ⟨A, B, w, b, hd, rfl⟩ := mem_ends_tensorPorts.mp hy
        subst hxy
        exact Ext.apart (h.head _ hd) hxc ⟨[b], rfl⟩

/-- **The blue edges**: the pairs of `L`, each end sent to its port. -/
noncomputable def portLinks (Θ : Placement) (L : Links) : Links :=
  L.map fun e => (portOf Θ e.1, portOf Θ e.2)

theorem countP_ends_le_one : ∀ {L : Links}, (linkEnds L).Nodup → ∀ v,
    L.countP (fun e => decide (e.1 = v ∨ e.2 = v)) ≤ 1
  | [], _, _ => by simp
  | e :: L, h, v => by
      simp only [linkEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, not_or] at h
      obtain ⟨⟨-, h₁⟩, h₂, h₃⟩ := h
      rw [List.countP_cons]
      by_cases hv : e.1 = v ∨ e.2 = v
      · have : L.countP (fun e => decide (e.1 = v ∨ e.2 = v)) = 0 := by
          refine List.countP_eq_zero.mpr fun f hf hfv => ?_
          simp only [decide_eq_true_eq] at hfv
          have hvL : v ∈ linkEnds L := List.mem_flatMap.mpr ⟨f, hf, by
            rcases hfv with rfl | rfl <;> simp⟩
          rcases hv with rfl | rfl
          · exact h₁ hvL
          · exact h₂ hvL
        simp only [Bool.decide_or] at this
        simp [this, hv]
      · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact countP_ends_le_one h₃ v

/-- **A leaf touched by no ⊗ port has one blue edge at most.** -/
theorem pendant_portLinks {Θ : Placement} {L : Links} (ha : PlacedApart Θ) (hl : LinkingAt Θ L) :
    Pendant (tensorPorts Θ) (portLinks Θ L) := by
  intro v hv
  rw [portLinks, List.countP_map]
  have hnd : (linkEnds L).Nodup := hl.nodup_iff.mpr ha.nodup_leaves
  refine Nat.le_trans (List.countP_mono_left fun e _ he => ?_) (countP_ends_le_one hnd v)
  simp only [Function.comp_apply, decide_eq_true_eq] at he ⊢
  have key : ∀ x, portOf Θ x = v → x = v := fun x hx => by
    by_cases hp : ∃ p, AbovePort Θ x p
    · obtain ⟨p, hp⟩ := hp
      rw [portOf_eq ha hp] at hx
      subst hx
      obtain ⟨A, B, w, b, hc, rfl, -⟩ := hp
      exact absurd (mem_ends_tensorPorts.mpr ⟨A, B, w, b, hc, rfl⟩) hv
    · rwa [portOf_of_not hp] at hx
  rcases he with he | he
  · exact .inl (key _ he)
  · exact .inr (key _ he)

/-! ## Routes kept by a switching -/

/-- **The premise of `A ⊗ B` (or `A ⅋ B`) on a side.** -/
def pick (A B : Formula) : Branch → Formula
  | .left => A
  | .right => B

theorem treeEdges_pick_subset (ϕ : Switching) (A B : Formula) (w : SequentVertex) (b : Branch)
    {f : SequentVertex × SequentVertex} (hf : f ∈ treeEdges ϕ (pick A B b) (child w b)) :
    f ∈ treeEdges ϕ (.tensor A B) w := by
  cases b <;> simp [treeEdges, pick] at hf ⊢ <;> simp [hf]

/-- **A leaf above a premise of a ⊗ entry** is at a route of that premise. -/
theorem leaf_route {Θ : Placement} (ha : PlacedApart Θ) {A B : Formula} {w : SequentVertex}
    (hc : (Formula.tensor A B, w) ∈ Θ) {b : Branch} {x : SequentVertex} (hx : x ∈ placedLeaves Θ)
    (he : Ext (child w b) x) :
    ∃ π ∈ routes (pick A B b), x = ((child w b).1, (child w b).2 ++ π) := by
  obtain ⟨c, hc', π, hπ, rfl⟩ := mem_placedLeaves.mp hx
  have := ha.eq_of_ext hc' hc ⟨π, rfl⟩ he.of_child
  subst this
  simp only [routes, List.mem_append, List.mem_map] at hπ
  rcases hπ with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
  · have : b = .left := he.child_eq ⟨π', by simp [child]⟩
    subst this
    exact ⟨π', hπ', by simp [child]⟩
  · have : b = .right := he.child_eq ⟨π', by simp [child]⟩
    subst this
    exact ⟨π', hπ', by simp [child]⟩

/-- **A switching that keeps a route keeps a path along it**, from the root to the leaf. -/
theorem conn_route (ϕ : Switching) : ∀ (D : Formula) (p : SequentVertex) (π : List Branch),
    π ∈ routes D → (∀ ρ b σ, π = ρ ++ b :: σ → kept ϕ (p.1, p.2 ++ ρ) = b) →
      Conn (fun x y => (x, y) ∈ treeEdges ϕ D p) p (p.1, p.2 ++ π)
  | .atom _, p, π, hπ, _ => by
      simp only [routes, List.mem_singleton] at hπ
      subst hπ
      simpa using Conn.refl p
  | .negAtom _, p, π, hπ, _ => by
      simp only [routes, List.mem_singleton] at hπ
      subst hπ
      simpa using Conn.refl p
  | .tensor A B, p, π, hπ, hk => by
      simp only [routes, List.mem_append, List.mem_map] at hπ
      rcases hπ with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · have ih := conn_route ϕ A (child p .left) π' hπ' fun ρ b σ e => by
          have := hk (.left :: ρ) b σ (by rw [e]; rfl)
          simpa [child] using this
        refine Conn.fwd (y := child p .left) (by simp [treeEdges]) ?_
        have e : ((child p .left).1, (child p .left).2 ++ π') = (p.1, p.2 ++ .left :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]
      · have ih := conn_route ϕ B (child p .right) π' hπ' fun ρ b σ e => by
          have := hk (.right :: ρ) b σ (by rw [e]; rfl)
          simpa [child] using this
        refine Conn.fwd (y := child p .right) (by simp [treeEdges]) ?_
        have e : ((child p .right).1, (child p .right).2 ++ π') = (p.1, p.2 ++ .right :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]
  | .par A B, p, π, hπ, hk => by
      simp only [routes, List.mem_append, List.mem_map] at hπ
      rcases hπ with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · have hk₀ : kept ϕ p = .left := by simpa using hk [] .left π' rfl
        have ih := conn_route ϕ A (child p .left) π' hπ' fun ρ b σ e => by
          have := hk (.left :: ρ) b σ (by rw [e]; rfl)
          simpa [child] using this
        refine Conn.fwd (y := child p .left) (by simp [treeEdges, hk₀]) ?_
        have e : ((child p .left).1, (child p .left).2 ++ π') = (p.1, p.2 ++ .left :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]
      · have hk₀ : kept ϕ p = .right := by simpa using hk [] .right π' rfl
        have ih := conn_route ϕ B (child p .right) π' hπ' fun ρ b σ e => by
          have := hk (.right :: ρ) b σ (by rw [e]; rfl)
          simpa [child] using this
        refine Conn.fwd (y := child p .right) (by simp [treeEdges, hk₀]) ?_
        have e : ((child p .right).1, (child p .right).2 ++ π') = (p.1, p.2 ++ .right :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]

/-- **The switching towards chosen leaves**: above each port `p` of a ⊗ entry, the route to the
leaf `τ p` is kept. -/
noncomputable def towards (Θ : Placement) (τ : SequentVertex → SequentVertex) : Switching := by
  classical exact fun v => decide (∃ p ∈ ends (tensorPorts Θ), Ext p v ∧ Ext (child v .right) (τ p))

theorem port_eq_of_ext {Θ : Placement} (ha : PlacedApart Θ) {p p' v : SequentVertex}
    (hp : p ∈ ends (tensorPorts Θ)) (hp' : p' ∈ ends (tensorPorts Θ)) (hv : Ext p v)
    (hv' : Ext p' v) : p = p' := by
  obtain ⟨A, B, w, b, hc, rfl⟩ := mem_ends_tensorPorts.mp hp
  obtain ⟨A', B', w', b', hc', rfl⟩ := mem_ends_tensorPorts.mp hp'
  exact AbovePort.unique ha ⟨A, B, w, b, hc, rfl, hv⟩ ⟨A', B', w', b', hc', rfl, hv'⟩

theorem kept_towards {Θ : Placement} (ha : PlacedApart Θ) {τ : SequentVertex → SequentVertex}
    {p v : SequentVertex} {b : Branch} (hp : p ∈ ends (tensorPorts Θ)) (hv : Ext p v)
    (hb : Ext (child v b) (τ p)) : kept (towards Θ τ) v = b := by
  cases b with
  | right =>
      have : towards Θ τ v = true := by
        classical
        unfold towards
        exact decide_eq_true ⟨p, hp, hv, hb⟩
      simp [kept, this]
  | left =>
      have : towards Θ τ v = false := by
        classical
        unfold towards
        refine decide_eq_false fun ⟨p', hp', hv', hb'⟩ => ?_
        have := port_eq_of_ext ha hp hp' hv hv'
        subst this
        exact absurd (hb.child_eq hb') (by simp)
      simp [kept, this]

/-! ## No alternating cycle among the ports -/

theorem abovePort_of_portOf {Θ : Placement} (ha : PlacedApart Θ) {p y : SequentVertex}
    (hp : p ∈ ends (tensorPorts Θ)) (hy : portOf Θ y = p) : AbovePort Θ y p := by
  by_cases hex : ∃ p, AbovePort Θ y p
  · obtain ⟨p', hp'⟩ := hex
    rw [portOf_eq ha hp'] at hy
    rw [← hy]
    exact hp'
  · rw [portOf_of_not hex] at hy
    subst hy
    exact absurd ⟨y, abovePort_of_mem_ends hp⟩ hex

theorem redMem_tensorPorts {Θ : Placement} {c : SequentVertex × SequentVertex}
    (h : RedMem (tensorPorts Θ) c) : ∃ A B w, (Formula.tensor A B, w) ∈ Θ ∧
      ((c.1 = child w .left ∧ c.2 = child w .right) ∨
        (c.1 = child w .right ∧ c.2 = child w .left)) := by
  rcases h with h | h
  · obtain ⟨A, B, w, hc, e⟩ := mem_tensorPorts.mp h
    exact ⟨A, B, w, hc, .inl ⟨by rw [e], by rw [e]⟩⟩
  · obtain ⟨A, B, w, hc, e⟩ := mem_tensorPorts.mp h
    simp only [Prod.swap, Prod.mk.injEq] at e
    exact ⟨A, B, w, hc, .inr ⟨e.2, e.1⟩⟩

/-- **No alternating cycle among the ports.** An alternating cycle of ports gives, for a switching
keeping the route to the leaf where each of its blue edges lands, a path between the two premises of
its first ⊗ entry `w₁` avoiding `w₁`: up to the leaves, along the pairs of `L`, through the other ⊗
entries. With the edge from `w₁` to one premise, it contradicts acyclicity. -/
theorem noAlt_portLinks {Θ : Placement} {L : Links} (ha : PlacedApart Θ) (hl : LinkingAt Θ L)
    (hc : Acyclic Θ L) : NoAlt (tensorPorts Θ) (portLinks Θ L) := by
  classical
  rintro C ⟨hP, c₁, D, rfl, hlk⟩
  have hleaf : ∀ x ∈ linkEnds L, x ∈ placedLeaves Θ := fun x hx => hl.subset hx
  obtain ⟨hSn, hSs⟩ := AltCycle.steps_nodup hP
  have hSb := steps_blue hlk
  -- a pair of `L` for each blue step
  let Wit : SequentVertex × SequentVertex → SequentVertex × SequentVertex → Prop := fun s z =>
    ((z.1, z.2) ∈ L ∨ (z.2, z.1) ∈ L) ∧ portOf Θ z.1 = s.1 ∧ portOf Θ z.2 = s.2
  have hW : ∀ s ∈ steps (c₁ :: D ++ [c₁]), ∃ z, Wit s z := fun s hs => by
    rcases hSb s hs with h | h <;> obtain ⟨e, he, hee⟩ := List.mem_map.mp h <;>
      simp only [Prod.mk.injEq] at hee
    · exact ⟨e, .inl he, hee.1, hee.2⟩
    · exact ⟨e.swap, .inr he, hee.2, hee.1⟩
  let σ : SequentVertex × SequentVertex → SequentVertex × SequentVertex := fun s =>
    if h : ∃ z, Wit s z then h.choose else s
  have hσ : ∀ s ∈ steps (c₁ :: D ++ [c₁]), Wit s (σ s) := fun s hs => by
    simp only [σ]
    split
    · next h => exact h.choose_spec
    · next h => exact absurd (hW s hs) h
  obtain ⟨τ, hτ⟩ := exists_assign σ _ hSn
  let ϕ := towards Θ τ
  -- the first ⊗ entry
  obtain ⟨A₁, B₁, w₁, hc₁, hcw₁⟩ := redMem_tensorPorts (hP.red c₁ List.mem_cons_self)
  have notw : ∀ x, (∃ A B w b, (Formula.tensor A B, w) ∈ Θ ∧ Ext (child w b) x) → x ≠ w₁ := by
    rintro x ⟨A, B, w, b, hc', hx⟩ rfl
    have := ha.eq_of_ext hc' hc₁ hx.of_child (Ext.refl _)
    simp only [Prod.mk.injEq] at this
    exact hx.ne_of_child this.2.symm
  let R : SequentVertex → SequentVertex → Prop := fun x y =>
    (x, y) ∈ L ++ placedEdges ϕ Θ ∧ x ≠ w₁ ∧ y ≠ w₁
  have hportC : ∀ v ∈ ends (c₁ :: D), v ∈ ends (tensorPorts Θ) := fun v hv =>
    ends_subset_of_redMem hP.red hv
  -- up from a port to its chosen leaf
  have route : ∀ p ∈ ends (tensorPorts Θ), ∀ y ∈ placedLeaves Θ, portOf Θ y = p → τ p = y →
      Conn R p y := by
    intro p hp y hy hpy hτy
    obtain ⟨A, B, w, b, hcw, rfl⟩ := mem_ends_tensorPorts.mp hp
    obtain ⟨_, _, _, _, _, -, hext⟩ := abovePort_of_portOf ha hp hpy
    obtain ⟨π, hπ, rfl⟩ := leaf_route ha hcw hy hext
    have hconn := conn_route ϕ (pick A B b) (child w b) π hπ fun ρ b' σ' e =>
      kept_towards ha hp ⟨ρ, rfl⟩ (by rw [hτy]; exact ⟨σ', by simp [child, e]⟩)
    refine hconn.mono fun x z hxz => ⟨List.mem_append_right _ (mem_placedEdges.mpr
      ⟨_, hcw, treeEdges_pick_subset ϕ A B w b hxz⟩), ?_, ?_⟩
    · exact notw x ⟨A, B, w, b, hcw, (ext_of_mem_treeEdges ϕ _ _ hxz).1⟩
    · exact notw z ⟨A, B, w, b, hcw, (ext_of_mem_treeEdges ϕ _ _ hxz).2⟩
  -- along a blue step
  have stepConn : ∀ s ∈ steps (c₁ :: D ++ [c₁]), Conn R s.1 s.2 := by
    intro s hs
    obtain ⟨hL, h₁, h₂⟩ := hσ s hs
    have hs₁ : s.1 ∈ ends (tensorPorts Θ) :=
      hportC _ (hSs _ (UniqueMatching.mem_ends.mpr ⟨s, hs, .inl rfl⟩))
    have hs₂ : s.2 ∈ ends (tensorPorts Θ) :=
      hportC _ (hSs _ (UniqueMatching.mem_ends.mpr ⟨s, hs, .inr rfl⟩))
    have hy₁ : (σ s).1 ∈ placedLeaves Θ := by
      rcases hL with h | h
      · exact hleaf _ (List.mem_flatMap.mpr ⟨_, h, by simp⟩)
      · exact hleaf _ (List.mem_flatMap.mpr ⟨_, h, by simp⟩)
    have hy₂ : (σ s).2 ∈ placedLeaves Θ := by
      rcases hL with h | h
      · exact hleaf _ (List.mem_flatMap.mpr ⟨_, h, by simp⟩)
      · exact hleaf _ (List.mem_flatMap.mpr ⟨_, h, by simp⟩)
    have nw : ∀ {p y}, p ∈ ends (tensorPorts Θ) → portOf Θ y = p → y ≠ w₁ := fun hp hy => by
      obtain ⟨A, B, w, b, hcw, hpe, hext⟩ := abovePort_of_portOf ha hp hy
      exact notw _ ⟨A, B, w, b, hcw, hpe ▸ hext⟩
    have hmid : Conn R (σ s).1 (σ s).2 := by
      rcases hL with h | h
      · exact .single ⟨List.mem_append_left _ h, nw hs₁ h₁, nw hs₂ h₂⟩
      · exact .single' ⟨List.mem_append_left _ h, nw hs₂ h₂, nw hs₁ h₁⟩
    exact ((route _ hs₁ _ hy₁ h₁ (hτ s hs).1).trans hmid).trans
      (route _ hs₂ _ hy₂ h₂ (hτ s hs).2).symm
  -- across the other ⊗ entries
  have tensorConn : ∀ c ∈ D, Conn R c.1 c.2 := by
    intro c hcD
    obtain ⟨A, B, w, hcw, hcc⟩ := redMem_tensorPorts (hP.red c (List.mem_cons_of_mem _ hcD))
    have hww : w ≠ w₁ := by
      rintro rfl
      have hnd := hP.nodup
      rw [ends_cons] at hnd
      have hc1 : c.1 ∈ ends D := UniqueMatching.mem_ends.mpr ⟨c, hcD, .inl rfl⟩
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hcw₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hcc with ⟨f₁, -⟩ | ⟨f₁, -⟩
      · exact hnd.1.2 (by rw [e₁, ← f₁]; exact hc1)
      · exact hnd.2.1 (by rw [e₂, ← f₁]; exact hc1)
      · exact hnd.2.1 (by rw [e₂, ← f₁]; exact hc1)
      · exact hnd.1.2 (by rw [e₁, ← f₁]; exact hc1)
    have ed : ∀ b, (w, child w b) ∈ L ++ placedEdges ϕ Θ := fun b =>
      List.mem_append_right _ (mem_placedEdges.mpr ⟨_, hcw, by cases b <;> simp [treeEdges]⟩)
    have nb : ∀ b, child w b ≠ w₁ := fun b => notw _ ⟨A, B, w, b, hcw, Ext.refl _⟩
    rcases hcc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    · exact .bwd ⟨ed .left, hww, nb .left⟩ (.single ⟨ed .right, hww, nb .right⟩)
    · exact .bwd ⟨ed .right, hww, nb .right⟩ (.single ⟨ed .left, hww, nb .left⟩)
  -- around the cycle
  have hwalk : Conn R c₁.2 c₁.1 := by
    have hlk' := hlk.with_steps.imp_mem (S := fun a d => Conn R (id a).2 (id d).1)
      fun a _ d _ h => stepConn _ h.2
    exact conn_walk (f := id) c₁ c₁ D hlk' tensorConn
  -- and the edge from `w₁` to the premise `c₁.1` closes a cycle
  have hne : c₁.2 ≠ c₁.1 := by
    have := hP.nodup
    rw [ends_cons] at this
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact fun e => this.1.1 e.symm
  have ed₁ : ∀ x, (x = c₁.1 ∨ x = c₁.2) → (w₁, x) ∈ L ++ placedEdges ϕ Θ := by
    intro x hx
    refine List.mem_append_right _ (mem_placedEdges.mpr ⟨_, hc₁, ?_⟩)
    rcases hcw₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hx with rfl | rfl <;>
      simp [treeEdges, e₁, e₂]
  have n₂ : c₁.2 ≠ w₁ := hP.red c₁ List.mem_cons_self |> fun _ => by
    rcases hcw₁ with ⟨-, e₂⟩ | ⟨-, e₂⟩ <;> rw [e₂] <;> exact notw _ ⟨A₁, B₁, w₁, _, hc₁, Ext.refl _⟩
  refine hc ϕ (w₁, c₁.1) (ed₁ _ (.inl rfl)) ?_
  refine Conn.fwd (y := c₁.2) ⟨ed₁ _ (.inr rfl), fun e => hne (congrArg Prod.snd e),
    fun e => n₂ (congrArg Prod.fst e)⟩ ?_
  exact hwalk.mono fun x y ⟨m, hx, hy⟩ =>
    ⟨m, fun e => hx (congrArg Prod.fst e), fun e => hy (congrArg Prod.fst e)⟩

/-! ## A bridge among the ports is a splitting tensor -/

/-- **The port of an entry**: the left premise of a ⊗, the address itself otherwise. -/
def entryPort (c : Formula × SequentVertex) : SequentVertex :=
  match c.1 with
  | .tensor _ _ => child c.2 .left
  | _ => c.2

/-- **A ⊗ entry whose ports are joined only through it splits.** If no path of the other ports'
pairs and of the blue edges joins `w·l` to `w·r`, the other entries and the pairs of `L` divide
by whether their ports are joined to `w·l`. -/
theorem tensorSplit_of_bridge {Θ : Placement} {L : Links} (ha : PlacedApart Θ) (hl : LinkingAt Θ L)
    (hnp : ∀ c ∈ Θ, ∀ A B, c.1 ≠ .par A B) {A B : Formula} {w : SequentVertex}
    (ht : (Formula.tensor A B, w) ∈ Θ)
    (hbr : ¬ Conn (Adj (tensorPorts Θ) (portLinks Θ L) (child w .left, child w .right))
      (child w .left) (child w .right)) : TensorSplit Θ L := by
  classical
  let E := Adj (tensorPorts Θ) (portLinks Θ L) (child w .left, child w .right)
  let T : SequentVertex → Prop := fun x => Conn E (child w .left) x
  have hperm := List.perm_cons_erase ht
  have ha' : PlacedApart ((.tensor A B, w) :: Θ.erase (.tensor A B, w)) := ha.perm hperm.symm
  have portA : ∀ x ∈ placedLeaves [(A, child w .left)], portOf Θ x = child w .left := fun x hx =>
    portOf_eq ha ⟨A, B, w, .left, ht, rfl, ext_of_mem_placedLeaves hx⟩
  have portB : ∀ x ∈ placedLeaves [(B, child w .right)], portOf Θ x = child w .right :=
    fun x hx => portOf_eq ha ⟨A, B, w, .right, ht, rfl, ext_of_mem_placedLeaves hx⟩
  have portC : ∀ c ∈ Θ.erase (.tensor A B, w), ∀ x ∈ placedLeaves [c],
      (T (portOf Θ x) ↔ T (entryPort c)) := by
    intro c hc x hx
    have hcΘ := List.mem_of_mem_erase hc
    have hxc : Ext c.2 x := ext_of_mem_placedLeaves hx
    obtain ⟨⟨C, v⟩, rfl⟩ : ∃ c', c = c' := ⟨c, rfl⟩
    cases C with
    | atom i | negAtom i =>
        have hxv : x = v := by
          obtain ⟨c', hc', π, hπ, rfl⟩ := mem_placedLeaves.mp hx
          rw [List.mem_singleton.mp hc'] at hπ ⊢
          simp only [routes, List.mem_singleton] at hπ
          subst hπ
          simp
        have hnot : ¬ ∃ p, AbovePort Θ x p := by
          rintro ⟨p, A', B', w', b, hc', rfl, hx'⟩
          have := ha.eq_of_ext hcΘ hc' hxc hx'.of_child
          simp at this
        rw [portOf_of_not hnot, hxv]
        exact Iff.rfl
    | par A' B' => exact absurd rfl (hnp _ hcΘ A' B')
    | tensor A' B' =>
        obtain ⟨c', hc', π, hπ, rfl⟩ := mem_placedLeaves.mp hx
        rw [List.mem_singleton.mp hc'] at hπ
        simp only [routes, List.mem_append, List.mem_map] at hπ
        have hvw : v ≠ w := fun e => by
          subst e
          exact Ext.apart (ha'.head _ hc) (Ext.refl _) (Ext.refl _)
        have hred : (child v .left, child v .right) ∈ tensorPorts Θ :=
          mem_tensorPorts.mpr ⟨A', B', v, hcΘ, rfl⟩
        have hE : E (child v .left) (child v .right) := .inl ⟨hred, fun e => hvw (by
          simp only [Prod.mk.injEq, child] at e
          exact Prod.ext e.1.1 (List.append_cancel_right e.1.2))⟩
        show T _ ↔ T (child v .left)
        rcases hπ with ⟨π', -, rfl⟩ | ⟨π', -, rfl⟩
        · rw [List.mem_singleton.mp hc', portOf_eq ha ⟨A', B', v, .left, hcΘ, rfl, π', by simp [child]⟩]
        · rw [List.mem_singleton.mp hc', portOf_eq ha ⟨A', B', v, .right, hcΘ, rfl, π', by simp [child]⟩]
          exact ⟨fun h => h.trans (.single' hE), fun h => h.trans (.single hE)⟩
  have hpair : ∀ f ∈ L, (T (portOf Θ f.1) ↔ T (portOf Θ f.2)) := fun f hf =>
    have hE : E (portOf Θ f.1) (portOf Θ f.2) := .inr (List.mem_map.mpr ⟨f, hf, rfl⟩)
    ⟨fun h => h.trans (.single hE), fun h => h.trans (.single' hE)⟩
  have hends : ∀ f ∈ L, f.1 ∈ placedLeaves Θ ∧ f.2 ∈ placedLeaves Θ := fun f hf =>
    ⟨hl.subset (List.mem_flatMap.mpr ⟨f, hf, by simp⟩),
      hl.subset (List.mem_flatMap.mpr ⟨f, hf, by simp⟩)⟩
  have hlv : ∀ x ∈ placedLeaves Θ, x ∈ placedLeaves [(A, child w .left)] ∨
      x ∈ placedLeaves [(B, child w .right)] ∨
        ∃ c ∈ Θ.erase (.tensor A B, w), x ∈ placedLeaves [c] := fun x hx => by
    have hx' := (placedLeaves_perm hperm).subset hx
    rw [placedLeaves_children A B w _ _ (.inr rfl)] at hx'
    simp only [List.mem_append] at hx'
    rcases hx' with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨c, hc', π, hπ, rfl⟩ := mem_placedLeaves.mp h
      exact .inr (.inr ⟨c, hc', mem_placedLeaves.mpr ⟨c, List.mem_singleton_self _, π, hπ, rfl⟩⟩)
  have sub : ∀ (c : Formula × SequentVertex) (Θ' : Placement) x, c ∈ Θ' → x ∈ placedLeaves [c] →
      x ∈ placedLeaves Θ' := fun c Θ' x hc' hx => by
    obtain ⟨d, hd, π, hπ, rfl⟩ := mem_placedLeaves.mp hx
    rw [List.mem_singleton.mp hd] at hπ ⊢
    exact mem_placedLeaves.mpr ⟨c, hc', π, hπ, rfl⟩
  let Θ₁ := (Θ.erase (.tensor A B, w)).filter fun c => decide (T (entryPort c))
  let Θ₂ := (Θ.erase (.tensor A B, w)).filter fun c => !decide (T (entryPort c))
  have side₁ : ∀ x ∈ placedLeaves Θ, T (portOf Θ x) →
      x ∈ placedLeaves ((A, child w .left) :: Θ₁) := by
    intro x hx hS
    rw [placedLeaves_cons]
    rcases hlv x hx with h | h | ⟨c, hc', h⟩
    · exact List.mem_append_left _ h
    · exact absurd (show T (child w .right) by rw [← portB x h]; exact hS) hbr
    · exact List.mem_append_right _ (sub c _ x (List.mem_filter.mpr ⟨hc',
        decide_eq_true ((portC c hc' x h).mp hS)⟩) h)
  have side₂ : ∀ x ∈ placedLeaves Θ, ¬ T (portOf Θ x) →
      x ∈ placedLeaves ((B, child w .right) :: Θ₂) := by
    intro x hx hS
    rw [placedLeaves_cons]
    rcases hlv x hx with h | h | ⟨c, hc', h⟩
    · exact absurd (show T (portOf Θ x) by rw [portA x h]; exact Conn.refl _) hS
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ (sub c _ x (List.mem_filter.mpr ⟨hc', ?_⟩) h)
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun h' => hS ((portC c hc' x h).mpr h')
  refine ⟨A, B, w, Θ₁, Θ₂, L.filter fun f => decide (T (portOf Θ f.1)),
    L.filter fun f => !decide (T (portOf Θ f.1)),
    hperm.trans ((List.filter_append_perm _ _).symm.cons _),
    (List.filter_append_perm _ _).symm, ?_, ?_⟩
  · intro f hf
    obtain ⟨hf, hS⟩ := List.mem_filter.mp hf
    have hS : T (portOf Θ f.1) := of_decide_eq_true hS
    exact ⟨side₁ _ (hends f hf).1 hS, side₁ _ (hends f hf).2 ((hpair f hf).mp hS)⟩
  · intro f hf
    obtain ⟨hf, hS⟩ := List.mem_filter.mp hf
    have hS : ¬ T (portOf Θ f.1) := by simpa using hS
    exact ⟨side₂ _ (hends f hf).1 hS, side₂ _ (hends f hf).2 (fun h => hS ((hpair f hf).mpr h))⟩

/-! ## The splitting property for all formulas -/

/-- **The splitting lemma**: every acyclic linking of dual atoms at a placement at pairwise apart
addresses, with no ⅋ entry and some ⊗ entry, has a splitting tensor (so the splitting property
holds for the class of all formulas). The ports of the ⊗ entries form a matching with no
alternating cycle (`noAlt_portLinks`); a bridge in it (`UniqueMatching.exists_bridge`) is a
splitting tensor (`tensorSplit_of_bridge`). -/
theorem splittingProperty_all : SplittingProperty fun _ => True := by
  intro Θ L _ ha hl _ hc hnp ⟨c, hcΘ, A, B, hcAB⟩
  have hc' : (Formula.tensor A B, c.2) ∈ Θ := by rw [← hcAB]; exact hcΘ
  have hne : tensorPorts Θ ≠ [] := List.ne_nil_of_mem (mem_tensorPorts.mpr ⟨A, B, c.2, hc', rfl⟩)
  obtain ⟨f, hf, hbr⟩ := exists_bridge _ (Nat.le_refl _) (isMatching_tensorPorts ha)
    (pendant_portLinks ha hl) (noAlt_portLinks ha hl hc) hne
  obtain ⟨A', B', w, hw, rfl⟩ := mem_tensorPorts.mp hf
  exact .inr (tensorSplit_of_bridge ha hl hnp hw hbr)

/-! ## Sequentialisation for all of MLL+MIX -/

/-- **Every acyclic linking of dual atoms at a nonempty placement at apart addresses is a
derivation's**, up to the orientation and the order of its pairs. -/
theorem sequentialisable_of_acyclic {Θ : Placement} {L : Links} (hne : Θ ≠ []) (ha : PlacedApart Θ)
    (hl : LinkingAt Θ L) (ht : TypedAt Θ L) (hc : Acyclic Θ L) : Sequentialisable Θ L :=
  sequentialisable_of_splitting (F := fun _ => True) (fun _ _ => ⟨fun _ => ⟨trivial, trivial⟩,
    fun _ => ⟨trivial, trivial⟩⟩) splittingProperty_all _ Θ L (Nat.le_refl _) hne
    (fun _ _ => trivial) ha hl ht hc

/-- **An acyclic linking at the root placement is a derivation's.** For a nonempty `⊢ Γ` and a
linking `L` of its leaves joining dual atoms, acyclic at the root placement, some cut-free MLL+MIX
derivation of `⊢ Γ` has the linking `L`, up to the orientation and the order of its pairs. -/
theorem exists_derivation_of_acyclic {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hc : Acyclic (rootPlacement Γ 0) L) :
    ∃ d : Derivation Γ, LinkEquiv d.linking L := by
  have hΘ := map_fst_rootPlacement Γ 0
  obtain ⟨d, hdL⟩ := sequentialisable_of_acyclic (Θ := rootPlacement Γ 0) (L := L)
    (fun h => hne (by rw [← hΘ, h]; rfl)) (rootPlacement_apart Γ 0)
    (by rw [LinkingAt, placedLeaves_rootPlacement]; exact hL)
    (fun e he =>
      let ⟨C, h₁, hC, h₂⟩ := hd e he
      ⟨C, placedVertex_of_isVertex h₁, hC, placedVertex_of_isVertex h₂⟩) hc
  obtain ⟨d', hd'⟩ := Derivation.exists_links_perm (List.Perm.refl _) d rfl hΘ
  exact ⟨d', by rw [Derivation.linking, hd']; exact hdL⟩

/-- **Sequentialisation of `CorrectMIX` linkings, for all formulas.** For a nonempty sequent `⊢ Γ`
and a linking `L` of its leaves joining dual atoms whose structure `structureOf Γ L` is the
library's `CorrectMIX`, some derivation of #321's cut-free MLL+MIX calculus has the linking `L`, up
to the orientation and the order of its pairs. -/
theorem exists_derivation_of_correctMIX {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMIX = true) :
    ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  exists_derivation_of_acyclic hne hL hd (acyclic_of_correctMIX hL hd hc)

/-- **The typed correct linkings are exactly the derivable ones, for all formulas, on the syntax
alone**: a linking of dual atoms of a nonempty `⊢ Γ` is `CorrectMIX` exactly when it is the linking
of a cut-free MLL+MIX derivation of `⊢ Γ`, up to orientation and order. No basis. -/
theorem correctMIX_iff_derivable {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  ⟨exists_derivation_of_correctMIX hne hL hd, fun ⟨d, hdL⟩ => d.correctMIX_of_linkEquiv hL hd hdL⟩

/-! ## Parallel edges do not matter here -/

/-- **Removing every copy of an edge or one copy is the same** for an edge list with no repeated
unoriented edge: there `EdgeForest` gives `MultiForest`, the converse of `MultiForest.edgeForest`. -/
theorem MultiForest.of_edgeForest {E : Links} (h : EdgeForest E)
    (hs : ∀ e ∈ E, ∀ f ∈ E.erase e, f ≠ e ∧ f ≠ e.swap) : MultiForest E := fun e he hc =>
  h e he (hc.mono fun x y hxy => ⟨List.mem_of_mem_erase hxy, (hs e he _ hxy).1,
    fun hyx => (hs e he _ hxy).2 (by rw [← hyx]; rfl)⟩)

/-- **A typed linking acyclic at the root placement is acyclic as a multigraph**: by
sequentialisation and #325's acyclicity of derivations, so `Acyclic`'s simple-edge reading loses
nothing on these structures. -/
theorem multiAcyclic_of_acyclic {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hc : Acyclic (rootPlacement Γ 0) L) :
    MultiAcyclic (rootPlacement Γ 0) L := by
  obtain ⟨d, L₀, hr, hp⟩ := exists_derivation_of_acyclic hne hL hd hc
  exact fun ϕ => ((d.multiAcyclic ϕ).reorient (hr.append (Reorient.refl _))).perm (hp.append_right _)

/-- **`CorrectMIX` is acyclicity as a multigraph at the root placement**, and the simple-edge
acyclicity of #323: for a linking of dual atoms of a nonempty `⊢ Γ`, the three agree. The
multigraph direction from `CorrectMIX` strengthens #323's `acyclic_of_correctMIX`. -/
theorem ProofLikeStructure.correctMIX_iff_multiAcyclic {Γ : List Formula} {L : Links}
    (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ MultiAcyclic (rootPlacement Γ 0) L :=
  ⟨fun h => multiAcyclic_of_acyclic hne hL hd (acyclic_of_correctMIX hL hd h),
    correctMIX_of_multiAcyclic hL hd⟩

theorem ProofLikeStructure.correctMIX_iff_acyclic {Γ : List Formula} {L : Links}
    (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ Acyclic (rootPlacement Γ 0) L :=
  ⟨acyclic_of_correctMIX hL hd,
    fun h => correctMIX_of_multiAcyclic hL hd (multiAcyclic_of_acyclic hne hL hd h)⟩

/-! ## Corollaries in the located linear semantics -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Soundness for every typed correct axiom-only structure**: over a located basis of the linear
base that realises every atomic axiom, the vehicle of a `CorrectMIX` linking of dual atoms of a
nonempty `⊢ Γ` lies in `⟦⊢ Γ⟧`, for all formulas. By sequentialisation and #321's soundness. -/
theorem linkingVehicle_mem_of_correctMIX
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) : (Ω.sequent Γ).carrier (linkingVehicle L) := by
  obtain ⟨d, hdL⟩ := exists_derivation_of_correctMIX hne hL hd hc
  obtain ⟨e⟩ := linkingVehicle_presentationEquivalent hdL
  exact (EtaStructure.carrier_congr baseUniverse_linearBase _ e).mp (Ω.vehicle_mem hax d)

/-- **Membership is correctness, for all formulas**: over a located basis of the linear base that
realises every atomic axiom and meets #307's atomic test condition, the vehicle of a linking of dual
atoms of a nonempty `⊢ Γ` lies in `⟦⊢ Γ⟧` exactly when its structure is `CorrectMIX` (#315's
bridge for one direction). -/
theorem linkingVehicle_mem_iff_correctMIX (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (Ω.sequent Γ).carrier (linkingVehicle L) ↔ (structureOf Γ L).CorrectMIX = true :=
  ⟨Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl ⟨.refl _⟩,
    Ω.linkingVehicle_mem_of_correctMIX hax hne hL hd⟩

/-- **Membership is derivability, for all formulas**, over a basis as in
`linkingVehicle_mem_iff_correctMIX`: the vehicle of a linking of dual atoms of a nonempty `⊢ Γ`
lies in `⟦⊢ Γ⟧` exactly when the linking is a cut-free MLL+MIX derivation's, up to orientation and
order. -/
theorem linkingVehicle_mem_iff_derivable (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (Ω.sequent Γ).carrier (linkingVehicle L) ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  (Ω.linkingVehicle_mem_iff_correctMIX hΩ hax hne hL hd).trans (correctMIX_iff_derivable hne hL hd)

end LocatedBasis

end TranscendentalSyntax.MLL
