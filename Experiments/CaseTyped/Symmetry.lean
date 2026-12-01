import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the symmetry of `P_sh`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `pshSymm` of
`CaseTyped.Targets`: swapping the member and the test keeps the verdict of `P_sh`, at every location
(plan issuecomment-7284732686, §1.1, B15: "Swapping sides keeps it symmetric"; VH report l. 255:
"Splits are per side. So 𝒰_c is a property of the pair (member, test), not of the union. ⊥_c stays
symmetric"). The re-review of #477 (issuecomment-7290506708, §2) asks for it before any use of the
transported sequent convention.

**What it proves.**
- `ClassCount.transfer`: a class count carries over along maps both ways that keep the predicate,
  when one map reflects the relation and the other carries it across. It is generic in what is
  counted; its one consumer is the swap below.
- `LinkDiagram.relabel`: a diagram of `X` is one of `X'` along a relabelling of the stars that keeps
  each star. It has the same graph, ports and equations, so it is correct exactly when the diagram
  is (`LinkDiagram.relabel_correct`), and saturated when the diagram is and the relabelling has a
  left inverse that keeps the stars (`LinkDiagram.relabel_saturated`).
- *The swap of sides.* Star `k` of `M ⊎ T` is star `swapIdx k` of `T ⊎ M` (`pairUnion_swapIdx`,
  `rayRef_pairUnion_swapIdx`), where `swapIdx` exchanges `2i` and `2i + 1`. Each side keeps its
  alternatives (`altIn_swapIdx`), and every star changes side (`sideOf_swapIdx`). So skeleton keys
  and vertex labels carry over with their side flipped and their star index swapped (`SkelKey.swap`,
  `VertexLabel.swap`; `skelOf_swapIdx`, `vertexLabelOf_swapIdx`), partners are kept
  (`partnerC_swapIdx`), and edge-end labels are unchanged (`endLabelOf_swapIdx`).
- `H3c.swap` and `PairUniverseCore.swap`: H3_c and the pair's universe hold on the swapped pair.
- `swapDiagram`: the diagrams of `M ⊎ T` as diagrams of `T ⊎ M`. A correct saturated diagram stays
  correct and saturated (`swapDiagram_correctSaturated`), and shadow isomorphisms carry over both
  ways (`ShadowIso.ofSwap`, `ShadowIso.swapLeft`), so the shadow classes number the same
  (`shadowClassCount_swap`).
- `psh_swap` and `pshSymm_holds`: `P_sh` is symmetric, at every location.

**What it does not identify.** `testsOf` and `membersOf` keep their codomains: the symmetry of
`P_sh` makes a test's verdict against a member the member's against the test, but a set of members
is a set of tests only once its members have no internal links (`CaseTyped.Roles`).

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Bundles`,
`CaseTyped.Diagrams` and `CaseTyped.Shadows`, unchanged. `DualC`'s symmetry is not used: a swap
keeps the two rays of each link in their order.

**Ledger** (plan §4). Scope: base. Generated here: `pshSymm_holds` (G0.roles, given S0.psh and
S0.universe). Support: the lemmas above, on diagrams and shadows (S0.psh), the skeleton and H3_c
(S0.H3c) and the pair's universe (S0.universe). Supplied here: nothing. No proof uses the axiom of
choice.

**Imports.** `CaseTyped.Targets`, for the statement; through it the regime's definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Class counts along a correspondence -/

/-- **A class count carries over along a correspondence** (support; ledger S0.psh): maps `F` and `G`
both ways that keep the predicate, with `F` reflecting the relation and carrying `r (G b) a` to
`s b (F a)`. A bijection `F` with inverse `G` that keeps the relation both ways is one; the swap of
sides is one whose two maps are inverse only up to shadow isomorphism. -/
theorem ClassCount.transfer {α β : Type} {P : α → Prop} {Q : β → Prop} {r : α → α → Prop}
    {s : β → β → Prop} (F : α → β) (G : β → α) (hF : ∀ a, P a → Q (F a))
    (hG : ∀ b, Q b → P (G b)) (hs : ∀ a a', s (F a) (F a') → r a a')
    (hr : ∀ b a, r (G b) a → s b (F a)) {n : Nat} (h : ClassCount P r n) : ClassCount Q s n := by
  obtain ⟨rep, hP, hinj, hcov⟩ := h
  refine ⟨fun i => F (rep i), fun i => hF _ (hP i), fun i j hij => hinj i j (hs _ _ hij),
    fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := hcov (G b) (hG b hb)
  exact ⟨i, hr b _ hi⟩

/-! ## Diagrams along a relabelling of the stars -/

section Relabel

variable {X X' : RawConstellation signature} {R : LinkRelation}

/-- **A ray of `X` at star `k`, as a ray of `X'` at star `k'`** (support; ledger S0.psh), when the
two stars are one: the same star and the same position. -/
def relabelRay {k k' : Nat} (h : X' k' = X k) (r : IndexedRay X k) : IndexedRay X' k' where
  count := r.count
  star := r.star
  found := h.trans r.found
  index := r.index

/-- **A link of `X` along a relabelling `f` of its stars** (support; ledger S0.psh), when `f` keeps
each star: the same two rays, at the images of their stars. -/
def LinkEdge.relabel (f : Nat → Nat) (hf : ∀ k, X' (f k) = X k) (d : LinkEdge X R) :
    LinkEdge X' R where
  source := f d.source
  target := f d.target
  left := relabelRay (hf _) d.left
  right := relabelRay (hf _) d.right
  link := d.link

/-- **A diagram of `X` along a relabelling `f` of its stars** (support; ledger S0.psh), when `f`
keeps each star: the same graph, each vertex at the image of its star, and each edge the image link.
Its ports and their positions are the diagram's. -/
def LinkDiagram.relabel (f : Nat → Nat) (hf : ∀ k, X' (f k) = X k) (δ : LinkDiagram X R) :
    LinkDiagram X' R where
  graph := δ.graph
  map :=
    { vertex := fun v => f (δ.map.vertex v)
      vertexDefined := fun v => by
        show (X' (f (δ.map.vertex v))).isSome = true
        rw [hf]
        exact δ.map.vertexDefined v
      edge := fun e => (δ.map.edge e).relabel f hf
      preservesSource := fun e => congrArg f (δ.map.preservesSource e)
      preservesTarget := fun e => congrArg f (δ.map.preservesTarget e) }
  connected := δ.connected
  rayInjective := δ.rayInjective

/-- **A relabelled diagram has the diagram's ports** (support; ledger S0.psh). -/
theorem LinkDiagram.relabel_endPort (f : Nat → Nat) (hf : ∀ k, X' (f k) = X k)
    (δ : LinkDiagram X R) (e : Fin δ.graph.edgeCount) (b : Bool) :
    (δ.relabel f hf).map.endPort e b = δ.map.endPort e b := by
  cases b <;> rfl

/-- **A relabelled diagram is correct exactly when the diagram is** (support; ledger S0.psh): it has
the same equations. -/
theorem LinkDiagram.relabel_correct (f : Nat → Nat) (hf : ∀ k, X' (f k) = X k)
    (δ : LinkDiagram X R) : (δ.relabel f hf).Correct ↔ δ.Correct :=
  Iff.rfl

/-- **A relabelled saturated diagram is saturated** (support; ledger S0.psh), when the relabelling
has a left inverse `g` that keeps each star: a link of `X'` at a port of the relabelled diagram is
the image of a link of `X` at the same port. -/
theorem LinkDiagram.relabel_saturated (f g : Nat → Nat) (hf : ∀ k, X' (f k) = X k)
    (hg : ∀ k, X (g k) = X' k) (hgf : ∀ k, g (f k) = k) {δ : LinkDiagram X R}
    (h : δ.Saturated) : (δ.relabel f hf).Saturated := by
  rintro p ⟨out, d, hv, hpos⟩
  have hcond : ∀ a b : Nat, cond out (g a) (g b) = g (cond out a b) := by
    intro a b
    cases out <;> rfl
  have hv' : cond out (d.relabel g hg).source (d.relabel g hg).target = δ.map.vertex p.vertex := by
    show cond out (g d.source) (g d.target) = δ.map.vertex p.vertex
    rw [hcond, hv]
    exact hgf _
  obtain ⟨e, b, he⟩ := h p ⟨out, d.relabel g hg, hv', hpos⟩
  exact ⟨e, b, (LinkDiagram.relabel_endPort f hf δ e b).trans he⟩

end Relabel

/-! ## The swap of sides -/

/-- **The index in `T ⊎ M` of star `k` of `M ⊎ T`** (support; ledger S0.psh): the member's stars
are at even indices and the test's at odd ones, so the swap exchanges `2i` and `2i + 1`. -/
def swapIdx (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

/-- **The swap changes the parity** (support; ledger S0.psh). -/
theorem swapIdx_mod_two (k : Nat) : swapIdx k % 2 + k % 2 = 1 := by
  unfold swapIdx
  split <;> omega

/-- **The swap keeps the index within a side** (support; ledger S0.psh). -/
theorem swapIdx_div_two (k : Nat) : swapIdx k / 2 = k / 2 := by
  unfold swapIdx
  split <;> omega

/-- **The swap is an involution** (support; ledger S0.psh). -/
theorem swapIdx_swapIdx (k : Nat) : swapIdx (swapIdx k) = k := by
  have h₁ := swapIdx_mod_two k
  have h₂ := swapIdx_div_two k
  have h₃ := swapIdx_mod_two (swapIdx k)
  have h₄ := swapIdx_div_two (swapIdx k)
  omega

/-- **Star `k` of `M ⊎ T` is star `swapIdx k` of `T ⊎ M`** (support; ledger S0.psh). -/
theorem pairUnion_swapIdx (M T : RawConstellation signature) (k : Nat) :
    pairUnion T M (swapIdx k) = pairUnion M T k := by
  show (if swapIdx k % 2 = 0 then T (swapIdx k / 2) else M (swapIdx k / 2)) =
    if k % 2 = 0 then M (k / 2) else T (k / 2)
  rw [swapIdx_div_two]
  have h := swapIdx_mod_two k
  by_cases hk : k % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left hk]
  · rw [ite_eq_left (by omega), ite_eq_right hk]

/-- **The rays of star `k` of `M ⊎ T` are those of star `swapIdx k` of `T ⊎ M`** (support; ledger
S0.psh). -/
theorem rayRef_pairUnion_swapIdx (M T : RawConstellation signature) (k p : Nat) :
    (pairUnion T M).rayRef (swapIdx k) p = (pairUnion M T).rayRef k p := by
  unfold RawConstellation.rayRef
  rw [pairUnion_swapIdx]

/-- **A swap keeps each side's alternatives** (support; ledger S0.H3c): splits are per side. -/
theorem altIn_swapIdx {L : Location S} {M T : RawConstellation signature} {k : Nat}
    {d : StableSite} : AltIn L T M (swapIdx k) d ↔ AltIn L M T k d := by
  unfold AltIn
  rw [swapIdx_div_two]
  have h := swapIdx_mod_two k
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact .inr ⟨by omega, h₂⟩
    · exact .inl ⟨by omega, h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact .inr ⟨by omega, h₂⟩
    · exact .inl ⟨by omega, h₂⟩

/-- **A swap flips the side of every star** (support; ledger S0.H3c). -/
theorem sideOf_swapIdx (k : Nat) : sideOf (swapIdx k) = !sideOf k := by
  unfold sideOf
  have h := swapIdx_mod_two k
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk, show swapIdx k % 2 = 1 by omega]
    rfl
  · rw [hk, show swapIdx k % 2 = 0 by omega]
    rfl

/-- **A vertex label, with its side flipped and its star index swapped** (support; ledger S0.psh).
-/
def VertexLabel.swap : VertexLabel → VertexLabel
  | .alt side d => .alt (!side) d
  | .star k => .star (swapIdx k)

/-- **Swapping a vertex label twice gives it back** (support; ledger S0.psh). -/
theorem VertexLabel.swap_swap : ∀ lab : VertexLabel, lab.swap.swap = lab
  | .alt side d => by
      show VertexLabel.alt (!!side) d = _
      rw [Bool.not_not]
  | .star k => by
      show VertexLabel.star (swapIdx (swapIdx k)) = _
      rw [swapIdx_swapIdx]

/-- **A swapped vertex label is a label exactly when it is that label swapped** (support; ledger
S0.psh). -/
theorem VertexLabel.swap_eq_iff {lab lab' : VertexLabel} : lab.swap = lab' ↔ lab = lab'.swap := by
  constructor
  · rintro rfl
    rw [VertexLabel.swap_swap]
  · rintro rfl
    rw [VertexLabel.swap_swap]

/-- **A swap keeps the vertex labels, up to `VertexLabel.swap`** (support; ledger S0.psh): star
`swapIdx k` of `T ⊎ M` is an alternative of the split `(!side, d)` exactly when star `k` of `M ⊎ T`
is one of `(side, d)`, and otherwise each is labelled by itself. -/
theorem vertexLabelOf_swapIdx {L : Location S} {M T : RawConstellation signature} {k : Nat}
    {lab : VertexLabel} :
    VertexLabelOf L T M (swapIdx k) lab.swap ↔ VertexLabelOf L M T k lab := by
  unfold VertexLabelOf
  rw [sideOf_swapIdx]
  constructor
  · rintro (⟨d, hd, he⟩ | ⟨hn, he⟩)
    · refine .inl ⟨d, altIn_swapIdx.mp hd, (VertexLabel.swap_eq_iff.mp he).trans ?_⟩
      show VertexLabel.alt (!!sideOf k) d = _
      rw [Bool.not_not]
    · refine .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, altIn_swapIdx.mpr hd⟩,
        (VertexLabel.swap_eq_iff.mp he).trans ?_⟩
      show VertexLabel.star (swapIdx (swapIdx k)) = _
      rw [swapIdx_swapIdx]
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩)
    · exact .inl ⟨d, altIn_swapIdx.mpr hd, rfl⟩
    · exact .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, altIn_swapIdx.mp hd⟩, rfl⟩

/-- **A swap keeps the edge-end labels** (support; ledger S0.psh): a ray of an alternative keeps its
bundle `(site, sign)`, and any other ray its position. -/
theorem endLabelOf_swapIdx {L : Location S} {M T : RawConstellation signature} {k p : Nat}
    {lab : EndLabel} : EndLabelOf L T M (swapIdx k) p lab ↔ EndLabelOf L M T k p lab := by
  unfold EndLabelOf
  simp only [altIn_swapIdx, rayRef_pairUnion_swapIdx]

/-- **A skeleton key, with its side flipped and its star index swapped** (support; ledger S0.H3c).
-/
def SkelKey.swap : SkelKey → SkelKey
  | .bundle side d ℓ b => .bundle (!side) d ℓ b
  | .ray k p => .ray (swapIdx k) p

/-- **Swapping a skeleton key twice gives it back** (support; ledger S0.H3c). -/
theorem SkelKey.swap_swap : ∀ K : SkelKey, K.swap.swap = K
  | .bundle side d ℓ b => by
      show SkelKey.bundle (!!side) d ℓ b = _
      rw [Bool.not_not]
  | .ray k p => by
      show SkelKey.ray (swapIdx (swapIdx k)) p = _
      rw [swapIdx_swapIdx]

/-- **A swapped skeleton key is a key exactly when it is that key swapped** (support; ledger
S0.H3c). -/
theorem SkelKey.swap_eq_iff {K K' : SkelKey} : K.swap = K' ↔ K = K'.swap := by
  constructor
  · rintro rfl
    rw [SkelKey.swap_swap]
  · rintro rfl
    rw [SkelKey.swap_swap]

/-- **A swap keeps the skeleton, up to `SkelKey.swap`** (support; ledger S0.H3c): a ray of an
alternative keeps its bundle with the side flipped, and any other ray is itself, at the swapped
index. -/
theorem skelOf_swapIdx {L : Location S} {M T : RawConstellation signature} {k p : Nat}
    {K : SkelKey} : SkelOf L T M (swapIdx k) p K.swap ↔ SkelOf L M T k p K := by
  unfold SkelOf
  rw [sideOf_swapIdx, rayRef_pairUnion_swapIdx]
  constructor
  · rintro (⟨d, hd, b, ℓ, u, hr, he⟩ | ⟨hn, he⟩)
    · refine .inl ⟨d, altIn_swapIdx.mp hd, b, ℓ, u, hr, (SkelKey.swap_eq_iff.mp he).trans ?_⟩
      show SkelKey.bundle (!!sideOf k) d ℓ b = _
      rw [Bool.not_not]
    · refine .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, altIn_swapIdx.mpr hd⟩,
        (SkelKey.swap_eq_iff.mp he).trans ?_⟩
      show SkelKey.ray (swapIdx (swapIdx k)) p = _
      rw [swapIdx_swapIdx]
  · rintro (⟨d, hd, b, ℓ, u, hr, rfl⟩ | ⟨hn, rfl⟩)
    · exact .inl ⟨d, altIn_swapIdx.mpr hd, b, ℓ, u, hr, rfl⟩
    · exact .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, altIn_swapIdx.mp hd⟩, rfl⟩

/-- **A swap keeps the partners** (support; ledger S0.H3c): each link keeps its two rays, in their
order. -/
theorem partnerC_swapIdx {L : Location S} {M T : RawConstellation signature} {k p j q : Nat} :
    PartnerC L (pairUnion T M) (swapIdx k) p (swapIdx j) q ↔
      PartnerC L (pairUnion M T) k p j q := by
  unfold PartnerC
  simp only [rayRef_pairUnion_swapIdx]

/-- **H3_c holds on the swapped pair** (support; ledger S0.H3c): the two sides' splits exchange, and
the skeleton clause and the clause of one partner per star carry over through `skelOf_swapIdx` and
`partnerC_swapIdx`. -/
theorem H3c.swap {L : Location S} {M T : RawConstellation signature} (h : H3c L M T) :
    H3c L T M where
  splitsMember := h.splitsTest
  splitsTest := h.splitsMember
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    have e := congrArg SkelKey.swap (h.skeleton (swapIdx k) p (swapIdx k') p' (swapIdx j) q
      (swapIdx j') q' K.swap K₁.swap K₂.swap (skelOf_swapIdx.mpr hk) (skelOf_swapIdx.mpr hk')
      (partnerC_swapIdx.mpr hp) (partnerC_swapIdx.mpr hp') (skelOf_swapIdx.mpr hj)
      (skelOf_swapIdx.mpr hj'))
    rwa [SkelKey.swap_swap, SkelKey.swap_swap] at e
  oneRayPerStar k p j q q' hp hp' :=
    h.oneRayPerStar (swapIdx k) p (swapIdx j) q q' (partnerC_swapIdx.mpr hp)
      (partnerC_swapIdx.mpr hp')

/-- **The swapped pair is in the universe, without its finiteness clause** (support; ledger
S0.universe). -/
theorem PairUniverseCore.swap {L : Location S} {M T : RawConstellation signature}
    (h : PairUniverseCore L M T) : PairUniverseCore L T M :=
  ⟨h.test, h.member, h.h3c.swap⟩

/-! ## Diagrams and their shadows, swapped -/

section Swap

variable {L : Location S} {M T : RawConstellation signature}

/-- **A diagram of `M ⊎ T` as a diagram of `T ⊎ M`** (support; ledger S0.psh): each vertex at the
swapped index of its star. -/
def swapDiagram (δ : PairDiagram L M T) : PairDiagram L T M :=
  δ.relabel swapIdx (pairUnion_swapIdx M T)

/-- **A swapped correct saturated diagram is correct and saturated** (support; ledger S0.psh). -/
theorem swapDiagram_correctSaturated {δ : PairDiagram L M T} (h : δ.CorrectSaturated) :
    (swapDiagram δ).CorrectSaturated :=
  ⟨h.1, LinkDiagram.relabel_saturated swapIdx swapIdx (pairUnion_swapIdx M T)
    (pairUnion_swapIdx T M) swapIdx_swapIdx h.2⟩

/-- **The vertex labels of a swapped diagram** (support; ledger S0.psh): its vertex `v` has the
label `lab.swap` exactly when `v` has the label `lab` in the diagram. -/
theorem vertexLabelOf_swapDiagram (δ : PairDiagram L M T) (v : Fin δ.graph.vertexCount)
    (lab : VertexLabel) :
    VertexLabelOf L T M ((swapDiagram δ).map.vertex v) lab.swap ↔
      VertexLabelOf L M T (δ.map.vertex v) lab :=
  vertexLabelOf_swapIdx

/-- **The edge-end labels of a swapped diagram are the diagram's** (support; ledger S0.psh). -/
theorem endLabelOf_swapDiagram (δ : PairDiagram L M T) (v : Fin δ.graph.vertexCount) (p : Nat)
    (lab : EndLabel) :
    EndLabelOf L T M ((swapDiagram δ).map.vertex v) p lab ↔
      EndLabelOf L M T (δ.map.vertex v) p lab :=
  endLabelOf_swapIdx

/-- **A shadow isomorphism of two swapped diagrams is one of the diagrams** (support; ledger
S0.psh): the same bijections, with the vertex labels swapped back. -/
def ShadowIso.ofSwap {a a' : PairDiagram L M T}
    (i : ShadowIso L T M (swapDiagram a) (swapDiagram a')) : ShadowIso L M T a a' where
  vertex := i.vertex
  edge := i.edge
  vertexLabel v lab := (vertexLabelOf_swapDiagram a v lab).symm.trans
    ((i.vertexLabel v lab.swap).trans (vertexLabelOf_swapDiagram a' (i.vertex.forward v) lab))
  edgeEnds e := by
    obtain ⟨c, hc⟩ := i.edgeEnds e
    exact ⟨c, fun b => ⟨(hc b).1, fun lab => (endLabelOf_swapDiagram a _ _ lab).symm.trans
      (((hc b).2 lab).trans (endLabelOf_swapDiagram a' _ _ lab))⟩⟩

/-- **A shadow isomorphism from a swapped diagram is one to the other diagram swapped** (support;
ledger S0.psh): the same bijections, with the vertex labels swapped. -/
def ShadowIso.swapLeft {b : PairDiagram L T M} {a : PairDiagram L M T}
    (i : ShadowIso L M T (swapDiagram b) a) : ShadowIso L T M b (swapDiagram a) where
  vertex := i.vertex
  edge := i.edge
  vertexLabel v lab := by
    have h := (vertexLabelOf_swapDiagram b v lab).symm.trans ((i.vertexLabel v lab.swap).trans
      (vertexLabelOf_swapDiagram a (i.vertex.forward v) lab.swap).symm)
    rwa [VertexLabel.swap_swap] at h
  edgeEnds e := by
    obtain ⟨c, hc⟩ := i.edgeEnds e
    exact ⟨c, fun b' => ⟨(hc b').1, fun lab => (endLabelOf_swapDiagram b _ _ lab).symm.trans
      (((hc b').2 lab).trans (endLabelOf_swapDiagram a _ _ lab).symm)⟩⟩

/-- **A swapped pair has as many shadow classes** (support; ledger S0.psh): `ClassCount.transfer`
along `swapDiagram`, both ways. -/
theorem shadowClassCount_swap {n : Nat} (h : ShadowClassCount L M T n) :
    ShadowClassCount L T M n :=
  ClassCount.transfer swapDiagram swapDiagram (fun _ hδ => swapDiagram_correctSaturated hδ)
    (fun _ hδ => swapDiagram_correctSaturated hδ) (fun _ _ ⟨i⟩ => ⟨i.ofSwap⟩)
    (fun _ _ ⟨i⟩ => ⟨i.swapLeft⟩) h

/-- **`P_sh` holds on the swapped pair** (support; ledger S0.psh): the pair's universe, its
finiteness clause and its one shadow class carry over. -/
theorem psh_swap (h : PSh L M T) : PSh L T M :=
  ⟨⟨h.1.core.swap, h.1.finite.imp fun _ => shadowClassCount_swap⟩, shadowClassCount_swap h.2⟩

end Swap

/-- **`P_sh` is symmetric, proved** (generated; ledger G0.roles, given S0.psh and S0.universe):
`pshSymm`. Swapping the member and the test keeps the verdict, at every location (plan §1.1, B15;
VH report l. 255). -/
theorem pshSymm_holds : pshSymm := fun _ _ _ _ => ⟨psh_swap, psh_swap⟩

end TranscendentalSyntax.MLL.CaseTyped
