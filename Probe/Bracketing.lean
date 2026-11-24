import Experiments.LocalisedStellar.Interpretation
import TranscendentalSyntax.LocatedOneClassOrientation
import Probe.RelocParGluing

/-!
# Probe (blocks, #58 C3): bracketings of a placement and their iterated pars

Research probe for #58 (C3), the block decomposition. A bracketing is a binary tree whose leaves
are formulas at sequent addresses (`Bracketing`); its placement lists the leaves from left to right
(`Bracketing.placement`), so it is never empty (`Bracketing.placement_ne_nil`), and a bracketing
of a placement `Θ` is one whose placement is `Θ` (`BracketingOf`).

- **The iterated par `Par_b`** (`Bracketing.iterPar`): `⟦C⟧_w` at a leaf `(C, w)`, and at a node
  the local par of the two sides, each at its own site set (`Bracketing.sites`).
- **Its sites are the placement's sites** (`Bracketing.sites_eq_placedSites`); for an apart
  placement the two sides of every node are apart (`Bracketing.sites_apart`).
- **One formula**: the interpretation of a placement of one formula is the formula's
  interpretation (`placed_singleton`), so `placed` and `Par_b` agree on a leaf
  (`Bracketing.placed_leaf`).
- **Witness partitions** (`Bracketing.wit`, `Bracketing.witDual`): `W(C)` and `W(C^⊥)` at a leaf,
  the fusions and the unions of the two sides at a node, as in `PartitionOrthogonality`'s `Wit`.
- **Signs** (`Bracketing.LeafSigns`): a sign map with the leaf signs of every leaf; the
  placement's own signs are one when the placement is apart (`Bracketing.leafSigns_placedSign`),
  and they split along the bracketing (`placedSign_append`).
- **The formula of the shape** (`Bracketing.formula`): the formula whose subformula tree is the
  bracketing, with a par at each node, used to relocate the formula-level results onto the block.

Nothing here is about orthogonality beyond `placed_singleton`: the identification of `placed Θ`
with `Par_b` for longer placements is the block decomposition, not stated here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

open SourceStellar
open SitePartition (Part Wit)
open SitePartition.RelocPar (FuseFamily UnionFamily)

/-- **A bracketing**: a binary tree whose leaves are formulas at sequent addresses. -/
inductive Bracketing where
  | leaf (C : Formula) (w : SequentVertex)
  | node (l r : Bracketing)

namespace Bracketing

/-- **The placement of a bracketing**: its leaves, from left to right. -/
def placement : Bracketing → Placement
  | leaf C w => [(C, w)]
  | node l r => l.placement ++ r.placement

/-- **The sites of a bracketing**: the leaf sites of its formulas at their addresses. -/
def sites : Bracketing → StableSite → Prop
  | leaf C w => formulaSites C w
  | node l r => sitesUnion l.sites r.sites

/-- **The iterated par `Par_b`**: `⟦C⟧_w` at a leaf, and at a node the local par of the two
sides, each at its own sites. -/
def iterPar : Bracketing → PreBehaviour signature
  | leaf C w => interp C w
  | node l r => par l.sites r.sites l.iterPar r.iterPar

/-- **The witness partitions of a bracketing**: `W(C)` at a leaf, the fusions of the two sides at
a node. -/
def wit : Bracketing → Part → Prop
  | leaf C w => Wit C w
  | node l r => FuseFamily l.wit r.wit

/-- **Its dual witness partitions**: `W(C^⊥)` at a leaf, the unions of the two sides at a node. -/
def witDual : Bracketing → Part → Prop
  | leaf C w => Wit C.dual w
  | node l r => UnionFamily l.witDual r.witDual

/-- **The formula of the bracketing's shape**: the leaf's formula, a par at each node. -/
def formula : Bracketing → Formula
  | leaf C _ => C
  | node l r => .par l.formula r.formula

/-- **A sign map with the leaf signs of every leaf.** -/
def LeafSigns (σ : StableSite → Bool) : Bracketing → Prop
  | leaf C w => HasLeafSigns σ C w
  | node l r => l.LeafSigns σ ∧ r.LeafSigns σ

theorem iterPar_leaf (C : Formula) (w : SequentVertex) : (leaf C w).iterPar = interp C w := rfl

theorem iterPar_node (l r : Bracketing) :
    (node l r).iterPar = par l.sites r.sites l.iterPar r.iterPar := rfl

theorem placement_leaf (C : Formula) (w : SequentVertex) : (leaf C w).placement = [(C, w)] := rfl

theorem placement_node (l r : Bracketing) :
    (node l r).placement = l.placement ++ r.placement := rfl

/-- **A bracketing's placement is never empty.** -/
theorem placement_ne_nil : ∀ b : Bracketing, b.placement ≠ []
  | leaf _ _ => List.cons_ne_nil _ _
  | node l _ => fun h => l.placement_ne_nil (by
      have h' : l.placement ++ _ = [] := h
      exact (List.append_eq_nil_iff.mp h').1)

end Bracketing

/-- **A bracketing of the placement `Θ`.** -/
abbrev BracketingOf (Θ : Placement) : Type := {b : Bracketing // b.placement = Θ}

/-! ## Sites -/

section Sites

/-- **The sites of a placement of one formula are the formula's sites.** -/
theorem placedSites_singleton (C : Formula) (w : SequentVertex) :
    placedSites [(C, w)] = formulaSites C w :=
  funext fun _ => propext
    ⟨fun ⟨c, hc, h⟩ => by
      rw [List.mem_singleton] at hc
      subst hc
      exact h,
    fun h => ⟨(C, w), List.mem_singleton_self _, h⟩⟩

/-- **The sites of a placement split along an append.** -/
theorem placedSites_append (Θ₁ Θ₂ : Placement) :
    placedSites (Θ₁ ++ Θ₂) = sitesUnion (placedSites Θ₁) (placedSites Θ₂) :=
  funext fun _ => propext
    ⟨fun ⟨c, hc, h⟩ => (List.mem_append.mp hc).elim (fun hc => .inl ⟨c, hc, h⟩)
        (fun hc => .inr ⟨c, hc, h⟩),
      fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩)
        (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩)⟩

/-- **The sites of a bracketing are the sites of its placement.** -/
theorem Bracketing.sites_eq_placedSites : ∀ b : Bracketing, b.sites = placedSites b.placement
  | .leaf C w => (placedSites_singleton C w).symm
  | .node l r => by
      show sitesUnion l.sites r.sites = placedSites (l.placement ++ r.placement)
      rw [placedSites_append, l.sites_eq_placedSites, r.sites_eq_placedSites]

/-- **A site of a bracketing is below the address of one of its leaves.** -/
theorem Bracketing.exists_below {b : Bracketing} {ℓ : StableSite} (h : b.sites ℓ) :
    ∃ c ∈ b.placement, Below c.2 ℓ := by
  rw [b.sites_eq_placedSites] at h
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, formulaSites_below _ _ h⟩

/-- **A bracketing has a site.** -/
theorem Bracketing.sites_nonempty : ∀ b : Bracketing, ∃ ℓ, b.sites ℓ
  | .leaf C w => SitePartition.formulaSites_nonempty C w
  | .node l _ => let ⟨ℓ, h⟩ := l.sites_nonempty; ⟨ℓ, .inl h⟩

theorem placedApart_append_left {Θ₁ Θ₂ : Placement} (h : PlacedApart (Θ₁ ++ Θ₂)) :
    PlacedApart Θ₁ :=
  (List.pairwise_append.mp h).1

theorem placedApart_append_right {Θ₁ Θ₂ : Placement} (h : PlacedApart (Θ₁ ++ Θ₂)) :
    PlacedApart Θ₂ :=
  (List.pairwise_append.mp h).2.1

theorem placedApart_append_across {Θ₁ Θ₂ : Placement} (h : PlacedApart (Θ₁ ++ Θ₂)) :
    ∀ c ∈ Θ₁, ∀ d ∈ Θ₂, Apart (Below c.2) (Below d.2) :=
  (List.pairwise_append.mp h).2.2

/-- **The two sides of a node of an apart bracketing have apart sites.** -/
theorem Bracketing.sites_apart {l r : Bracketing} (h : PlacedApart (Bracketing.node l r).placement) :
    Apart l.sites r.sites := fun ℓ h₁ h₂ => by
  obtain ⟨c, hc, b₁⟩ := Bracketing.exists_below h₁
  obtain ⟨d, hd, b₂⟩ := Bracketing.exists_below h₂
  exact placedApart_append_across h c hc d hd ℓ b₁ b₂

/-- **The members of `Par_b` lie in the universe at its sites.** -/
theorem Bracketing.iterPar_sub : ∀ b : Bracketing, ∀ Φ, b.iterPar Φ → Universe b.sites Φ
  | .leaf C w => interp_sub C w
  | .node _ _ => fun _ h => h.1

end Sites

/-! ## One formula -/

section Singleton

/-- **The interpretation of a placement of one formula is the formula's interpretation**: its
tests are those of the formula, each with `∅` added, which changes no orthogonality, and
`⟦C⟧^⊥⊥ = ⟦C⟧`. -/
theorem placed_singleton (C : Formula) (w : SequentVertex) : placed [(C, w)] = interp C w := by
  have key : neg (formulaSites C w) (placedTests [(C, w)]) = neg (formulaSites C w) (tests C w) := by
    funext Φ
    apply propext
    constructor
    · rintro ⟨hU, h⟩
      refine ⟨hU, fun t ht => ?_⟩
      exact (h _ ⟨t, _, ht, rfl, rfl⟩).of_equiv
        ((RawConstellation.disjointUnion_empty_right t).disjointUnion
          (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h
    · rintro ⟨hU, h⟩
      refine ⟨hU, ?_⟩
      rintro _ ⟨t, _, ht, rfl, rfl⟩
      exact (h t ht).of_equiv
        ((RawConstellation.disjointUnion_empty_right t).symm.disjointUnion
          (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h
  unfold placed
  rw [placedSites_singleton, key]
  exact neg_neg_interp C w

/-- **On a leaf, `placed` and `Par_b` agree.** -/
theorem Bracketing.placed_leaf (C : Formula) (w : SequentVertex) :
    placed (Bracketing.leaf C w).placement = (Bracketing.leaf C w).iterPar :=
  placed_singleton C w

end Singleton

/-! ## Signs -/

section Signs

/-- **The signs of a placement split along an append.** -/
theorem placedSign_append (Θ₁ Θ₂ : Placement) (ℓ : StableSite) :
    placedSign (Θ₁ ++ Θ₂) ℓ = (placedSign Θ₁ ℓ && placedSign Θ₂ ℓ) := by
  induction Θ₁ with
  | nil => simp [placedSign]
  | cons c Θ ih =>
      obtain ⟨C, w⟩ := c
      show (leafSign C w ℓ && placedSign (Θ ++ Θ₂) ℓ) = ((leafSign C w ℓ && placedSign Θ ℓ) && _)
      rw [ih, Bool.and_assoc]

/-- **A sign map with the leaf signs of each entry of the placement has them along the
bracketing.** -/
theorem Bracketing.leafSigns_of_mem {σ : StableSite → Bool} :
    ∀ b : Bracketing, (∀ c ∈ b.placement, HasLeafSigns σ c.1 c.2) → b.LeafSigns σ
  | .leaf C w, h => h (C, w) (List.mem_singleton_self _)
  | .node l r, h => ⟨l.leafSigns_of_mem fun c hc => h c (List.mem_append_left _ hc),
      r.leafSigns_of_mem fun c hc => h c (List.mem_append_right _ hc)⟩

/-- **The placement's signs have the leaf signs**, for an apart placement. -/
theorem Bracketing.leafSigns_placedSign (b : Bracketing) (h : PlacedApart b.placement) :
    b.LeafSigns (placedSign b.placement) :=
  b.leafSigns_of_mem fun c hc =>
    hasLeafSigns_of_agree _ c.1 c.2 fun _ hℓ => placedSign_eq_leafSign h hc hℓ

end Signs

end TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts
