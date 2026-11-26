import Experiments.LocalisedStellar.PartitionGluing
import Experiments.LocalisedStellar.Placements
import TranscendentalSyntax.CellNetPartitions

/-!
# The localised stellar model: bracketings of a placement

Bracketings of a placement, and their iterated local pars, in the localised stellar model ((V0) in
#58, C3). Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.** A *bracketing* (`Bracketing`) is a binary tree whose leaves are
formulas at sequent addresses. Its *placement* (`Bracketing.placement`) lists the leaves from left
to right, so it is nonempty (`Bracketing.placement_ne_nil`), and every nonempty placement has a
bracketing (`exists_bracketing`).
- *The iterated par* (`Bracketing.iterPar`): `⟦C⟧_w` at a leaf `(C, w)`, and at a node the local par
  of the two sides, each at its own sites (`Bracketing.sites`), which are the sites of the placement
  (`Bracketing.sites_eq_placedSites`). At a leaf it is the interpretation of the placement
  (`Bracketing.placed_leaf`, `placed_singleton`).
- *Witness partitions* (`Bracketing.wit`, `Bracketing.witDual`): `W(C)` and `W(C^⊥)` at a leaf, the
  fusions and the unions of the two sides at a node, as the witness partitions of a par and of its
  dual. The dual ones are in the family of the placement, the unions of witness partitions of the
  duals of its formulas (`dualWitFamily_of_witDual`).
- *The formula of the shape* (`Bracketing.formula`): the leaf's formula, and a `⅋` at each node. It
  is relocated onto the bracketing in `LocalisedStellar.BracketingRelocation`.
- *Signs* (`Bracketing.LeafSigns`): the signs of an apart placement have the leaf signs of the
  leaves (`Bracketing.leafSigns_placedSign`).

Nothing here is about the orthogonality of the iterated par, or about its equality with the
interpretation of the placement beyond a leaf: that is `LocalisedStellar.BlockDecomposition`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 8 [H1]: the local par and the interpretation of formulas.
- Item 9: the n-ary interpretation of placements.
The other items are not used.

**Changes from the research proofs.** The statements are those of the probes, under the same names,
and `exists_bracketing` and `dualWitFamily_of_witDual` are from later probes. In proofs,
`Bracketing.sites_nonempty` and `Bracketing.sites_apart` go through the placement. The facts on
placements of the probe's module are in `LocalisedStellar.Placements` (`placedApart_append_left` and
the like) or in the main library (`placedSites_append`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

Statements of the research probes `Probe/Bracketing.lean`, `Probe/BlockTrees.lean` (its families)
and `Probe/BlockAssociativity.lean` (its `exists_bracketing`), of branch
`research/c3-v0-formula-associativity`, unchanged; #58 issuecomment-7129265830.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part Wit DualWitFamily)

/-! ## Bracketings, their placements and their iterated pars -/

section Bracketings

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

/-- **The iterated par of a bracketing**: `⟦C⟧_w` at a leaf `(C, w)`, and at a node the local par of
the two sides, each at its own sites. -/
def iterPar : Bracketing → PreBehaviour signature
  | leaf C w => interp C w
  | node l r => par l.sites r.sites l.iterPar r.iterPar

/-- **The witness partitions of a bracketing**: `W(C)` at a leaf, the fusions of the two sides at a
node. -/
def wit : Bracketing → Part → Prop
  | leaf C w => Wit C w
  | node l r => FuseFamily l.wit r.wit

/-- **Its dual witness partitions**: `W(C^⊥)` at a leaf, the unions of the two sides at a node. -/
def witDual : Bracketing → Part → Prop
  | leaf C w => Wit C.dual w
  | node l r => UnionFamily l.witDual r.witDual

/-- **The formula of the bracketing's shape**: the leaf's formula, and a `⅋` at each node. -/
def formula : Bracketing → Formula
  | leaf C _ => C
  | node l r => .par l.formula r.formula

/-- **A sign map has the leaf signs of every leaf of the bracketing.** -/
def LeafSigns (σ : StableSite → Bool) : Bracketing → Prop
  | leaf C w => HasLeafSigns σ C w
  | node l r => l.LeafSigns σ ∧ r.LeafSigns σ

/-- **The placement of a bracketing is nonempty.** -/
theorem placement_ne_nil : ∀ b : Bracketing, b.placement ≠ []
  | leaf _ _ => List.cons_ne_nil _ _
  | node l _ => fun h => l.placement_ne_nil (List.append_eq_nil_iff.mp h).1

end Bracketing

/-- **Every nonempty placement has a bracketing**: its right-nested one. -/
theorem exists_bracketing : ∀ {Θ : Placement}, Θ ≠ [] → ∃ b : Bracketing, b.placement = Θ
  | [], h => absurd rfl h
  | [(C, w)], _ => ⟨.leaf C w, rfl⟩
  | (C, w) :: c' :: Θ, _ => by
      obtain ⟨b, hb⟩ := exists_bracketing (Θ := c' :: Θ) (List.cons_ne_nil _ _)
      exact ⟨.node (.leaf C w) b, by
        show [(C, w)] ++ b.placement = _
        rw [hb]
        rfl⟩

end Bracketings

/-! ## Sites -/

section Sites

/-- **The sites of a bracketing are the sites of its placement.** -/
theorem Bracketing.sites_eq_placedSites : ∀ b : Bracketing, b.sites = placedSites b.placement
  | .leaf C w => (placedSites_singleton C w).symm
  | .node l r => by
      show sitesUnion l.sites r.sites = placedSites (l.placement ++ r.placement)
      rw [placedSites_append, l.sites_eq_placedSites, r.sites_eq_placedSites]

/-- **A bracketing has a site.** -/
theorem Bracketing.sites_nonempty (b : Bracketing) : ∃ ℓ, b.sites ℓ := by
  rw [b.sites_eq_placedSites]
  exact exists_placedSites_of_ne_nil b.placement_ne_nil

/-- **The two sides of a node of an apart bracketing have apart sites.** -/
theorem Bracketing.sites_apart {l r : Bracketing}
    (h : PlacedApart (Bracketing.node l r).placement) : Apart l.sites r.sites := by
  rw [l.sites_eq_placedSites, r.sites_eq_placedSites]
  exact placedSites_append_apart h

end Sites

/-! ## The interpretation of a bracketing's placement -/

section Placed

/-- **The interpretation of the placement, at the bracketing's sites.** -/
theorem Bracketing.placed_eq_neg (b : Bracketing) :
    placed b.placement = neg b.sites (placedTests b.placement) := by
  rw [b.sites_eq_placedSites]
  rfl

/-- **At a leaf, the interpretation of the placement is the iterated par.** -/
theorem Bracketing.placed_leaf (C : Formula) (w : SequentVertex) :
    placed (Bracketing.leaf C w).placement = (Bracketing.leaf C w).iterPar :=
  placed_singleton C w

end Placed

/-! ## Signs -/

section Signs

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

/-! ## The dual witness partitions are in the placement's family -/

section Families

/-- **Members of the families of two placements make one of their append.** -/
theorem dualWitFamily_union : ∀ (Θ₁ Θ₂ : Placement) {W₁ W₂ : Part}, DualWitFamily Θ₁ W₁ →
    DualWitFamily Θ₂ W₂ → DualWitFamily (Θ₁ ++ Θ₂) (SitePartition.union W₁ W₂)
  | [], _, _, _, h₁, h₂ => by
      change _ = SitePartition.empty at h₁
      subst h₁
      rwa [SitePartition.empty_union]
  | (C, w) :: Θ₁, Θ₂, _, _, ⟨W, R, hW, hR, e⟩, h₂ => by
      subst e
      exact ⟨W, SitePartition.union R _, hW, dualWitFamily_union Θ₁ Θ₂ hR h₂,
        SitePartition.union_assoc W R _⟩

/-- **A dual witness partition of a bracketing is in its placement's family of dual witness
partitions.** -/
theorem dualWitFamily_of_witDual : ∀ (b : Bracketing) {W : Part}, b.witDual W →
    DualWitFamily b.placement W
  | .leaf _ _, W, h => ⟨W, SitePartition.empty, h, rfl, (SitePartition.union_empty W).symm⟩
  | .node l r, _, ⟨_, _, h₁, h₂, e⟩ => by
      subst e
      exact dualWitFamily_union l.placement r.placement (dualWitFamily_of_witDual l h₁)
        (dualWitFamily_of_witDual r h₂)

end Families

end TranscendentalSyntax.MLL.LocalisedStellar
