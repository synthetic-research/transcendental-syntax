import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.ExecutionIdempotence

/-!
# Executing a union with no link across it

ES2022 Notation 2.10 writes `Ψ₁ ⊎ Ψ₂` for the union of two constellations, which
#174 presents by interleaving their indices: `Ψ₁`'s star at `i` is at `2i`, and
`Ψ₂`'s at `2i + 1`. When no ray of one is dual to a ray of the other for the
selection `S` (`RawConstellation.NoLinkAcross`), executing the union executes each
side:
- **Relabelling.** A diagram over `R` moves along an index map `g` to one over
  `R'`, where `R'` has at `g i` the star `R` has at each label `i`
  (`PresentedDiagram.relabel`). The graph, rays, positions and underlying equations
  stay: it is a map that keeps the ports (`PresentedDiagram.relabelMap`, a
  `PresentedDiagram.PortMap`), so ray-injectivity, correctness, the ports that edges
  use, the available and free ports and the free rays are those of the original, by
  the lemmas on port maps in `ExecutionConstellation` (for the free rays,
  `PresentedDiagram.relabelMap_freeRayTerm`, moved here from
  `StagedExecutionExpansion` by #58 record 7540818610). Isomorphic diagrams relabel to
  isomorphic ones (`DiagramOverIsomorphism.relabel`), relabelling back gives the
  original up to isomorphism (`relabelBackIsomorphism`), and a class keeps its entry
  (`rayInjectiveExecution_relabel`).
- **One side.** With no link across, a dependency edge of the union joins two
  indices of the same parity (`NoLinkAcross.parity`), so a diagram over the union,
  being connected, lies on one side (`PresentedDiagram.label_parity`). Diagrams
  move from `Ψ₁` at even labels and from `Ψ₂` at odd ones (`PresentedDiagram.inl`,
  `inr`), and back (`toLeft`, `toRight`). A port is linkable in the union exactly
  when it is in its side (`inl_linkable_iff`, `inr_linkable_iff`), so saturation is
  the same, by #185's criterion (`inl_saturated_iff`, `inr_saturated_iff`).
- **Classes.** The correct saturated classes over the union are those over its two
  sides (`RayInjectiveCorrectSaturatedDiagram.unionBijection`, through `inl`, `inr`
  and `split`), with the same entries (`rayInjectiveExecution_inl`, `_inr`,
  `_split`). So the execution of the union is an equivalent presentation of the
  union of the executions, multiplicities included
  (`rayInjectiveExecutionRaw_disjointUnion`), and, when `Ψ₂` has no link at all,
  of `Ex_S(Ψ₁) ⊎ Ψ₂` (`rayInjectiveExecutionRaw_disjointUnion_unlinked`, with
  #179).

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), under
`hMGU`. The main result (`rayInjectiveExecutionRaw_disjointUnion`) is ES2022 Lemma 3.14
(independence of connected components) for two blocks with no link across, each a union
of components. ES2022 states it as a union of sets, `Ex_A(Φ) = ⋃ Ex_A(Φ_i)`; thesis
§62.17 states it with `⊎`, keeping multiplicities, as here. Its case where `Ψ₂` has no
link at all, so that every star of `Ψ₂` is isolated, is thesis §62.18 (independence of
isolated stars), for all those stars at once
(`rayInjectiveExecutionRaw_disjointUnion_unlinked`). The relabelling of diagrams is
implementation mathematics. #135's gate 5 uses the result where Lemma 3.17 with
`Φ′ ≠ ∅` executes a union.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Relabelling diagrams -/

section Relabel

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- A ray of `R`'s star at `i`, as a ray of `R'`'s star at `j`, where the two stars
are the same. -/
def IndexedRay.relabel {i j : Nat} (r : IndexedRay R i) (h : R' j = R i) : IndexedRay R' j where
  count := r.count
  star := r.star
  found := h.trans r.found
  index := r.index

/-- A dependency edge of `R` moved along `g`, where `R'` has `R`'s stars at its ends. -/
def DependencyEdge.relabel (g : Nat → Nat) (d : DependencyEdge R S)
    (hs : R' (g d.source) = R d.source) (ht : R' (g d.target) = R d.target) :
    DependencyEdge R' S where
  source := g d.source
  target := g d.target
  left := d.left.relabel hs
  right := d.right.relabel ht
  dual := d.dual

/-- The **port map that relabels** a diagram over `R` along `g` into `R'`, where `R'` has at
`g i` the star that `R` has at each label `i` of the diagram: each ray stays, at its
position. -/
def PresentedDiagram.relabelMap (δ : PresentedDiagram R S) (g : Nat → Nat)
    (hg : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v)) :
    δ.PortMap R' S where
  map :=
    { vertex := fun v => g (δ.presentation.map.vertex v)
      vertexDefined := fun v => by
        unfold Occurs
        rw [hg v]
        exact δ.presentation.map.vertexDefined v
      edge := fun e => (δ.presentation.map.edge e).relabel g
        (by rw [δ.presentation.map.preservesSource e]; exact hg _)
        (by rw [δ.presentation.map.preservesTarget e]; exact hg _)
      preservesSource := fun e => congrArg g (δ.presentation.map.preservesSource e)
      preservesTarget := fun e => congrArg g (δ.presentation.map.preservesTarget e) }
  shape v := congrArg (Option.map Sigma.fst) (hg v).symm
  left_index _ := rfl
  right_index _ := rfl

/-- A diagram over `R` **relabelled along `g`** into one over `R'`, by `relabelMap`: the
same graph, rays and positions. -/
def PresentedDiagram.relabel (δ : PresentedDiagram R S) (g : Nat → Nat)
    (hg : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v)) :
    PresentedDiagram R' S :=
  (δ.relabelMap g hg).diagram

/-- **Isomorphic diagrams relabel to isomorphic diagrams**, by the same bijections. -/
def DiagramOverIsomorphism.relabel {δ ε : PresentedDiagram R S}
    (h : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε)) (g : Nat → Nat)
    (hδ : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v))
    (hε : ∀ v, R' (g (ε.presentation.map.vertex v)) = R (ε.presentation.map.vertex v)) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.relabel g hδ))
      (presentedDiagramOver (ε.relabel g hε)) :=
  (δ.relabelMap g hδ).isomorphism h (ε.relabelMap g hε) fun v => congrArg g (h.starLabel v)

/-- **Relabelling back**, along a left inverse of `g` on the labels, gives a diagram
isomorphic to the original. -/
def PresentedDiagram.relabelBackIsomorphism (δ : PresentedDiagram R S) (g g' : Nat → Nat)
    (hg : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v))
    (hg' : ∀ v, R (g' (g (δ.presentation.map.vertex v))) = R' (g (δ.presentation.map.vertex v)))
    (hgg : ∀ v, g' (g (δ.presentation.map.vertex v)) = δ.presentation.map.vertex v) :
    DiagramOverIsomorphism (presentedDiagramOver ((δ.relabel g hg).relabel g' hg'))
      (presentedDiagramOver δ) :=
  (δ.relabelMap g hg).backIsomorphism ((δ.relabel g hg).relabelMap g' hg') hgg

end Relabel

/-- **A relabelled diagram has the same ray at each free port**
(`PresentedDiagram.relabel`): relabelling keeps the stars, the rays and their
positions. -/
theorem PresentedDiagram.relabelMap_freeRayTerm {R R' : RawConstellation σ}
    {S : Bool → Nat → Prop} (δ : PresentedDiagram R S) (g : Nat → Nat)
    (hg : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (hp' : FreePort (presentedDiagramOver (δ.relabelMap g hg).diagram) p) :
    (presentedDiagramOver (δ.relabelMap g hg).diagram).freeRayTerm ⟨p, hp'⟩ =
      (presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩ :=
  (δ.relabelMap g hg).freeRayTerm p hp hp' fun r hr => ⟨r.relabel (hg p.vertex), hr, rfl⟩

/-! ## The two sides of a union -/

namespace RawConstellation

variable (Ψ₁ Ψ₂ : RawConstellation σ)

/-- At an even index, the union has its first constellation's star. -/
theorem disjointUnion_of_even {k : Nat} (h : k % 2 = 0) : Ψ₁.disjointUnion Ψ₂ k = Ψ₁ (k / 2) := by
  simp [disjointUnion, h]

/-- At an odd index, its second constellation's. -/
theorem disjointUnion_of_odd {k : Nat} (h : k % 2 = 1) : Ψ₁.disjointUnion Ψ₂ k = Ψ₂ (k / 2) := by
  have h' : ¬ k % 2 = 0 := by omega
  simp [disjointUnion, h']

variable {Ψ₁ Ψ₂}

/-- **No link across** `Ψ₁` and `Ψ₂` for `S`: no ray of either is dual to a ray of the
other, in either order. -/
def NoLinkAcross (Ψ₁ Ψ₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ {i j : Nat} (r : IndexedRay Ψ₁ i) (s : IndexedRay Ψ₂ j),
    ¬ Dual S r.value s.value ∧ ¬ Dual S s.value r.value

/-- **With no link across, a dependency edge of the union stays on one side**: its
ends are at indices of the same parity. -/
theorem NoLinkAcross.parity {S : Bool → Nat → Prop} (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : DependencyEdge (Ψ₁.disjointUnion Ψ₂) S) : d.source % 2 = d.target % 2 := by
  rcases Nat.mod_two_eq_zero_or_one d.source with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one d.target with ht | ht
  · omega
  · exact absurd d.dual (h (d.left.relabel (disjointUnion_of_even Ψ₁ Ψ₂ hs).symm)
      (d.right.relabel (disjointUnion_of_odd Ψ₁ Ψ₂ ht).symm)).1
  · exact absurd d.dual (h (d.right.relabel (disjointUnion_of_even Ψ₁ Ψ₂ ht).symm)
      (d.left.relabel (disjointUnion_of_odd Ψ₁ Ψ₂ hs).symm)).2
  · omega

end RawConstellation

section Sides

variable {Ψ₁ Ψ₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A diagram over a union with no link across lies on one side**: all its labels
have the same parity, since its edges keep the parity and it is connected. -/
theorem PresentedDiagram.label_parity (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S) (u v : Fin D.presentation.graph.vertexCount) :
    D.presentation.map.vertex u % 2 = D.presentation.map.vertex v % 2 := by
  induction D.connected.2 u v with
  | refl => rfl
  | step e adjacent _ ih =>
      have hp := h.parity (D.presentation.map.edge e)
      rw [D.presentation.map.preservesSource, D.presentation.map.preservesTarget] at hp
      rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.trans ih
      · exact hp.symm.trans ih

variable (Ψ₂) in
/-- A diagram over `Ψ₁`, as one over `Ψ₁ ⊎ Ψ₂`: each label `i` becomes `2i`. -/
def PresentedDiagram.inl (D : PresentedDiagram Ψ₁ S) : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S :=
  D.relabel (fun i => 2 * i) fun _ => RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _

variable (Ψ₁) in
/-- A diagram over `Ψ₂`, as one over `Ψ₁ ⊎ Ψ₂`: each label `i` becomes `2i + 1`. -/
def PresentedDiagram.inr (D : PresentedDiagram Ψ₂ S) : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S :=
  D.relabel (fun i => 2 * i + 1) fun _ => RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _

/-- A diagram over `Ψ₁ ⊎ Ψ₂` with even labels, as one over `Ψ₁`. -/
def PresentedDiagram.toLeft (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (h : ∀ v, D.presentation.map.vertex v % 2 = 0) : PresentedDiagram Ψ₁ S :=
  D.relabel (fun k => k / 2) fun v => (RawConstellation.disjointUnion_of_even Ψ₁ Ψ₂ (h v)).symm

/-- A diagram over `Ψ₁ ⊎ Ψ₂` with odd labels, as one over `Ψ₂`. -/
def PresentedDiagram.toRight (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (h : ∀ v, D.presentation.map.vertex v % 2 = 1) : PresentedDiagram Ψ₂ S :=
  D.relabel (fun k => k / 2) fun v => (RawConstellation.disjointUnion_of_odd Ψ₁ Ψ₂ (h v)).symm

/-- **A port of a diagram over `Ψ₁` is linkable in the union exactly when it is in
`Ψ₁`**, with no link across: a dependency edge of the union at an even index has
both its ends at even indices. -/
theorem PresentedDiagram.inl_linkable_iff (h : Ψ₁.NoLinkAcross Ψ₂ S) (D : PresentedDiagram Ψ₁ S)
    (p : RayPort D.presentation.graph) :
    (presentedDiagramOver (D.inl Ψ₂)).Linkable p ↔ (presentedDiagramOver D).Linkable p := by
  constructor
  · rintro ⟨out, d, hd, hk⟩
    have hpar := h.parity d
    have hs : d.source % 2 = 0 ∧ d.target % 2 = 0 := by
      cases out
      · change d.target = 2 * D.presentation.map.vertex p.vertex at hd
        omega
      · change d.source = 2 * D.presentation.map.vertex p.vertex at hd
        omega
    refine ⟨out, d.relabel (fun k => k / 2) (RawConstellation.disjointUnion_of_even Ψ₁ Ψ₂ hs.1).symm
      (RawConstellation.disjointUnion_of_even Ψ₁ Ψ₂ hs.2).symm, ?_, hk⟩
    cases out
    · change d.target = 2 * D.presentation.map.vertex p.vertex at hd
      change d.target / 2 = D.presentation.map.vertex p.vertex
      omega
    · change d.source = 2 * D.presentation.map.vertex p.vertex at hd
      change d.source / 2 = D.presentation.map.vertex p.vertex
      omega
  · rintro ⟨out, d, hd, hk⟩
    refine ⟨out, d.relabel (fun i => 2 * i) (RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _)
      (RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _), ?_, hk⟩
    cases out
    · change d.target = D.presentation.map.vertex p.vertex at hd
      change 2 * d.target = 2 * D.presentation.map.vertex p.vertex
      rw [hd]
    · change d.source = D.presentation.map.vertex p.vertex at hd
      change 2 * d.source = 2 * D.presentation.map.vertex p.vertex
      rw [hd]

/-- **And the same for `Ψ₂`**, at odd indices. -/
theorem PresentedDiagram.inr_linkable_iff (h : Ψ₁.NoLinkAcross Ψ₂ S) (D : PresentedDiagram Ψ₂ S)
    (p : RayPort D.presentation.graph) :
    (presentedDiagramOver (D.inr Ψ₁)).Linkable p ↔ (presentedDiagramOver D).Linkable p := by
  constructor
  · rintro ⟨out, d, hd, hk⟩
    have hpar := h.parity d
    have hs : d.source % 2 = 1 ∧ d.target % 2 = 1 := by
      cases out
      · change d.target = 2 * D.presentation.map.vertex p.vertex + 1 at hd
        omega
      · change d.source = 2 * D.presentation.map.vertex p.vertex + 1 at hd
        omega
    refine ⟨out, d.relabel (fun k => k / 2) (RawConstellation.disjointUnion_of_odd Ψ₁ Ψ₂ hs.1).symm
      (RawConstellation.disjointUnion_of_odd Ψ₁ Ψ₂ hs.2).symm, ?_, hk⟩
    cases out
    · change d.target = 2 * D.presentation.map.vertex p.vertex + 1 at hd
      change d.target / 2 = D.presentation.map.vertex p.vertex
      omega
    · change d.source = 2 * D.presentation.map.vertex p.vertex + 1 at hd
      change d.source / 2 = D.presentation.map.vertex p.vertex
      omega
  · rintro ⟨out, d, hd, hk⟩
    refine ⟨out, d.relabel (fun i => 2 * i + 1) (RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _)
      (RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _), ?_, hk⟩
    cases out
    · change d.target = D.presentation.map.vertex p.vertex at hd
      change 2 * d.target + 1 = 2 * D.presentation.map.vertex p.vertex + 1
      rw [hd]
    · change d.source = D.presentation.map.vertex p.vertex at hd
      change 2 * d.source + 1 = 2 * D.presentation.map.vertex p.vertex + 1
      rw [hd]

/-- Saturation depends only on the class. -/
private theorem saturated_congr {R : RawConstellation σ} {δ ε : DiagramOver (quotientOfRaw R) S}
    (h : sourceDiagramOf δ = sourceDiagramOf ε) (hi : DiagramRayInjective δ)
    (hi' : DiagramRayInjective ε) :
    RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram (quotientOfRaw R) S) ↔
      RayInjectiveSaturated
        (⟨sourceDiagramOf ε, hi'⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  rw [show (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram (quotientOfRaw R) S) =
    ⟨sourceDiagramOf ε, hi'⟩ from Subtype.ext h]

/-- **A diagram over `Ψ₁` is saturated in the union exactly when it is in `Ψ₁`**,
with no link across (#185's criterion). -/
theorem PresentedDiagram.inl_saturated_iff (h : Ψ₁.NoLinkAcross Ψ₂ S) (D : PresentedDiagram Ψ₁ S)
    (hi : DiagramRayInjective (presentedDiagramOver D)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (D.inl Ψ₂)), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S) ↔
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Ψ₁) S) :=
  (D.relabelMap _ _).saturated_iff hi fun p _ => D.inl_linkable_iff h p

/-- **And over `Ψ₂`.** -/
theorem PresentedDiagram.inr_saturated_iff (h : Ψ₁.NoLinkAcross Ψ₂ S) (D : PresentedDiagram Ψ₂ S)
    (hi : DiagramRayInjective (presentedDiagramOver D)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (D.inr Ψ₁)), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S) ↔
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Ψ₂) S) :=
  (D.relabelMap _ _).saturated_iff hi fun p _ => D.inr_linkable_iff h p

/-- **Back and forth on the left is the identity**, up to isomorphism. -/
def PresentedDiagram.toLeft_inl_isomorphism (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (h : ∀ v, D.presentation.map.vertex v % 2 = 0) :
    DiagramOverIsomorphism (presentedDiagramOver ((D.toLeft h).inl Ψ₂)) (presentedDiagramOver D) :=
  D.relabelBackIsomorphism _ _ _ (fun _ => RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _)
    fun v => by have := h v; change 2 * (D.presentation.map.vertex v / 2) = _; omega

/-- **And on the right.** -/
def PresentedDiagram.toRight_inr_isomorphism (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (h : ∀ v, D.presentation.map.vertex v % 2 = 1) :
    DiagramOverIsomorphism (presentedDiagramOver ((D.toRight h).inr Ψ₁)) (presentedDiagramOver D) :=
  D.relabelBackIsomorphism _ _ _ (fun _ => RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _)
    fun v => by have := h v; change 2 * (D.presentation.map.vertex v / 2) + 1 = _; omega

variable (Ψ₂) in
/-- The labels of a diagram moved from `Ψ₁` are even. -/
theorem PresentedDiagram.inl_label_even (D : PresentedDiagram Ψ₁ S)
    (v : Fin D.presentation.graph.vertexCount) : (D.inl Ψ₂).presentation.map.vertex v % 2 = 0 := by
  change 2 * D.presentation.map.vertex v % 2 = 0
  omega

variable (Ψ₁) in
/-- Those of a diagram moved from `Ψ₂` are odd. -/
theorem PresentedDiagram.inr_label_odd (D : PresentedDiagram Ψ₂ S)
    (v : Fin D.presentation.graph.vertexCount) : (D.inr Ψ₁).presentation.map.vertex v % 2 = 1 := by
  change (2 * D.presentation.map.vertex v + 1) % 2 = 1
  omega

/-- **The other way round, too.** -/
def PresentedDiagram.inl_toLeft_isomorphism (D : PresentedDiagram Ψ₁ S) :
    DiagramOverIsomorphism (presentedDiagramOver ((D.inl Ψ₂).toLeft (D.inl_label_even Ψ₂)))
      (presentedDiagramOver D) :=
  D.relabelBackIsomorphism _ _ _ _ fun v => by
    change 2 * D.presentation.map.vertex v / 2 = _; omega

def PresentedDiagram.inr_toRight_isomorphism (D : PresentedDiagram Ψ₂ S) :
    DiagramOverIsomorphism (presentedDiagramOver ((D.inr Ψ₁).toRight (D.inr_label_odd Ψ₁)))
      (presentedDiagramOver D) :=
  D.relabelBackIsomorphism _ _ _ _ fun v => by
    change (2 * D.presentation.map.vertex v + 1) / 2 = _; omega

end Sides

/-! ## Entries of relabelled diagrams -/

section Entries

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Relabelling keeps the entry**: a diagram's class and the class of its relabelling
have the same entry, since a principal solution of one is a principal solution of the
other and the free rays are the same (`rayInjectiveExecution_portMap_of_solutions`). -/
theorem rayInjectiveExecution_relabel
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {D : PresentedDiagram R S} {g : Nat → Nat}
    {hg : ∀ v, R' (g (D.presentation.map.vertex v)) = R (D.presentation.map.vertex v)}
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (hc : sourceDiagramOf (presentedDiagramOver D) = c.val.val)
    (c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S)
    (hc' : sourceDiagramOf (presentedDiagramOver (D.relabel g hg)) = c'.val.val) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c :=
  rayInjectiveExecution_portMap_of_solutions hMGU (D.relabelMap g hg) hc hc'
    (fun _ _ => Iff.rfl) fun p _ r hr => ⟨r.relabel (hg p.vertex), hr, rfl⟩

end Entries

/-! ## Classes over a union -/

section Classes

variable {Ψ₁ Ψ₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- The class of a ray-injective, saturated and correct diagram presented on `R`. -/
def RayInjectiveCorrectSaturatedDiagram.ofPresented {R : RawConstellation σ}
    (D : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver D))
    (hs : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (hc : (presentedDiagramOver D).correct2022) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver D), hi⟩, hs, hc⟩

variable (Ψ₂) in
/-- **A class over `Ψ₁`, as a class over `Ψ₁ ⊎ Ψ₂`**, with no link across: its
representative on `Ψ₁`, relabelled. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.inl (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented (d.onRaw.inl Ψ₂) d.onRaw_rayInjective
    ((d.onRaw.inl_saturated_iff h d.onRaw_rayInjective).mpr d.onRaw_saturated) d.onRaw_correct

variable (Ψ₁) in
/-- **A class over `Ψ₂`, as a class over `Ψ₁ ⊎ Ψ₂`.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.inr (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented (d.onRaw.inr Ψ₁) d.onRaw_rayInjective
    ((d.onRaw.inr_saturated_iff h d.onRaw_rayInjective).mpr d.onRaw_saturated) d.onRaw_correct

/-- A diagram over the union whose labels are not all even has only odd ones. -/
private theorem odd_of_not_even (h : Ψ₁.NoLinkAcross Ψ₂ S)
    {D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S}
    (hev : ¬ ∀ v, D.presentation.map.vertex v % 2 = 0) :
    ∀ v, D.presentation.map.vertex v % 2 = 1 := by
  intro v
  obtain ⟨u, hu⟩ := Classical.not_forall.mp hev
  have := D.label_parity h u v
  omega

/-- The class on the left of a diagram over the union with even labels. -/
private theorem toLeft_saturated (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (hi : DiagramRayInjective (presentedDiagramOver D))
    (hs : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S))
    (hev : ∀ v, D.presentation.map.vertex v % 2 = 0) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (D.toLeft hev)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Ψ₁) S) :=
  ((D.toLeft hev).inl_saturated_iff h hi).mp ((saturated_congr
    (sourceDiagram_eq_of_iso (D.toLeft_inl_isomorphism hev)) hi hi).mpr hs)

/-- And on the right, with odd labels. -/
private theorem toRight_saturated (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (D : PresentedDiagram (Ψ₁.disjointUnion Ψ₂) S)
    (hi : DiagramRayInjective (presentedDiagramOver D))
    (hs : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S))
    (hodd : ∀ v, D.presentation.map.vertex v % 2 = 1) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (D.toRight hodd)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Ψ₂) S) :=
  ((D.toRight hodd).inr_saturated_iff h hi).mp ((saturated_congr
    (sourceDiagram_eq_of_iso (D.toRight_inr_isomorphism hodd)) hi hi).mpr hs)

/-- **A class over the union is a class over one side**: its representative lies
on one side (`PresentedDiagram.label_parity`), and relabelled there it is still
ray-injective, correct and saturated. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.split (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S ⊕
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S :=
  if hev : ∀ v, d.onRaw.presentation.map.vertex v % 2 = 0 then
    .inl (RayInjectiveCorrectSaturatedDiagram.ofPresented (d.onRaw.toLeft hev) d.onRaw_rayInjective
      (toLeft_saturated h _ _ d.onRaw_saturated hev) d.onRaw_correct)
  else
    .inr (RayInjectiveCorrectSaturatedDiagram.ofPresented (d.onRaw.toRight (odd_of_not_even h hev))
      d.onRaw_rayInjective (toRight_saturated h _ _ d.onRaw_saturated _) d.onRaw_correct)

/-- **The union class of a class over `Ψ₁` is that of the relabelling of any of its
representatives on `Ψ₁`.** -/
theorem RayInjectiveCorrectSaturatedDiagram.inl_class (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S) (D : PresentedDiagram Ψ₁ S)
    (hD : sourceDiagramOf (presentedDiagramOver D) = c.val.val) :
    (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c).val.val =
      sourceDiagramOf (presentedDiagramOver (D.inl Ψ₂)) := by
  obtain ⟨j⟩ := Quotient.exact (c.onRaw_class.trans hD.symm)
  exact sourceDiagram_eq_of_iso (j.relabel (fun i => 2 * i)
    (fun _ => RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _)
    (fun _ => RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _))

/-- **And over `Ψ₂`.** -/
theorem RayInjectiveCorrectSaturatedDiagram.inr_class (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) (D : PresentedDiagram Ψ₂ S)
    (hD : sourceDiagramOf (presentedDiagramOver D) = c.val.val) :
    (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).val.val =
      sourceDiagramOf (presentedDiagramOver (D.inr Ψ₁)) := by
  obtain ⟨j⟩ := Quotient.exact (c.onRaw_class.trans hD.symm)
  exact sourceDiagram_eq_of_iso (j.relabel (fun i => 2 * i + 1)
    (fun _ => RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _)
    (fun _ => RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _))

/-- **Splitting a class and taking it back to the union gives it back.** -/
theorem RayInjectiveCorrectSaturatedDiagram.elim_split (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S) :
    Sum.elim (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h)
      (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h) (d.split h) = d := by
  unfold RayInjectiveCorrectSaturatedDiagram.split
  by_cases hev : ∀ v, d.onRaw.presentation.map.vertex v % 2 = 0
  · rw [dite_eq_left hev]
    refine Subtype.ext (Subtype.ext ?_)
    exact (RayInjectiveCorrectSaturatedDiagram.inl_class h _ (d.onRaw.toLeft hev) rfl).trans
      ((sourceDiagram_eq_of_iso (d.onRaw.toLeft_inl_isomorphism hev)).trans d.onRaw_class)
  · rw [dite_eq_right hev]
    refine Subtype.ext (Subtype.ext ?_)
    exact (RayInjectiveCorrectSaturatedDiagram.inr_class h _
        (d.onRaw.toRight (odd_of_not_even h hev)) rfl).trans
      ((sourceDiagram_eq_of_iso (d.onRaw.toRight_inr_isomorphism _)).trans d.onRaw_class)

/-- **Taking a class over `Ψ₁` to the union and splitting it gives it back.** -/
theorem RayInjectiveCorrectSaturatedDiagram.split_inl (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S) :
    (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c).split h = .inl c := by
  obtain ⟨j⟩ := Quotient.exact
    ((RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c).onRaw_class.trans
      (RayInjectiveCorrectSaturatedDiagram.inl_class h c c.onRaw c.onRaw_class))
  have hev : ∀ v,
      (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c).onRaw.presentation.map.vertex v % 2 = 0 := by
    intro v
    have hv : (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c).onRaw.presentation.map.vertex v =
        2 * c.onRaw.presentation.map.vertex (j.vertex.forward v) := j.starLabel v
    omega
  unfold RayInjectiveCorrectSaturatedDiagram.split
  rw [dite_eq_left hev]
  refine congrArg Sum.inl (Subtype.ext (Subtype.ext ?_))
  exact (sourceDiagram_eq_of_iso ((j.relabel (fun k => k / 2)
    (fun v => (RawConstellation.disjointUnion_of_even Ψ₁ Ψ₂ (hev v)).symm)
    (fun v =>
      (RawConstellation.disjointUnion_of_even Ψ₁ Ψ₂ (c.onRaw.inl_label_even Ψ₂ v)).symm)).trans
    c.onRaw.inl_toLeft_isomorphism)).trans c.onRaw_class

/-- **And for a class over `Ψ₂`.** -/
theorem RayInjectiveCorrectSaturatedDiagram.split_inr (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) :
    (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).split h = .inr c := by
  obtain ⟨j⟩ := Quotient.exact
    ((RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).onRaw_class.trans
      (RayInjectiveCorrectSaturatedDiagram.inr_class h c c.onRaw c.onRaw_class))
  have hodd : ∀ v,
      (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).onRaw.presentation.map.vertex v % 2 = 1 := by
    intro v
    have hv : (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).onRaw.presentation.map.vertex v =
        2 * c.onRaw.presentation.map.vertex (j.vertex.forward v) + 1 := j.starLabel v
    omega
  have hnev : ¬ ∀ v,
      (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).onRaw.presentation.map.vertex v % 2 = 0 :=
    fun hev => by
      have h0 := (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c).onRaw.connected.1
      have := hev ⟨0, h0⟩
      have := hodd ⟨0, h0⟩
      omega
  unfold RayInjectiveCorrectSaturatedDiagram.split
  rw [dite_eq_right hnev]
  refine congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))
  exact (sourceDiagram_eq_of_iso ((j.relabel (fun k => k / 2)
    (fun v => (RawConstellation.disjointUnion_of_odd Ψ₁ Ψ₂ (odd_of_not_even h hnev v)).symm)
    (fun v =>
      (RawConstellation.disjointUnion_of_odd Ψ₁ Ψ₂ (c.onRaw.inr_label_odd Ψ₁ v)).symm)).trans
    c.onRaw.inr_toRight_isomorphism)).trans c.onRaw_class

/-- **The correct saturated classes over a union with no link across are those over
its two sides.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.unionBijection (h : Ψ₁.NoLinkAcross Ψ₂ S) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S ⊕
        RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) where
  forward d := d.split h
  backward := Sum.elim (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h)
    (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h)
  leftInv d := RayInjectiveCorrectSaturatedDiagram.elim_split h d
  rightInv s := by
    cases s with
    | inl c => exact RayInjectiveCorrectSaturatedDiagram.split_inl h c
    | inr c => exact RayInjectiveCorrectSaturatedDiagram.split_inr h c

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **A class over `Ψ₁` has the same entry in the union.** -/
theorem rayInjectiveExecution_inl (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S) :
    rayInjectiveExecution hMGU (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c) =
      rayInjectiveExecution hMGU c :=
  rayInjectiveExecution_relabel hMGU (D := c.onRaw) (g := fun i => 2 * i)
    (hg := fun _ => RawConstellation.disjointUnion_even Ψ₁ Ψ₂ _) c c.onRaw_class _ rfl

/-- **And a class over `Ψ₂`.** -/
theorem rayInjectiveExecution_inr (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) :
    rayInjectiveExecution hMGU (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c) =
      rayInjectiveExecution hMGU c :=
  rayInjectiveExecution_relabel hMGU (D := c.onRaw) (g := fun i => 2 * i + 1)
    (hg := fun _ => RawConstellation.disjointUnion_odd Ψ₁ Ψ₂ _) c c.onRaw_class _ rfl

/-- **So corresponding classes have equal entries.** -/
theorem rayInjectiveExecution_split (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ₁.disjointUnion Ψ₂)) S) :
    Sum.elim (rayInjectiveExecution hMGU) (rayInjectiveExecution hMGU) (d.split h) =
      rayInjectiveExecution hMGU d := by
  have key : ∀ s, Sum.elim (rayInjectiveExecution hMGU) (rayInjectiveExecution hMGU) s =
      rayInjectiveExecution hMGU (Sum.elim (RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h)
        (RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h) s) := by
    intro s
    cases s with
    | inl c => exact (rayInjectiveExecution_inl hMGU h c).symm
    | inr c => exact (rayInjectiveExecution_inr hMGU h c).symm
  exact (key _).trans (congrArg _ (RayInjectiveCorrectSaturatedDiagram.elim_split h d))

end Classes

/-! ## The execution of a union -/

section Execution

variable {Ψ₁ Ψ₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **An equivalence of presentations onto a union**, from a bijection of the
occurrences onto those of its two sides and variant stars. -/
noncomputable def RawConstellation.PresentationEquiv.toDisjointUnion {R : RawConstellation σ}
    (b : IndexBijection R.Occurrence (Ψ₁.Occurrence ⊕ Ψ₂.Occurrence))
    (hv : ∀ o, (R.starAt o).Variant (Sum.elim Ψ₁.starAt Ψ₂.starAt (b.forward o))) :
    R.PresentationEquiv (Ψ₁.disjointUnion Ψ₂) where
  occurrence := b.trans (RawConstellation.disjointUnionOccurrences Ψ₁ Ψ₂).symm
  star o := (hv o).toVariantMap.trans (RawStar.VariantMap.ofEq (by
    change _ = (Ψ₁.disjointUnion Ψ₂).starAt
      ((RawConstellation.disjointUnionOccurrences Ψ₁ Ψ₂).backward (b.forward o))
    rw [RawConstellation.disjointUnion_starAt,
      (RawConstellation.disjointUnionOccurrences Ψ₁ Ψ₂).rightInv]))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- The star placed for a class of either side presents its entry. -/
private theorem sum_starAt
    (s : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₁) S ⊕
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S) :
    (Quotient.mk _ (Sum.elim (rayInjectiveExecutionRaw hMGU Ψ₁ S).starAt
        (rayInjectiveExecutionRaw hMGU Ψ₂ S).starAt
        (Sum.map (rayInjectiveExecutionRaw_occurrences hMGU).backward
          (rayInjectiveExecutionRaw_occurrences hMGU).backward s)) : UnorderedAlphaStar σ) =
      Sum.elim (rayInjectiveExecution hMGU) (rayInjectiveExecution hMGU) s := by
  cases s with
  | inl c =>
      exact (rayInjectiveExecutionRaw_starAt hMGU _).trans
        (congrArg _ ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv c))
  | inr c =>
      exact (rayInjectiveExecutionRaw_starAt hMGU _).trans
        (congrArg _ ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv c))

/-- **Executing a union with no link across executes each side** (ES2022 Lemma 3.14 and
thesis §62.17, for two blocks): the execution of `Ψ₁ ⊎ Ψ₂` is an equivalent presentation
of the union of the executions, multiplicities included. -/
noncomputable def rayInjectiveExecutionRaw_disjointUnion (h : Ψ₁.NoLinkAcross Ψ₂ S) :
    (rayInjectiveExecutionRaw hMGU (Ψ₁.disjointUnion Ψ₂) S).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU Ψ₁ S).disjointUnion (rayInjectiveExecutionRaw hMGU Ψ₂ S)) :=
  RawConstellation.PresentationEquiv.toDisjointUnion
    (((rayInjectiveExecutionRaw_occurrences hMGU).trans
      (RayInjectiveCorrectSaturatedDiagram.unionBijection h)).trans
      (RawConstellation.PresentationEquiv.sumBijection
        (rayInjectiveExecutionRaw_occurrences hMGU).symm
        (rayInjectiveExecutionRaw_occurrences hMGU).symm))
    fun o => Quotient.exact ((rayInjectiveExecutionRaw_starAt hMGU o).trans
      ((rayInjectiveExecution_split hMGU h _).symm.trans (sum_starAt hMGU _).symm))

/-- **If moreover `Ψ₂` has no link at all, the execution keeps it as it is**
(thesis §62.18, for all of `Ψ₂`'s stars at once; `rayInjectiveExecutionRaw_unlinked`,
#179). -/
noncomputable def rayInjectiveExecutionRaw_disjointUnion_unlinked (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (h₂ : DependencyEdge Ψ₂ S → False) :
    (rayInjectiveExecutionRaw hMGU (Ψ₁.disjointUnion Ψ₂) S).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU Ψ₁ S).disjointUnion Ψ₂) :=
  (rayInjectiveExecutionRaw_disjointUnion hMGU h).trans
    ((RawConstellation.PresentationEquiv.refl _).disjointUnion
      (rayInjectiveExecutionRaw_unlinked hMGU h₂))

end Execution

end TranscendentalSyntax.SourceStellar
