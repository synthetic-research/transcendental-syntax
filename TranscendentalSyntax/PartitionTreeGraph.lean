import TranscendentalSyntax.PartitionOrthogonality
import TranscendentalSyntax.LocallyColouredGraphs

/-!
# Trees of two partitions give trees of their kernel graph

`PartitionOrthogonality` reads the orthogonality of two partial partitions `P` and `Q` of sites
as `Tree N P Q`, three conditions on their bipartite incidence multigraph `G(P, Q)`:
- the incidence constellation of `P` and `Q` has no closed non-backtracking walk of positive
  length (`Forest`);
- any two sites of the domains are joined through blocks (`Connected`);
- some site is in a domain.

Its header records as not formalised that `Tree` agrees with "connected, with no cycle" in the
usual sense of graphs. This module formalises one direction of that agreement, for partitions with
a common domain given by namings, into the graphs of `LocallyColouredGraphs`.

- **The kernel graph** (`kernelGraph L f g`) has one edge for each site `ℓ` of the list `L`
  (`length_kernelGraph`). The edge goes from `inl (g ℓ)`, the name of `ℓ`'s `Q`-block, to
  `inr (f ℓ)`, the name of its `P`-block. Colours play no role (all `0`). When `P` and `Q` are the
  kernels of `f` and `g` on `L`, it is their bipartite incidence multigraph `G(P, Q)`, with the
  blocks named by `f` and `g`.
- **`Tree.isTree_kernelGraph`.** Suppose that:
  - *naming*: `P x y ↔ x ∈ L ∧ y ∈ L ∧ f x = f y` and `Q x y ↔ x ∈ L ∧ y ∈ L ∧ g x = g y`, so
    `P` and `Q` are the kernels of `f` and `g` on the sites of `L`;
  - *common domain*: the naming makes both domains the sites of `L`, which is listed without
    repetition (`L.Nodup`);
  - *boundedness*: `N` bounds the keys of the sites of `L`.

  Then `Tree N P Q` makes the kernel graph a tree (`LocallyColouredGraph.IsTree`: it has an edge,
  has no cycle, and is connected).

The namings are free, so a user can choose them to make `kernelGraph` literally a graph of its
own, with no renaming lemma. `N` must bound the keys, or `Tree` misses links:
`PartitionOrthogonalityExamples.double_tree_below_keys` passes a double link for a tree at
`N = 0`, while its kernel graph has two parallel edges, a cycle, by hand.

**Exact scope.** The module formalises exactly the implication
`Tree N P Q → (kernelGraph L f g).IsTree`, under the naming, common-domain and boundedness
hypotheses above. It does not formalise:
- the converse, from a tree kernel graph to `Tree N P Q`;
- the unrestricted case of `PartitionOrthogonality`: partial partitions with different domains,
  and any partitions that are not the kernels of namings on one list.

So it gives no equivalence of `Tree` with "connected, with no cycle", in either setting.

**Degenerate cases.** The graphs of `LocallyColouredGraphs` are lists of edges, with no isolated
vertex, and `IsTree` asks for an edge, so the tree with one vertex and no edge is not represented
there. The bridge never needs it:
- `Tree N P Q` excludes a kernel graph with no edge. Its third condition, some site in a domain,
  gives a site of `L` by the naming hypotheses, so an edge: that is the first step of the proof. If
  `L` is empty, `P` and `Q` are empty and `Tree N P Q` fails for want of a site, as
  `PartitionOrthogonalityExamples.empty_not_tree` shows for the empty partitions, so the theorem
  says nothing there.
- With a common domain, every block of `P` or `Q` is the block of a site of `L`, which is in both
  domains: every vertex of `G(P, Q)` has an edge, and so has every vertex of the kernel graph.
- `Tree` does allow one vertex and no edge when the domains differ:
  `PartitionOrthogonalityExamples.single_empty_tree` is `Tree N (single ℓ) empty`, one block
  against the empty partition. That case is outside the common-domain hypothesis, and no kernel
  graph represents it.

**Proof.**
- *An edge*, from `Tree`'s site, as above.
- *Connected*, by induction on `BlockPath`. A step in `P` stays at one `inr` vertex. A step in
  `Q` goes along the two sites' edges, through their shared `inl` vertex.
- *Acyclic.* A cycle of the kernel graph is sent to a closed walk in the dependency graph of
  `incidence N P Q`.
  1. The edge of site `ℓ` goes to the link between the rays `+ℓ(X)` at
     `(2 · blockIndex P ℓ, ℓ.key)` and `−ℓ(X)` at `(2 · blockIndex Q ℓ + 1, ℓ.key)`. That link is
     a `DependencyEdge`, with its rays from `incidence_left` and `incidence_right`, which need
     `ℓ.key < N`, and its duality from `dual_site_stable`.
  2. Equal names give equal stars (`blockIndex_eq`).
  3. Consecutive edges of a cycle are distinct sites, as `L` has no repetition. So their rays at
     the shared star are at distinct positions (`StableSite.key_injective`), and the walk does
     not go back.
  4. `Forest` forbids the closed walk.

  In particular, a double edge (two sites with the same two blocks) is a cycle of length 2, as it
  is for `Forest`.

The construction goes through the rays directly. It does not need the relabelling lemma
`acyclic_map`.

**Its place.** Public theory (role P) in the main library, for its own mathematical significance:
it formalises one direction of the gap that `PartitionOrthogonality`'s header records, between the
library's reading of the orthogonality of partitions, through the acyclicity of a constellation,
and the usual one, a connected graph with no cycle, under the hypotheses above. It is an adapter
between the partitions of `PartitionOrthogonality` and the graphs of `LocallyColouredGraphs`. The
sequentialisation of cell nets (#58, C3; promotion package 5, PRs D and E) does not import it: its
tree lemmas are in `LocallyColouredGraphTrees`, which this module does not use.

**Sources.** The orthogonality of partitions, a connected and acyclic incidence multigraph, is
Danos and Regnier's, as presented by Acclavio and Maieli; `PartitionOrthogonality` gives the
references, and says what has been read. No source states this module's theorem, and the proof is
our own.

**Changes from the research proofs.** The research module
`TranscendentalSyntax/PartitionTreeGraph.lean` of branch `research/c3-cell-nets` at 59f08f1, whole,
under the same name and namespace (`TranscendentalSyntax.MLL.SitePartition`), unchanged but for
the name of the graphs: `LocalYeo.CGraph` is `LocallyColouredGraph` wherever it occurs, and the
module no longer opens `LocalYeo`. The theorem's docstring states its hypotheses and its one
direction, in place of the research "(the direction that is used)". The module has role S on the
research branch.
-/

namespace TranscendentalSyntax.MLL.SitePartition

open SourceStellar

/-- **The kernel graph of two namings of the sites of `L`**: one edge per site, from the name of
its `Q`-block to the name of its `P`-block. -/
def kernelGraph {W₁ W₂ : Type} (L : List StableSite) (f : StableSite → W₁)
    (g : StableSite → W₂) : LocallyColouredGraph (W₂ ⊕ W₁) :=
  L.map fun ℓ => ⟨.inl (g ℓ), .inr (f ℓ), 0, 0, nofun⟩

section KernelGraph

variable {W₁ W₂ : Type} {L : List StableSite} {f : StableSite → W₁} {g : StableSite → W₂}

@[simp] theorem length_kernelGraph : (kernelGraph L f g).length = L.length := by
  simp [kernelGraph]

/-- The site of a traversal of the kernel graph. -/
private def site (d : (kernelGraph L f g).Dart) : StableSite :=
  L[d.1.val]'(by simpa using d.1.isLt)

private theorem site_mem (d : (kernelGraph L f g).Dart) : site d ∈ L := List.getElem_mem _

/-- The edge of a traversal is its site's. -/
private theorem getElem_kernelGraph (i : Fin (kernelGraph L f g).length) :
    (kernelGraph L f g)[i] = ⟨.inl (g (L[i.val]'(by simpa using i.isLt))),
      .inr (f (L[i.val]'(by simpa using i.isLt))), 0, 0, nofun⟩ :=
  List.getElem_map _

private theorem tail_kernel (d : (kernelGraph L f g).Dart) :
    (kernelGraph L f g).tail d = if d.2 then .inr (f (site d)) else .inl (g (site d)) := by
  obtain ⟨i, b⟩ := d
  unfold LocallyColouredGraph.tail
  rw [getElem_kernelGraph]
  cases b <;> rfl

private theorem head_kernel (d : (kernelGraph L f g).Dart) :
    (kernelGraph L f g).head d = if d.2 then .inl (g (site d)) else .inr (f (site d)) := by
  obtain ⟨i, b⟩ := d
  unfold LocallyColouredGraph.head
  rw [getElem_kernelGraph]
  cases b <;> rfl

private theorem reach_trans {V : Type} {G : LocallyColouredGraph V} {u v w : V} (h₁ : G.Reach u v)
    (h₂ : G.Reach v w) : G.Reach u w := by
  induction h₁ with
  | refl => exact h₂
  | step d _ ih => exact .step d (ih h₂)

/-- The edge of a site joins its two names, both ways. -/
private theorem reach_edge {x : StableSite} (hx : x ∈ L) :
    (kernelGraph L f g).Reach (.inl (g x)) (.inr (f x)) ∧
      (kernelGraph L f g).Reach (.inr (f x)) (.inl (g x)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < (kernelGraph L f g).length := by simpa using hi
  have h₁ := LocallyColouredGraph.Reach.step (G := kernelGraph L f g) (⟨i, hi'⟩, false) (.refl _)
  have h₂ := LocallyColouredGraph.Reach.step (G := kernelGraph L f g) (⟨i, hi'⟩, true) (.refl _)
  rw [tail_kernel, head_kernel] at h₁ h₂
  exact ⟨h₁, h₂⟩

end KernelGraph

/-- **A tree of two partitions makes their kernel graph a tree**, when the partitions are the
kernels of `f` and `g` on the sites of `L`, a list without repetition whose keys are below `N`.
One direction only: the converse is not formalised. -/
theorem Tree.isTree_kernelGraph {W₁ W₂ : Type} {N : Nat} {P Q : Part} {L : List StableSite}
    {f : StableSite → W₁} {g : StableSite → W₂} (hL : L.Nodup) (hN : ∀ ℓ ∈ L, ℓ.key < N)
    (hP : ∀ x y, P x y ↔ x ∈ L ∧ y ∈ L ∧ f x = f y)
    (hQ : ∀ x y, Q x y ↔ x ∈ L ∧ y ∈ L ∧ g x = g y)
    (h : Tree N P Q) : (kernelGraph L f g).IsTree := by
  have hPL : ∀ x ∈ L, P x x := fun x hx => (hP x x).mpr ⟨hx, hx, rfl⟩
  have hQL : ∀ x ∈ L, Q x x := fun x hx => (hQ x x).mpr ⟨hx, hx, rfl⟩
  have hPp : IsPart P := by
    refine ⟨fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · obtain ⟨hx, hy, e⟩ := (hP x y).mp hxy
      exact (hP y x).mpr ⟨hy, hx, e.symm⟩
    · obtain ⟨hx, -, e⟩ := (hP x y).mp hxy
      obtain ⟨-, hz, e'⟩ := (hP y z).mp hyz
      exact (hP x z).mpr ⟨hx, hz, e.trans e'⟩
  have hQp : IsPart Q := by
    refine ⟨fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · obtain ⟨hx, hy, e⟩ := (hQ x y).mp hxy
      exact (hQ y x).mpr ⟨hy, hx, e.symm⟩
    · obtain ⟨hx, -, e⟩ := (hQ x y).mp hxy
      obtain ⟨-, hz, e'⟩ := (hQ y z).mp hyz
      exact (hQ x z).mpr ⟨hx, hz, e.trans e'⟩
  refine ⟨?_, ?_, ?_⟩
  · -- an edge: the site that `Tree` provides
    obtain ⟨x, hx⟩ := h.nonempty
    have hxL : x ∈ L := hx.elim (fun h => ((hP x x).mp h).1) (fun h => ((hQ x x).mp h).1)
    intro h0
    have hl : L.length = 0 := by rw [← length_kernelGraph (f := f) (g := g), h0, List.length_nil]
    rw [List.eq_nil_of_length_eq_zero hl] at hxL
    exact List.not_mem_nil hxL
  · -- no cycle: a cycle would be a closed walk in the dependency graph of `incidence N P Q`
    intro p hp
    obtain ⟨hne, ⟨hc, he⟩, -, hcl⟩ := hp
    have hrP : ∀ ℓ ∈ L, ∃ r : IndexedRay (incidence N P Q) (2 * blockIndex P ℓ),
        r.index.val = ℓ.key ∧ r.value = stableRay true ℓ := fun ℓ hℓ =>
      RawConstellation.exists_ray_of_rayRef (incidence_left (hPL ℓ hℓ) (hN ℓ hℓ))
    have hrQ : ∀ ℓ ∈ L, ∃ r : IndexedRay (incidence N P Q) (2 * blockIndex Q ℓ + 1),
        r.index.val = ℓ.key ∧ r.value = stableRay false ℓ := fun ℓ hℓ =>
      RawConstellation.exists_ray_of_rayRef (incidence_right (hQL ℓ hℓ) (hN ℓ hℓ))
    -- the link of a traversal's site, from its `P`-star to its `Q`-star
    let link : (kernelGraph L f g).Dart → DependencyEdge (incidence N P Q) selectStable :=
      fun d =>
        { source := 2 * blockIndex P (site d)
          target := 2 * blockIndex Q (site d) + 1
          left := Classical.choose (hrP _ (site_mem d))
          right := Classical.choose (hrQ _ (site_mem d))
          dual := by
            rw [(Classical.choose_spec (hrP _ (site_mem d))).2,
              (Classical.choose_spec (hrQ _ (site_mem d))).2]
            exact dual_site_stable _ }
    -- a traversal from `inl` (a `Q`-block) to `inr` (a `P`-block) goes from target to source
    let toDep : (kernelGraph L f g).Dart → DependencyDart (incidence N P Q) selectStable :=
      fun d => ⟨link d, !d.2⟩
    have htail : ∀ d, (toDep d).tail =
        if d.2 then 2 * blockIndex P (site d) else 2 * blockIndex Q (site d) + 1 := by
      intro d
      obtain ⟨i, b⟩ := d
      cases b <;> rfl
    have hhead : ∀ d, (toDep d).head =
        if d.2 then 2 * blockIndex Q (site d) + 1 else 2 * blockIndex P (site d) := by
      intro d
      obtain ⟨i, b⟩ := d
      cases b <;> rfl
    have hpos : ∀ d, (toDep d).tailPosition = (site d).key ∧
        (toDep d).headPosition = (site d).key := by
      intro d
      have e₁ := (Classical.choose_spec (hrP _ (site_mem d))).1
      have e₂ := (Classical.choose_spec (hrQ _ (site_mem d))).1
      obtain ⟨i, b⟩ := d
      cases b
      · exact ⟨e₂, e₁⟩
      · exact ⟨e₁, e₂⟩
    -- consecutive traversals meet at one star
    have hstar : ∀ d d', (kernelGraph L f g).tail d' = (kernelGraph L f g).head d →
        (toDep d').tail = (toDep d).head := by
      intro d d' e
      rw [tail_kernel, head_kernel] at e
      rw [htail, hhead]
      obtain ⟨i, b⟩ := d
      obtain ⟨i', b'⟩ := d'
      cases b <;> cases b' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq] at e ⊢
      · rw [blockIndex_eq hPp ((hP _ _).mpr ⟨site_mem _, site_mem _, e⟩)]
      · rw [blockIndex_eq hQp ((hQ _ _).mpr ⟨site_mem _, site_mem _, e⟩)]
    -- traversals of distinct edges do not go back: their sites, hence positions, differ
    have hfwd : ∀ d d', d.1 ≠ d'.1 → ¬ (toDep d).Reverses (toDep d') := by
      intro d d' hdd' hrev
      have e : (site d').key = (site d).key := by
        rw [← (hpos d').1, ← (hpos d).2]
        exact hrev.2.1
      have e' := StableSite.key_injective e
      simp only [site] at e'
      exact hdd' (Fin.ext (hL.getElem_inj.mp e').symm)
    have hwalk : ∀ (ds : List (kernelGraph L f g).Dart) (d : (kernelGraph L f g).Dart),
        DartChain (kernelGraph L f g).tail (kernelGraph L f g).head (fun _ _ => False)
          (d :: ds) → ((d :: ds).map Prod.fst).Nodup →
        DependencyWalk (toDep d) (toDep ((d :: ds).getLast (List.cons_ne_nil _ _))) := by
      intro ds
      induction ds with
      | nil => exact fun d _ _ => .single _
      | cons d' ds ih =>
        intro d hch hnd
        cases hch with
        | cons chain _ rest =>
          rw [List.map_cons, List.nodup_cons] at hnd
          have hdd' : d.1 ≠ d'.1 := fun e =>
            hnd.1 (by rw [e]; exact List.mem_map_of_mem List.mem_cons_self)
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact .cons (hstar d d' chain) (hfwd d d' hdd') (ih d' rest hnd.2)
    obtain ⟨d₀, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact h.forest _ _ (hwalk ds d₀ hc he) (hstar _ _ hcl.symm).symm
  · -- connected: steps in `P` stay at an `inr` vertex, steps in `Q` go through an `inl` vertex
    have hbp : ∀ {x y : StableSite}, BlockPath P Q x y →
        (kernelGraph L f g).Reach (.inr (f x)) (.inr (f y)) := by
      intro x y hxy
      induction hxy with
      | left hxy =>
        rw [((hP _ _).mp hxy).2.2]
        exact .refl _
      | right hxy =>
        obtain ⟨hx, hy, e⟩ := (hQ _ _).mp hxy
        refine reach_trans (reach_edge hx).2 ?_
        rw [e]
        exact (reach_edge hy).1
      | trans _ _ ih₁ ih₂ => exact reach_trans ih₁ ih₂
    intro d d'
    have h₁ : (kernelGraph L f g).Reach ((kernelGraph L f g).tail d) (.inr (f (site d))) := by
      rw [tail_kernel]
      split
      · exact .refl _
      · exact (reach_edge (site_mem d)).1
    have h₂ : (kernelGraph L f g).Reach (.inr (f (site d'))) ((kernelGraph L f g).tail d') := by
      rw [tail_kernel]
      split
      · exact .refl _
      · exact (reach_edge (site_mem d')).2
    exact reach_trans h₁ (reach_trans (hbp (h.connected _ _ (.inl (hPL _ (site_mem d)))
      (.inl (hPL _ (site_mem d'))))) h₂)

end TranscendentalSyntax.MLL.SitePartition
