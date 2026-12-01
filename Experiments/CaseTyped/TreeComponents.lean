import Experiments.CaseTyped.Grounding

/-!
# R_c⁺: the skeleton, the tree lemma (H's T2) and components (F3)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is F3 of the R_c⁺ Lean plan
(issuecomment-7284732686, §0 Finding 3 and §3, "F: foundations"): isolated bundles, the tree lemma
(H's T2) and component decomposition. None of it reads a payload equation: correctness enters only
as the pole's filter, and F1's grounding is not needed.

**What it defines.**
- *The skeleton as a graph* (plan §1.2). Its vertices are the skeleton vertices, the vertex labels
  of the trace shadows: a split `(side, d)`, or a star that is no alternative (`SkelKey.vertex`).
  Its edges are the linked pairs of skeleton keys (`SkelLink`: a ray of one key is a partner under
  `D_c` of a ray of the other), each between its two keys' vertices. A linked pair of keys is one
  edge, however many partner pairs of rays it holds: a split's bundle facing a consumer is one edge,
  as VH's (J-H6) counts it (VH report l. 179). Two linked pairs between the same two vertices are
  two edges, as two parallel edges of a trace shadow count twice, so a double link is a cycle (VH
  report l. 82). Adjacency, walks and components: `SkelAdj`, `SkelWalk`, `SkelJoined`,
  `SkelVertex`; walks that do not go back, the library's `FiniteMultigraph.NonBacktracking` on the
  skeleton (`SkelNonBacktracking`).
- *Forest and tree* (`SkeletonForest`, `SkeletonTree`): a forest has no closed walk of positive
  length that does not go back, the library's criterion for a dependency graph
  (`DependencyAcyclic`, `PartitionOrthogonality.Forest`), with loops and parallel edges as cycles;
  a tree is a connected forest. A star-shaped skeleton, every link with exactly one end on a
  centre and every other vertex with one link at most, is a forest (`skeletonForest_of_star`, with
  `SkelNonBacktracking.head`; moved here from `CaseTyped.TreeCalibration` in wave 3, when
  `CaseTyped.JointRelations` became its second consumer).
- *The map of a diagram into the skeleton* (`LinkDiagram.SkelMap`): the skeleton vertex of each
  vertex and the key of each edge end. `LinkDiagram.Replicating`: two vertices on one skeleton
  vertex (H report l. 123, after ES2022 Def 3.9; l. 204). `LinkDiagram.Covers`: the skeleton
  vertices a diagram covers.
- *The hypotheses*: `OneSplit`, H3_c (i)'s one split per star; `KeyRaysApart`, no star meeting a
  key in two rays with partners, and its R00 part `BundleRaysApart`; `KeysReached`, every star
  meeting each linked key of its skeleton vertex in a ray with a partner, and its R00 part
  `BundleRaysReached`; `Labelled`, every star's skeleton vertex settled.
- *Components*: `Isolated` (a split or star none of whose rays has a partner),
  `LinkDiagram.LiesIn`, `ShadowClassCountIn` (the shadow classes on a set of skeleton vertices).

**What it proves.**
- *The graph part of T2* (`SkeletonForest.backtracks`): a closed walk in a forest backtracks. No
  solution enters. With it: a forest has no loop (`SkeletonForest.vertex_ne`), and each of its edges
  is a bridge (`SkeletonForest.mem_of_nonBacktracking`).
- *T2, the tree lemma* (`LinkDiagram.not_replicating`): over a forest skeleton, given `OneSplit`
  and `KeyRaysApart`, no diagram is replicating, correct and saturated or not. The proof is H's and
  VH's: a walk that does not go back between two vertices on one skeleton vertex maps to a closed
  walk of the skeleton (`SkelMap.nonBacktracking`), which in a forest backtracks; at the turning
  vertex both edges use one key, so one ray, which ray-injectivity forbids (`SkelMap.eq_of_key`).
  Under H3_c (`LinkDiagram.not_replicating_of_h3c`): with `BundleRaysApart`, using H3_c (i) (one
  split per star) and (iii) (at the turning vertex of an alternative's bundle at a case-typed site:
  `keyRaysApart_of_h3c`), not (ii).
- *The single shadow* (VH report l. 179). Exactly: over a forest, given `OneSplit` and
  `KeyRaysApart`, two diagrams are shadow-isomorphic iff they cover the same skeleton vertices
  (`shadowEquiv_iff_covers`); each is a copy of the skeleton's subgraph on them. So the pair has one
  shadow class iff it has a correct saturated diagram and all of them cover the same skeleton
  vertices (`shadowClassCount_one_iff_covers`): the exact hypothesis. Saturation reaches
  the whole component given H3_c (ii) and `KeysReached` (`SkelMap.covers_of_joined`), so saturated
  diagrams in one component have one shadow (`shadowEquiv_of_saturated`). For a pair of the
  universe whose skeleton is a tree, with `BundleRaysApart` and `BundleRaysReached`: any two
  correct saturated diagrams are `ShadowEquiv` (`shadowEquiv_of_tree`), so given one,
  `ShadowClassCount L M T 1` (`shadowClassCount_one_of_tree_of_labelled`) and `PSh`
  (`pSh_of_tree`). `keysReached_of_universe` gets `KeysReached` from the even split (H3_c (i)) and
  the typing at case-typed sites.
- *Isolated bundles and components* (plan §3, F3). A split or star whose rays have no partner
  gives only one-vertex diagrams (`LinkDiagram.eq_of_isolated`; over any link relation,
  `LinkDiagram.eq_of_noLinkAt`), correct, saturated and of one shadow: one shadow class
  (`shadowClassCountIn_isolated`). Every diagram lives in one component
  (`LinkDiagram.skelJoined_of_covers`). Over a splitting of the skeleton closed along its edges (a
  component and the rest, `shadowClassCount_add_component`), shadow class counts add
  (`shadowClassCount_add`, from `ClassCount.add`, which assumes no equivalence), and the pair passes
  iff one part has one class and the other none (`pSh_iff_split`). Over a forest, the verdict is
  computed component by component: the pair passes iff its correct saturated diagrams all lie in one
  component, and there is one (`pSh_iff_of_forest`).

**The hypotheses beyond the sources' are needed, at R00 sites only.** H and VH state T2 with H3_c
and a forest skeleton alone, and VH infers the single shadow from a tree skeleton. Both fail when an
alternative holds two rays at one R00 signed site, since partners there are by unification and H3_c
(iii) does not apply ("one bundle with one partner ray", VH report l. 196, need not hold). Two
counterexamples, by hand against these definitions and as Lean fixtures in
`CaseTyped.TreeCalibration` (`Fixtures.fixtureCE1_holds`, `Fixtures.fixtureCE2_holds`), at
`{d : B, d' : B, y}` with `y` an R00 site:
- *T2*: `M = [+d(â), −y(l), −y(r)] ⊎ [+d(b̂), −y(l), −y(r)]`, `T = [+d'(â), +y(l)] ⊎ [+d'(b̂),
  +y(r)]`. Both sides are splits; H3_c holds; the skeleton is one edge between the two splits, a
  tree. Every correct saturated diagram, `[+d'(â), +y(l)]`–`[+d(â), −y(l), −y(r)]`–`[+d'(b̂),
  +y(r)]` or its twin, is replicating: the test's two alternatives sit on one skeleton vertex. The
  pair even passes (one shadow class). `BundleRaysApart` fails. The fixture
  `Fixtures.fixtureTwoRaysCountTwice` is another: H3_c, a path-shaped skeleton, and a double link
  whose covers are replicating, correct and saturated.
- *The single shadow*: `M = [+d(â), −y(l)] ⊎ [+d(b̂), −y(r)]`, `T = [+y(l)]`. H3_c holds and the
  skeleton is a tree with one edge, but `[+d(b̂), −y(r)]` alone is a correct saturated diagram
  beside `[+d(â), −y(l)]`–`[+y(l)]`: two shadow classes. `BundleRaysReached` fails.
At case-typed sites both hypotheses follow from H3_c and the typing, so the sources' uses at
case-typed sites, VH's (J-H6) among them, stand.

**Choices made here.**
- *The skeleton's edges are linked pairs of keys*, counted once each (above); this is the reading
  under which VH's (J-H6) skeleton is a tree.
- *Hypotheses are stated where they act*: `KeyRaysApart` and `KeysReached` on the skeleton map, with
  `BundleRaysApart` and `BundleRaysReached` their R00 parts, disjunctive at the site so that no
  excluded middle is needed.
- *Choice.* Whether a star is an alternative is not decided without choice (its site's being
  case-typed is a proposition of the location). T2 is a negation and decides its diagram's stars
  under a double negation (`not_not_forall_fin`), so it uses no choice. The positive results take
  the stars' skeleton vertices as data (`Labelled`, `LinkDiagram.SkelMap`) and use no choice;
  `labelled_classical` supplies them by excluded middle, and only it and the theorems through it
  (`shadowEquiv_of_tree`, `shadowClassCount_one_of_tree`, `pSh_of_tree`, `pSh_iff_of_forest`) use
  `Classical.choice`.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence` at
934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- T2: "Suppose two vertices of a diagram fall on one skeleton vertex. The path between them maps
  to a closed walk, which in a forest backtracks. At the turning vertex, both edges use one skeleton
  ray (H3_c), hence one ray of that star. Ray-injectivity forbids this" (H report ll. 203–205, after
  thesis Prop 62.12); verified with "both halves of H3_c" (VH report ll. 192–197, and l. 23).
- Its use: "The skeleton is a tree. So by T2 every correct saturated diagram covers it with a single
  shadow" (VH report l. 179).
- The skeleton: "collapses each split to one vertex; a ray of an alternative becomes its bundle
  (split, site, sign)" (H report ll. 176–177); vh `skel`, ll. 269–272; rc `skel_ray`, ll. 362–367;
  vh `h3c_ok`, ll. 275–286; vh `verdict`, ll. 432–460.
- The plan's F3 (§3) and Finding 3 (§0, l. 55).

**What is not claimed.** Cycles: H's (P1), that a cycle of a correct saturated diagram gives
infinitely many shadow classes (H report ll. 481–484; VH report §1.4), and VTb's covering lemma for
H's open problem 6 (H report ll. 207, 558; VTb 7230968090), come later (plan §3, C1). That the
forest criterion is equivalent to having no cycle in the usual sense: the library's note on
`DependencyAcyclic`. Which components carry a correct saturated diagram: that is each pair's own
computation, and F3 says nothing about correctness.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, given S0.H3c, S0.psh,
S0.duality and S0.universe as each rests on them (`docs/case-typed-ledger.tsv`; the tree lemma and
the single shadow cite VH's record 7228702956 and the plan 7284732686).
Supplied here: nothing. Generated here: nothing; F3 is a foundation lemma, with no item of its own
in the synthesis's §4.

**Imports.** `CaseTyped.Grounding`, for `LinkDiagram.rayRef_endPort` and `typed_pairUnion`; through
it the diagram layer (`LinkDiagram`, `PairDiagram`, saturation, correctness), the trace shadows
(`VertexLabelOf`, `EndLabelOf`, `ShadowIso`, `ShadowEquiv`, `ShadowClassCount`, `ClassCount`,
`PSh`), the skeleton keys and H3_c (`AltIn`, `SkelOf`, `PartnerC`, `H3c`), the rays with a partner
and the symmetry of `D_c` and of partners (`HasPartner`, `DualC.symm`, `PartnerC.symm`: first
declared here, and moved to `CaseTyped.Bundles`, which owns them for F2 and F3 both),
`exists_fin_family`, and the library's `FiniteMultigraph`, `Walk`, `Connected`, `NonBacktracking`,
`RayPort` and `IndexBijection`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Helpers -/

/-- **Double negation commutes with a finite conjunction** (support; no ledger item), without the
axiom of choice. -/
theorem not_not_forall_fin : ∀ {n : Nat} {P : Fin n → Prop}, (∀ i, ¬¬ P i) → ¬¬ ∀ i, P i
  | 0, _, _ => fun h => h fun i => i.elim0
  | _ + 1, P, h => fun hn =>
      h 0 fun h0 => not_not_forall_fin (P := fun i => P i.succ) (fun i => h i.succ) fun hs =>
        hn fun i => Fin.cases (motive := P) h0 hs i

/-- **A bijection of finite index types from a bijective relation** (support; no ledger item),
without the axiom of choice: the two maps come from `exists_fin_family`. -/
theorem exists_indexBijection {m n : Nat} {R : Fin m → Fin n → Prop}
    (htot : ∀ u, ∃ w, R u w) (hsurj : ∀ w, ∃ u, R u w)
    (hfun : ∀ u w w', R u w → R u w' → w = w') (hinj : ∀ u u' w, R u w → R u' w → u = u') :
    ∃ e : IndexBijection (Fin m) (Fin n), ∀ u, R u (e.forward u) := by
  obtain ⟨f, hf⟩ := exists_fin_family htot
  obtain ⟨g, hg⟩ := exists_fin_family (P := fun w u => R u w) hsurj
  exact ⟨⟨f, g, fun u => hinj _ _ _ (hg (f u)) (hf u), fun w => hfun _ _ _ (hf (g w)) (hg w)⟩, hf⟩

/-- **Two ray ports with one vertex and one position are equal** (support; no ledger item). -/
theorem rayPort_ext {g : FiniteMultigraph} {p q : RayPort g} (h₁ : p.vertex = q.vertex)
    (h₂ : p.position = q.position) : p = q := by
  cases p
  cases q
  cases h₁
  cases h₂
  rfl

/-- Prefixing one traversal to a walk that does not go back, cancelling it if the walk starts by
traversing it back: the main library's private `extendNonBacktracking` (`AcyclicConstellation`),
reproved. -/
private theorem extendNonBacktracking {g : FiniteMultigraph} {u v w : Fin g.vertexCount}
    (d : Fin g.edgeCount × Bool) (hu : g.dartTail d = u) (hv : g.dartHead d = v)
    (ih : v = w ∨ ∃ ds, g.NonBacktracking v w ds) :
    u = w ∨ ∃ ds, g.NonBacktracking u w ds := by
  rcases ih with rfl | ⟨ds, h⟩
  · exact Or.inr ⟨[d], hu, hv⟩
  · cases ds with
    | nil => exact h.elim
    | cons d' ds =>
        by_cases hback : d' = (d.1, !d.2)
        · subst hback
          have hrev : g.dartHead (d.1, !d.2) = u := by
            rw [← hu]
            obtain ⟨e, b⟩ := d
            cases b <;> rfl
          cases ds with
          | nil => exact Or.inl (hrev.symm.trans h.2)
          | cons d'' ds =>
              refine Or.inr ⟨d'' :: ds, ?_⟩
              rw [← hrev]
              exact h.2.2.2
        · refine Or.inr ⟨d :: d' :: ds, hu, h.start.trans hv.symm, hback, ?_⟩
          rw [hv]
          exact h

/-- **Two vertices joined by a walk are equal or joined by a walk that does not go back**
(support; no ledger item), by cancelling every immediate backtrack: the main library's private
`FiniteMultigraph.exists_nonBacktracking` (`AcyclicConstellation`), reproved here, since that one
is private. -/
theorem eq_or_nonBacktracking {g : FiniteMultigraph} {u w : Fin g.vertexCount}
    (walk : g.Walk u w) : u = w ∨ ∃ ds, g.NonBacktracking u w ds := by
  induction walk with
  | refl _ => exact Or.inl rfl
  | step e adjacent _ ih =>
      rcases adjacent with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · exact extendNonBacktracking (e, false) hs.symm ht.symm ih
      · exact extendNonBacktracking (e, true) ht.symm hs.symm ih

/-! ## Rays with partners -/

section Partners

variable {L : Location S}

/-- **A partner under `D_c` of the site ray `±ℓ(t)`** (support; ledger S0.duality): `∓ℓ(u)`, with
both payloads plain, and the site case-typed or the payloads unifiable. -/
theorem DualC.of_siteRay {x y : Term signature} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : DualC L x y) (hx : x = LocalisedStellar.siteRay b ℓ t) :
    ∃ u, y = LocalisedStellar.siteRay (!b) ℓ u ∧ PlainTerm t ∧ PlainTerm u ∧
      (L.IsCaseTyped ℓ ∨ LocalisedStellar.Unifiable t u) := by
  obtain ⟨b', ℓ', t', u, hx', hy, ht, hu, hc⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj (hx.symm.trans hx')
  exact ⟨u, hy, ht, hu, hc⟩

/-- **At a case-typed site, opposite rays with plain payloads are dual** (support; ledger
S0.duality; H report ll. 161–168). -/
theorem dualC_of_caseTyped {b : Bool} {ℓ : StableSite} {t u : Term signature}
    (hc : L.IsCaseTyped ℓ) (ht : PlainTerm t) (hu : PlainTerm u) :
    DualC L (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay (!b) ℓ u) :=
  ⟨b, ℓ, t, u, rfl, rfl, ht, hu, .inl hc⟩

/-- **A ray with a partner is a site ray with a plain payload** (support; ledger S0.H3c). -/
theorem PartnerC.exists_siteRay {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) :
    ∃ b ℓ t, X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧ PlainTerm t := by
  obtain ⟨x, y, hx, -, b, ℓ, t, u, rfl, -, ht, -⟩ := h
  exact ⟨b, ℓ, t, hx, ht⟩

end Partners

/-! ## Skeleton keys and skeleton vertices -/

section Keys

variable {L : Location S} {M T : RawConstellation signature}

/-- **Each star of `M ⊎ T` is an alternative of at most one split** (support; ledger S0.H3c): the
third clause of H3_c (i) (`SplitsWellShaped.oneSplit`), on both sides. It makes a star's skeleton
vertex and a ray's skeleton key unique. -/
def OneSplit (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k d d', AltIn L M T k d → AltIn L M T k d' → d = d'

/-- **H3_c (i) gives one split per star** (support; ledger S0.H3c). -/
theorem H3c.oneSplit (h : H3c L M T) : OneSplit L M T := by
  rintro k d d' (⟨hk, hd⟩ | ⟨hk, hd⟩) (⟨hk', hd'⟩ | ⟨hk', hd'⟩)
  · exact h.splitsMember.oneSplit _ _ _ hd hd'
  · exact absurd hk' (by omega)
  · exact absurd hk' (by omega)
  · exact h.splitsTest.oneSplit _ _ _ hd hd'

/-- **The skeleton vertex of a key** (support; ledger S0.H3c; plan §1.2 step 3): a bundle's split
`(side, d)`, a ray's star. Its values are the vertex labels of the trace shadows. -/
def SkelKey.vertex : SkelKey → VertexLabel
  | .bundle side d _ _ => .alt side d
  | .ray k _ => .star k

/-- **A star has at most one skeleton vertex** (support; ledger S0.H3c), given one split per star.
-/
theorem vertexLabelOf_unique (hs : OneSplit L M T) {k : Nat} {V V' : VertexLabel}
    (h : VertexLabelOf L M T k V) (h' : VertexLabelOf L M T k V') : V = V' := by
  rcases h with ⟨d, hd, rfl⟩ | ⟨hn, rfl⟩ <;> rcases h' with ⟨d', hd', rfl⟩ | ⟨hn', rfl⟩
  · rw [hs _ _ _ hd hd']
  · exact absurd ⟨d, hd⟩ hn'
  · exact absurd ⟨d', hd'⟩ hn
  · rfl

/-- **Every star has a skeleton vertex, up to double negation** (support; ledger S0.H3c): whether
it is an alternative is not decided without the axiom of choice, but its negation refutes both
answers. -/
theorem not_not_exists_vertexLabelOf (k : Nat) : ¬¬ ∃ V, VertexLabelOf L M T k V := fun h =>
  h ⟨.star k, .inr ⟨fun ⟨d, hd⟩ => h ⟨.alt (sideOf k) d, .inl ⟨d, hd, rfl⟩⟩, rfl⟩⟩

/-- **A ray's key lies on its star's skeleton vertex** (support; ledger S0.H3c). -/
theorem SkelOf.vertexLabelOf {k p : Nat} {K : SkelKey} (h : SkelOf L M T k p K) :
    VertexLabelOf L M T k K.vertex := by
  rcases h with ⟨d, hd, b, ℓ, t, -, rfl⟩ | ⟨hn, rfl⟩
  · exact .inl ⟨d, hd, rfl⟩
  · exact .inr ⟨hn, rfl⟩

/-- **A ray has at most one skeleton key** (support; ledger S0.H3c), given one split per star. -/
theorem skelOf_unique (hs : OneSplit L M T) {k p : Nat} {K K' : SkelKey}
    (h : SkelOf L M T k p K) (h' : SkelOf L M T k p K') : K = K' := by
  rcases h with ⟨d, hd, b, ℓ, t, hr, rfl⟩ | ⟨hn, rfl⟩ <;>
    rcases h' with ⟨d', hd', b', ℓ', t', hr', rfl⟩ | ⟨hn', rfl⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [hs _ _ _ hd hd']
  · exact absurd ⟨d, hd⟩ hn'
  · exact absurd ⟨d', hd'⟩ hn
  · rfl

/-- **The key of a site ray, from its star's skeleton vertex** (support; ledger S0.H3c): the
vertex tells whether the star is an alternative, so no choice is needed. -/
theorem exists_skelOf_of_vertexLabelOf {k p : Nat} {V : VertexLabel} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (hV : VertexLabelOf L M T k V)
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ K, SkelOf L M T k p K ∧ K.vertex = V := by
  rcases hV with ⟨d, hd, rfl⟩ | ⟨hn, rfl⟩
  · exact ⟨.bundle (sideOf k) d ℓ b, .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩, rfl⟩
  · exact ⟨.ray k p, .inr ⟨hn, rfl⟩, rfl⟩

/-- **The end label of a ray of an alternative is its bundle's signed site** (support; ledger
S0.psh). -/
theorem endLabelOf_iff_bundle {k p : Nat} {d : StableSite} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (hd : AltIn L M T k d)
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) (lab : EndLabel) :
    EndLabelOf L M T k p lab ↔ lab = .bundle ℓ b := by
  constructor
  · rintro (⟨-, b', ℓ', t', hr', rfl⟩ | ⟨hn, -⟩)
    · rw [hr] at hr'
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
      rfl
    · exact absurd ⟨d, hd⟩ hn
  · rintro rfl
    exact .inl ⟨⟨d, hd⟩, b, ℓ, t, hr, rfl⟩

/-- **Two rays with one key have one end label** (support; ledger S0.psh): the trace shadow labels
an edge end by its ray's key. -/
theorem endLabelOf_iff_of_skelOf {k p k' p' : Nat} {K : SkelKey} (h : SkelOf L M T k p K)
    (h' : SkelOf L M T k' p' K) (lab : EndLabel) :
    EndLabelOf L M T k p lab ↔ EndLabelOf L M T k' p' lab := by
  rcases h with ⟨d, hd, b, ℓ, t, hr, rfl⟩ | ⟨hn, rfl⟩ <;>
    rcases h' with ⟨d', hd', b', ℓ', t', hr', heq⟩ | ⟨hn', heq⟩
  · injection heq with _ _ hℓ hb
    subst hℓ hb
    rw [endLabelOf_iff_bundle hd hr, endLabelOf_iff_bundle hd' hr']
  · cases heq
  · cases heq
  · injection heq with hk hp
    subst hk hp
    exact Iff.rfl

end Keys

/-! ## The skeleton as a graph -/

section Skeleton

variable {L : Location S} {M T : RawConstellation signature}

/-- **Two skeleton keys are linked** (support; ledger S0.H3c; plan §1.2): a ray of the first is a
partner under `D_c` of a ray of the second. A linked pair of keys is one edge of the skeleton,
between their skeleton vertices (`SkelKey.vertex`). It counts once, however many partner pairs of
rays it holds; two linked pairs of keys between the same two vertices are two edges, so a double
link is a cycle, as two parallel edges of a trace shadow count twice. -/
def SkelLink (L : Location S) (M T : RawConstellation signature) (K K' : SkelKey) : Prop :=
  ∃ k p j q, SkelOf L M T k p K ∧ SkelOf L M T j q K' ∧ PartnerC L (pairUnion M T) k p j q

/-- **Links are symmetric** (support; ledger S0.H3c). -/
theorem SkelLink.symm {K K' : SkelKey} (h : SkelLink L M T K K') : SkelLink L M T K' K :=
  let ⟨k, p, j, q, hk, hj, hp⟩ := h
  ⟨j, q, k, p, hj, hk, hp.symm⟩

/-- **Two skeleton vertices are adjacent** (support; ledger S0.H3c): an edge of the skeleton joins
them. -/
def SkelAdj (L : Location S) (M T : RawConstellation signature) (V W : VertexLabel) : Prop :=
  ∃ K K', SkelLink L M T K K' ∧ K.vertex = V ∧ K'.vertex = W

/-- **Adjacency is symmetric** (support; ledger S0.H3c). -/
theorem SkelAdj.symm {V W : VertexLabel} (h : SkelAdj L M T V W) : SkelAdj L M T W V :=
  let ⟨K, K', hl, hK, hK'⟩ := h
  ⟨K', K, hl.symm, hK', hK⟩

/-- **Two skeleton vertices are joined** (support; ledger S0.H3c) by a walk of the skeleton. The
components of the skeleton are the classes of this relation. -/
inductive SkelJoined (L : Location S) (M T : RawConstellation signature) :
    VertexLabel → VertexLabel → Prop
  /-- A vertex is joined to itself. -/
  | refl (V : VertexLabel) : SkelJoined L M T V V
  /-- A step along an edge, then a walk. -/
  | step {U V W : VertexLabel} (adj : SkelAdj L M T U V) (tail : SkelJoined L M T V W) :
      SkelJoined L M T U W

/-- **Joined vertices compose** (support; ledger S0.H3c). -/
theorem SkelJoined.trans {U V W : VertexLabel} (h : SkelJoined L M T U V)
    (h' : SkelJoined L M T V W) : SkelJoined L M T U W := by
  induction h with
  | refl _ => exact h'
  | step adj _ ih => exact .step adj (ih h')

/-- **Joining is symmetric** (support; ledger S0.H3c). -/
theorem SkelJoined.symm {V W : VertexLabel} (h : SkelJoined L M T V W) : SkelJoined L M T W V := by
  induction h with
  | refl V => exact .refl V
  | step adj _ ih => exact ih.trans (.step adj.symm (.refl _))

/-- **A vertex of the skeleton** (support; ledger S0.H3c): the skeleton vertex of a star of `M ⊎ T`.
-/
def SkelVertex (L : Location S) (M T : RawConstellation signature) (V : VertexLabel) : Prop :=
  ∃ k, Occurs (pairUnion M T) k ∧ VertexLabelOf L M T k V

/-- **A walk of the skeleton through the key pairs `ds`, from `V` to `W`** (support; ledger
S0.H3c): each pair is linked, and leaves where the previous one arrived. -/
def SkelWalk (L : Location S) (M T : RawConstellation signature) :
    VertexLabel → VertexLabel → List (SkelKey × SkelKey) → Prop
  | V, W, [] => V = W
  | V, W, d :: ds => SkelLink L M T d.1 d.2 ∧ d.1.vertex = V ∧ SkelWalk L M T d.2.vertex W ds

/-- **A walk of the skeleton that does not go back** (support; ledger S0.H3c): the library's
`FiniteMultigraph.NonBacktracking`, on the skeleton. Its traversals are linked key pairs `(K, K')`,
from `K`'s vertex to `K'`'s; each leaves where the previous one arrived, and none traverses back
the edge just traversed, `(K', K)`. -/
def SkelNonBacktracking (L : Location S) (M T : RawConstellation signature) :
    VertexLabel → VertexLabel → List (SkelKey × SkelKey) → Prop
  | _, _, [] => False
  | V, W, [d] => SkelLink L M T d.1 d.2 ∧ d.1.vertex = V ∧ d.2.vertex = W
  | V, W, d :: d' :: ds => SkelLink L M T d.1 d.2 ∧ d.1.vertex = V ∧ d'.1.vertex = d.2.vertex ∧
      d' ≠ (d.2, d.1) ∧ SkelNonBacktracking L M T d.2.vertex W (d' :: ds)

/-- **The skeleton is a forest** (support; ledger S0.H3c; H report l. 203; VH report l. 194): no
closed walk of positive length goes round it without going back, the library's criterion for a
dependency graph (`DependencyAcyclic`, `PartitionOrthogonality.Forest`). Loops and parallel edges
count as cycles. -/
def SkeletonForest (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ V ds, ¬ SkelNonBacktracking L M T V V ds

/-- **The skeleton is a tree** (support; ledger S0.H3c; VH report l. 179): a connected forest, any
two of its vertices joined. -/
structure SkeletonTree (L : Location S) (M T : RawConstellation signature) : Prop where
  /-- A forest. -/
  forest : SkeletonForest L M T
  /-- Connected. -/
  connected : ∀ V W, SkelVertex L M T V → SkelVertex L M T W → SkelJoined L M T V W

/-- **A walk of positive length goes back somewhere, or does not go back** (support; ledger
S0.H3c), decided by comparing consecutive traversals. -/
theorem SkelWalk.goesBack_or_nonBacktracking :
    ∀ {V W : VertexLabel} {d : SkelKey × SkelKey} {ds : List (SkelKey × SkelKey)},
      SkelWalk L M T V W (d :: ds) →
        (∃ pre x post, d :: ds = pre ++ x :: (x.2, x.1) :: post) ∨
          SkelNonBacktracking L M T V W (d :: ds)
  | _, _, _, [], h => .inr ⟨h.1, h.2.1, h.2.2⟩
  | _, _, d, d' :: ds, h => by
      rcases SkelWalk.goesBack_or_nonBacktracking h.2.2 with ⟨pre, x, post, he⟩ | hnb
      · exact .inl ⟨d :: pre, x, post, by rw [he]; rfl⟩
      · by_cases hb : d' = (d.2, d.1)
        · exact .inl ⟨[], d, ds, by rw [hb]; rfl⟩
        · exact .inr ⟨h.1, h.2.1, h.2.2.2.1, hb, hnb⟩

/-- **The graph part of T2: a closed walk in a forest backtracks** (support; ledger S0.H3c; H report
l. 204, "a closed walk, which in a forest backtracks"; VH report l. 194): somewhere it traverses an
edge and at once traverses it back. No solution, saturation or H3_c enters. -/
theorem SkeletonForest.backtracks (hF : SkeletonForest L M T) {V : VertexLabel}
    {ds : List (SkelKey × SkelKey)} (hw : SkelWalk L M T V V ds) (hne : ds ≠ []) :
    ∃ pre x post, ds = pre ++ x :: (x.2, x.1) :: post := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
      rcases hw.goesBack_or_nonBacktracking with h | h
      · exact h
      · exact (hF V _ h).elim

/-- **A forest has no loop** (support; ledger S0.H3c): the two keys of a link lie on different
vertices. -/
theorem SkeletonForest.vertex_ne (hF : SkeletonForest L M T) {K K' : SkelKey}
    (h : SkelLink L M T K K') : K.vertex ≠ K'.vertex :=
  fun he => hF K.vertex [(K, K')] ⟨h, rfl, he.symm⟩

/-- **A walk that does not go back, extended by a traversal that does not undo any of its own**
(support; ledger S0.H3c). -/
theorem SkelNonBacktracking.snoc {A B : SkelKey} (hl : SkelLink L M T A B) :
    ∀ {V W : VertexLabel} {ds : List (SkelKey × SkelKey)}, SkelNonBacktracking L M T V W ds →
      A.vertex = W → (B, A) ∉ ds → SkelNonBacktracking L M T V B.vertex (ds ++ [(A, B)])
  | _, _, [], h, _, _ => h.elim
  | _, _, [d], h, hv, hn => by
      refine ⟨h.1, h.2.1, hv.trans h.2.2.symm, fun he => hn ?_, hl, hv.trans h.2.2.symm, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact List.mem_singleton.mpr rfl
  | _, _, d :: d' :: ds, h, hv, hn =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        SkelNonBacktracking.snoc hl h.2.2.2.2 hv fun hm => hn (List.mem_cons_of_mem _ hm)⟩

/-- **In a forest, every edge is a bridge** (support; ledger S0.H3c): a walk that does not go back
from one end of a link to the other traverses that link. Otherwise the link, traversed back, would
close it into a cycle. -/
theorem SkeletonForest.mem_of_nonBacktracking (hF : SkeletonForest L M T) {K K' : SkelKey}
    (hl : SkelLink L M T K K') {ds : List (SkelKey × SkelKey)}
    (h : SkelNonBacktracking L M T K.vertex K'.vertex ds) : (K, K') ∈ ds := by
  by_cases hm : (K, K') ∈ ds
  · exact hm
  · exact (hF K.vertex _ (h.snoc hl.symm rfl hm)).elim

/-- **A walk that does not go back starts with a link** (support; ledger S0.H3c). -/
theorem SkelNonBacktracking.head {V W : VertexLabel} {d : SkelKey × SkelKey}
    {ds : List (SkelKey × SkelKey)} (h : SkelNonBacktracking L M T V W (d :: ds)) :
    SkelLink L M T d.1 d.2 ∧ d.1.vertex = V := by
  cases ds with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons _ _ => exact ⟨h.1, h.2.1⟩

/-- **A star-shaped skeleton is a forest** (support; ledger S0.H3c): if every link has exactly one
end on a centre `C`, and each other vertex has one link at most, no closed walk avoids going back.
Such a walk would turn at a leaf, or come back to its start through the leaf's one link. Moved here
from `CaseTyped.TreeCalibration` when `CaseTyped.JointRelations` became its second consumer. -/
theorem skeletonForest_of_star (C : VertexLabel)
    (hC : ∀ K K', SkelLink L M T K K' →
      (K.vertex = C ∧ K'.vertex ≠ C) ∨ (K.vertex ≠ C ∧ K'.vertex = C))
    (hleaf : ∀ K₁ K₁' K₂ K₂', SkelLink L M T K₁ K₁' → SkelLink L M T K₂ K₂' →
      K₁.vertex = K₂.vertex → K₁.vertex ≠ C → K₁ = K₂ ∧ K₁' = K₂') :
    SkeletonForest L M T := by
  intro V ds h
  match ds, h with
  | [d], h =>
      rcases hC _ _ h.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₂ (h.2.2.trans (h.2.1.symm.trans h₁))
      · exact h₁ (h.2.1.trans (h.2.2.symm.trans h₂))
  | d :: d' :: rest, h =>
      obtain ⟨hl, hv, hv', hne, htail⟩ := h
      obtain ⟨hl', -⟩ := htail.head
      by_cases hc : d.2.vertex = C
      · have hd1 : d.1.vertex ≠ C := by
          rcases hC _ _ hl with ⟨-, h₂⟩ | ⟨h₁, -⟩
          · exact absurd hc h₂
          · exact h₁
        have hd'2 : d'.2.vertex ≠ C := by
          rcases hC _ _ hl' with ⟨-, h₂⟩ | ⟨h₁, -⟩
          · exact h₂
          · exact absurd (hv'.trans hc) h₁
        cases rest with
        | nil =>
            have hend : d'.2.vertex = V := htail.2.2
            obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl'.symm hl (hend.trans hv.symm) hd'2
            exact hne (Prod.ext e₂ e₁)
        | cons d'' rest =>
            obtain ⟨-, -, hv'', hne', htail'⟩ := htail
            obtain ⟨hl'', -⟩ := htail'.head
            obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl'' hl'.symm hv'' (fun e => hd'2 (hv''.symm.trans e))
            exact hne' (Prod.ext e₁ e₂)
      · obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl' hl.symm hv' (fun e => hc (hv'.symm.trans e))
        exact hne (Prod.ext e₁ e₂)

end Skeleton

/-! ## The hypotheses of the tree lemma -/

section Hypotheses

variable {L : Location S} {M T : RawConstellation signature}

/-- **No star meets a skeleton key in two rays with partners** (support; ledger S0.H3c): the map of
a diagram into the skeleton is then injective at each vertex on the edge ends, so a walk that does
not go back maps to one. Automatic for a star that is no alternative, whose rays are their own keys;
for an alternative, H3_c (iii) gives it at a case-typed site, and `BundleRaysApart` at an R00 site
(`keyRaysApart_of_h3c`). -/
def KeyRaysApart (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k p p' K, SkelOf L M T k p K → SkelOf L M T k p' K → HasPartner L (pairUnion M T) k p →
    HasPartner L (pairUnion M T) k p' → p = p'

/-- **An alternative meets each bundle at an R00 site in at most one ray with a partner** (support;
ledger S0.H3c): two rays with partners of one alternative at one signed site are one ray, or the
site is case-typed. The hypothesis that T2 needs beyond H3_c: at a case-typed site H3_c (iii) gives
it, since there a partner of one of the two rays is a partner of both; at an R00 site partners are
by unification, and two rays of one alternative can face two rays of a partner bundle (the module
docstring's counterexample). -/
def BundleRaysApart (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k d p p' b ℓ t t', AltIn L M T k d →
    (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
    (pairUnion M T).rayRef k p' = some (LocalisedStellar.siteRay b ℓ t') →
    HasPartner L (pairUnion M T) k p → HasPartner L (pairUnion M T) k p' → p = p' ∨ L.IsCaseTyped ℓ

/-- **One ray per signed site in each alternative gives `BundleRaysApart`** (support; ledger
S0.H3c): VH's second repair of the shadows (VH report l. 282, repair 7: "require one ray per (site,
sign) in each alternative"). -/
theorem bundleRaysApart_of_oneRay
    (h : ∀ k d p p' b ℓ t t', AltIn L M T k d →
      (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
      (pairUnion M T).rayRef k p' = some (LocalisedStellar.siteRay b ℓ t') → p = p') :
    BundleRaysApart L M T :=
  fun k d p p' b ℓ t t' hd hr hr' _ _ => .inl (h k d p p' b ℓ t t' hd hr hr')

/-- **H3_c (iii) and `BundleRaysApart` give `KeyRaysApart`** (support; ledger S0.H3c). At a
case-typed site, a partner of one ray of a bundle is a partner of every ray of the bundle with a
plain payload, so two such rays of one alternative would be two partners in one star of one ray,
which H3_c (iii) forbids (VH report l. 196). -/
theorem keyRaysApart_of_h3c (hH : H3c L M T) (hR : BundleRaysApart L M T) : KeyRaysApart L M T := by
  intro k p p' K h h' hp hp'
  rcases h with ⟨d, hd, b, ℓ, t, hr, rfl⟩ | ⟨_, rfl⟩
  · rcases h' with ⟨d', hd', b', ℓ', t', hr', heq⟩ | ⟨_, heq⟩
    · injection heq with _ _ hℓ hb
      rw [← hℓ, ← hb] at hr'
      rcases hR k d p p' b ℓ t t' hd hr hr' hp hp' with h | hc
      · exact h
      · obtain ⟨j, q, hjq⟩ := hp
        obtain ⟨x, y, hx, hy, hxy⟩ := id hjq
        rw [hr] at hx
        obtain ⟨u, rfl, -, hu, -⟩ := hxy.of_siteRay (Option.some.inj hx).symm
        obtain ⟨_, _, x', _, hx', _, hxy'⟩ := hp'
        rw [hr'] at hx'
        obtain ⟨_, _, ht', _, _⟩ := hxy'.of_siteRay (Option.some.inj hx').symm
        have h₂ := dualC_of_caseTyped (b := !b) hc hu ht'
        rw [Bool.not_not] at h₂
        exact hH.oneRayPerStar j q k p p' hjq.symm ⟨_, _, hy, hr', h₂⟩
    · cases heq
  · rcases h' with ⟨_, _, _, _, _, _, heq⟩ | ⟨_, heq⟩
    · cases heq
    · injection heq

end Hypotheses

/-! ## The map of a diagram into the skeleton, and the tree lemma -/

namespace LinkDiagram

variable {L : Location S} {M T : RawConstellation signature} (δ : PairDiagram L M T)

/-- **The two ends of an edge are partners** (support; ledger S0.H3c). -/
theorem partnerC_endPort (e : Fin δ.graph.edgeCount) (b : Bool) :
    PartnerC L (pairUnion M T) (δ.map.vertex (δ.map.endPort e b).vertex)
      (δ.map.endPort e b).position (δ.map.vertex (δ.map.endPort e (!b)).vertex)
      (δ.map.endPort e (!b)).position := by
  cases b
  · exact ⟨_, _, δ.rayRef_endPort e false, δ.rayRef_endPort e true, (δ.map.edge e).link⟩
  · exact ⟨_, _, δ.rayRef_endPort e true, δ.rayRef_endPort e false, (δ.map.edge e).link.symm⟩

/-- **An edge end is a ray with a partner** (support; ledger S0.H3c). -/
theorem hasPartner_endPort (e : Fin δ.graph.edgeCount) (b : Bool) :
    HasPartner L (pairUnion M T) (δ.map.vertex (δ.map.endPort e b).vertex)
      (δ.map.endPort e b).position :=
  ⟨_, _, δ.partnerC_endPort e b⟩

/-- **A traversal leaves by the end of its edge on its side** (support; ledger S0.psh). -/
theorem endPort_vertex_dartTail (d : Fin δ.graph.edgeCount × Bool) :
    (δ.map.endPort d.1 d.2).vertex = δ.graph.dartTail d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- **A traversal arrives by the other end of its edge** (support; ledger S0.psh). -/
theorem endPort_vertex_dartHead (d : Fin δ.graph.edgeCount × Bool) :
    (δ.map.endPort d.1 (!d.2)).vertex = δ.graph.dartHead d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- **The map of a diagram into the skeleton** (support; ledger S0.H3c; H report l. 204, "two
vertices of a diagram fall on one skeleton vertex"): the skeleton vertex of each vertex's star, and
the skeleton key of each edge end's ray. Each edge goes to the link of its two keys. Given one split
per star, it is unique (`vertexLabelOf_unique`, `skelOf_unique`); it exists as soon as each star's
skeleton vertex is known (`SkelMap.nonempty`), with no choice. -/
structure SkelMap where
  /-- The skeleton vertex of each vertex. -/
  vertex : Fin δ.graph.vertexCount → VertexLabel
  /-- The key of each edge end: the source end for `false`, the target end for `true`. -/
  key : Fin δ.graph.edgeCount → Bool → SkelKey
  /-- The vertex is the star's skeleton vertex. -/
  vertexLabel : ∀ v, VertexLabelOf L M T (δ.map.vertex v) (vertex v)
  /-- The key is the ray's skeleton key. -/
  keyOf : ∀ e b, SkelOf L M T (δ.map.vertex (δ.map.endPort e b).vertex)
    (δ.map.endPort e b).position (key e b)

/-- **A diagram whose vertices have skeleton vertices maps into the skeleton** (support; ledger
S0.H3c), without choice: the keys of the edge ends follow from the vertices, through
`exists_skelOf_of_vertexLabelOf`. -/
theorem SkelMap.nonempty (hlab : ∀ v, ∃ V, VertexLabelOf L M T (δ.map.vertex v) V) :
    Nonempty δ.SkelMap := by
  obtain ⟨lab, hlab⟩ := exists_fin_family hlab
  have hkey : ∀ e, ∃ f : Bool → SkelKey, ∀ b, SkelOf L M T (δ.map.vertex (δ.map.endPort e b).vertex)
      (δ.map.endPort e b).position (f b) := by
    intro e
    have h : ∀ b, ∃ K, SkelOf L M T (δ.map.vertex (δ.map.endPort e b).vertex)
        (δ.map.endPort e b).position K := by
      intro b
      obtain ⟨_, _, _, hr, -⟩ := (δ.partnerC_endPort e b).exists_siteRay
      obtain ⟨K, hK, -⟩ := exists_skelOf_of_vertexLabelOf (hlab _) hr
      exact ⟨K, hK⟩
    obtain ⟨K₀, h₀⟩ := h false
    obtain ⟨K₁, h₁⟩ := h true
    exact ⟨fun b => cond b K₁ K₀, fun b => by cases b; exact h₀; exact h₁⟩
  obtain ⟨key, hkey⟩ := exists_fin_family hkey
  exact ⟨⟨lab, fun e b => key e b, hlab, fun e b => hkey e b⟩⟩

variable {δ}

/-- **A key lies on its vertex's skeleton vertex** (support; ledger S0.H3c). -/
theorem SkelMap.key_vertex (hs : OneSplit L M T) (m : δ.SkelMap) (e : Fin δ.graph.edgeCount)
    (b : Bool) : (m.key e b).vertex = m.vertex (δ.map.endPort e b).vertex :=
  vertexLabelOf_unique hs (m.keyOf e b).vertexLabelOf (m.vertexLabel _)

/-- **The image of a traversal** (support; ledger S0.H3c): the keys of the end it leaves by and of
the end it arrives by, a traversal of the skeleton. -/
def SkelMap.dart (m : δ.SkelMap) (d : Fin δ.graph.edgeCount × Bool) : SkelKey × SkelKey :=
  (m.key d.1 d.2, m.key d.1 (!d.2))

/-- **The image of a traversal is linked** (support; ledger S0.H3c). -/
theorem SkelMap.skelLink_dart (m : δ.SkelMap) (d : Fin δ.graph.edgeCount × Bool) :
    SkelLink L M T (m.dart d).1 (m.dart d).2 :=
  ⟨_, _, _, _, m.keyOf d.1 d.2, m.keyOf d.1 (!d.2), δ.partnerC_endPort d.1 d.2⟩

/-- **Two edge ends at one vertex with one key are one end** (support; ledger S0.H3c): their rays
have one position, by `KeyRaysApart`, and the diagram is ray-injective. -/
theorem SkelMap.eq_of_key (hA : KeyRaysApart L M T) (m : δ.SkelMap) {e e' : Fin δ.graph.edgeCount}
    {b b' : Bool} (hv : (δ.map.endPort e b).vertex = (δ.map.endPort e' b').vertex)
    (hk : m.key e b = m.key e' b') : e = e' ∧ b = b' := by
  have h₁ := m.keyOf e b
  have p₁ := δ.hasPartner_endPort e b
  rw [hv, hk] at h₁
  rw [hv] at p₁
  exact δ.rayInjective e e' b b'
    (rayPort_ext hv (hA _ _ _ _ h₁ (m.keyOf e' b') p₁ (δ.hasPartner_endPort e' b')))

/-- **A walk of the diagram that does not go back maps to a walk of the skeleton that does not go
back** (support; ledger S0.H3c; H report l. 205, "both edges use one skeleton ray … Ray-injectivity
forbids this"; VH report ll. 195–197): at each vertex the walk arrives and leaves by different edge
ends, so by different keys (`SkelMap.eq_of_key`). -/
theorem SkelMap.nonBacktracking (hs : OneSplit L M T) (hA : KeyRaysApart L M T) (m : δ.SkelMap) :
    ∀ {u w : Fin δ.graph.vertexCount} {ds : List (Fin δ.graph.edgeCount × Bool)},
      δ.graph.NonBacktracking u w ds →
        SkelNonBacktracking L M T (m.vertex u) (m.vertex w) (ds.map m.dart)
  | _, _, [], h => h.elim
  | _, _, [d], h => by
      refine ⟨m.skelLink_dart d, ?_, ?_⟩
      · show (m.key d.1 d.2).vertex = _
        rw [m.key_vertex hs, δ.endPort_vertex_dartTail, h.1]
      · show (m.key d.1 (!d.2)).vertex = _
        rw [m.key_vertex hs, δ.endPort_vertex_dartHead, h.2]
  | _, _, d :: d' :: ds, h => by
      have ih := SkelMap.nonBacktracking hs hA m h.2.2.2
      have hhead : (m.dart d).2.vertex = m.vertex (δ.graph.dartHead d) := by
        show (m.key d.1 (!d.2)).vertex = _
        rw [m.key_vertex hs, δ.endPort_vertex_dartHead]
      refine ⟨m.skelLink_dart d, ?_, ?_, fun he => h.2.2.1 ?_, ?_⟩
      · show (m.key d.1 d.2).vertex = _
        rw [m.key_vertex hs, δ.endPort_vertex_dartTail, h.1]
      · rw [hhead]
        show (m.key d'.1 d'.2).vertex = _
        rw [m.key_vertex hs, δ.endPort_vertex_dartTail, h.2.1]
      · have hk : m.key d'.1 d'.2 = m.key d.1 (!d.2) := congrArg Prod.fst he
        have hv : (δ.map.endPort d'.1 d'.2).vertex = (δ.map.endPort d.1 (!d.2)).vertex := by
          rw [δ.endPort_vertex_dartTail, δ.endPort_vertex_dartHead, h.2.1]
        obtain ⟨h₁, h₂⟩ := m.eq_of_key hA hv hk
        exact Prod.ext h₁ h₂
      · rw [hhead]
        exact ih

/-- **Over a forest, the map into the skeleton is injective on vertices** (support; ledger S0.H3c):
two vertices on one skeleton vertex are joined by a walk that does not go back, whose image would be
a closed walk that does not go back. -/
theorem SkelMap.vertex_injective (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) (m : δ.SkelMap) {u w : Fin δ.graph.vertexCount}
    (h : m.vertex u = m.vertex w) : u = w := by
  rcases eq_or_nonBacktracking (δ.connected.2 u w) with h' | ⟨ds, hds⟩
  · exact h'
  · have hw := m.nonBacktracking hs hA hds
    rw [← h] at hw
    exact (hF _ _ hw).elim

variable (δ)

/-- **A replicating diagram** (support; ledger S0.H3c; H report §1.1, after ES2022 Def 3.9, "the
duplications stay in one diagram"; H report l. 204): two of its vertices lie on one skeleton vertex.
-/
def Replicating : Prop :=
  ∃ u w V, u ≠ w ∧ VertexLabelOf L M T (δ.map.vertex u) V ∧ VertexLabelOf L M T (δ.map.vertex w) V

/-- **T2, the tree lemma, with its exact hypotheses** (support; ledger S0.H3c; H report ll. 203–205;
VH report ll. 192–197): over a forest skeleton, with one split per star and no star meeting a key
in two rays with partners, no diagram is replicating, correct, saturated or neither. "Suppose two
vertices of a diagram fall on one skeleton vertex. The path between them maps to a closed walk,
which in a forest backtracks. At the turning vertex, both edges use one skeleton ray": the walk
chosen does not go back, and its image does not either (`SkelMap.nonBacktracking`). No choice:
whether a star is an alternative is undecided, but T2 is a negation, so the stars of `δ` are
decided under a double negation (`not_not_forall_fin`). -/
theorem not_replicating (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) : ¬ δ.Replicating := by
  rintro ⟨u, w, V, hne, hu, hw⟩
  apply not_not_forall_fin fun v =>
    not_not_exists_vertexLabelOf (L := L) (M := M) (T := T) (δ.map.vertex v)
  intro hlab
  obtain ⟨m⟩ := SkelMap.nonempty δ hlab
  exact hne (m.vertex_injective hs hA hF
    ((vertexLabelOf_unique hs (m.vertexLabel u) hu).trans
      (vertexLabelOf_unique hs hw (m.vertexLabel w))))

/-- **T2 under H3_c** (support; ledger S0.H3c; H report ll. 203–205; VH report ll. 192–197): with
H3_c on the pair and `BundleRaysApart`, no diagram over a forest skeleton is replicating. It uses
H3_c (i), one split per star, and H3_c (iii), at the turning vertex of an alternative's bundle at a
case-typed site; not H3_c (ii). -/
theorem not_replicating_of_h3c (hH : H3c L M T) (hR : BundleRaysApart L M T)
    (hF : SkeletonForest L M T) : ¬ δ.Replicating :=
  δ.not_replicating hH.oneSplit (keyRaysApart_of_h3c hH hR) hF

end LinkDiagram

/-! ## Shadows over a forest skeleton -/

section Shadows

variable {L : Location S} {M T : RawConstellation signature}

/-- **Every star of the pair has its skeleton vertex** (support; ledger S0.H3c): whether each star
is an alternative is settled. It holds by excluded middle (`labelled_classical`), and for a concrete
pair by computation; the theorems that need it take it as a hypothesis, so that they use no choice
of their own. -/
def Labelled (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k, Occurs (pairUnion M T) k → ∃ V, VertexLabelOf L M T k V

/-- **Every pair is labelled, classically** (support; ledger S0.H3c): through `Classical.em`, so
with `Classical.choice`. -/
theorem labelled_classical : Labelled L M T := fun k _ => by
  by_cases h : ∃ d, AltIn L M T k d
  · obtain ⟨d, hd⟩ := h
    exact ⟨.alt (sideOf k) d, .inl ⟨d, hd, rfl⟩⟩
  · exact ⟨.star k, .inr ⟨h, rfl⟩⟩

/-- **Every diagram of a labelled pair maps into the skeleton** (support; ledger S0.H3c). -/
theorem LinkDiagram.SkelMap.ofLabelled (hl : Labelled L M T) (δ : PairDiagram L M T) :
    Nonempty δ.SkelMap :=
  SkelMap.nonempty δ fun v => hl _ (δ.map.vertexDefined v)

namespace LinkDiagram

/-- **A diagram covers a skeleton vertex** (support; ledger S0.psh): one of its vertices lies on it.
Shadow-isomorphic diagrams cover the same skeleton vertices; over a forest, conversely
(`shadowEquiv_iff_covers`). -/
def Covers (δ : PairDiagram L M T) (V : VertexLabel) : Prop :=
  ∃ v, VertexLabelOf L M T (δ.map.vertex v) V

variable {δ : PairDiagram L M T}

/-- **A vertex's skeleton vertex is the map's** (support; ledger S0.H3c). -/
theorem SkelMap.vertexLabelOf_iff (hs : OneSplit L M T) (m : δ.SkelMap)
    (v : Fin δ.graph.vertexCount) (lab : VertexLabel) :
    VertexLabelOf L M T (δ.map.vertex v) lab ↔ lab = m.vertex v :=
  ⟨fun h => vertexLabelOf_unique hs h (m.vertexLabel v), fun h => h ▸ m.vertexLabel v⟩

/-- **A diagram covers the skeleton vertex of each edge end** (support; ledger S0.H3c). -/
theorem SkelMap.covers_key (hs : OneSplit L M T) (m : δ.SkelMap) (e : Fin δ.graph.edgeCount)
    (b : Bool) : δ.Covers (m.key e b).vertex :=
  ⟨(δ.map.endPort e b).vertex, by rw [m.key_vertex hs]; exact m.vertexLabel _⟩

/-- **Over a forest, two edge ends with one key are one end** (support; ledger S0.H3c): they lie on
one skeleton vertex, so at one vertex (`SkelMap.vertex_injective`). -/
theorem SkelMap.end_eq_of_key (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) (m : δ.SkelMap) {e e' : Fin δ.graph.edgeCount} {b b' : Bool}
    (hk : m.key e b = m.key e' b') : e = e' ∧ b = b' :=
  m.eq_of_key hA (m.vertex_injective hs hA hF (by rw [← m.key_vertex hs, ← m.key_vertex hs, hk])) hk

/-- **Over a forest, a diagram that covers both ends of a link has an edge on it** (support; ledger
S0.H3c): a walk that does not go back between the two ends maps to one in the skeleton, which
traverses the link (`SkeletonForest.mem_of_nonBacktracking`). -/
theorem SkelMap.exists_edge (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) (m : δ.SkelMap) {K K' : SkelKey} (hl : SkelLink L M T K K')
    (hK : δ.Covers K.vertex) (hK' : δ.Covers K'.vertex) :
    ∃ e c, m.key e c = K ∧ m.key e (!c) = K' := by
  obtain ⟨u, hu⟩ := hK
  obtain ⟨w, hw⟩ := hK'
  have hu' : m.vertex u = K.vertex := vertexLabelOf_unique hs (m.vertexLabel u) hu
  have hw' : m.vertex w = K'.vertex := vertexLabelOf_unique hs (m.vertexLabel w) hw
  rcases eq_or_nonBacktracking (δ.connected.2 u w) with huw | ⟨ds, hds⟩
  · subst huw
    exact absurd (hu'.symm.trans hw') (hF.vertex_ne hl)
  · have h := m.nonBacktracking hs hA hds
    rw [hu', hw'] at h
    obtain ⟨d, -, hd⟩ := List.mem_map.mp (hF.mem_of_nonBacktracking hl h)
    exact ⟨d.1, d.2, congrArg Prod.fst hd, congrArg Prod.snd hd⟩

end LinkDiagram

/-- **Over a forest, a trace shadow is the set of skeleton vertices it covers** (support; ledger
S0.psh; plan §1.2; VH report l. 179): two diagrams, correct and saturated or not, are
shadow-isomorphic exactly when they cover the same skeleton vertices. By T2 each diagram lies
injectively over the skeleton vertices it covers, and its edges lie injectively over the links
between them (`SkelMap.end_eq_of_key`), all of which it uses (`SkelMap.exists_edge`): it is a copy
of the skeleton's subgraph on those vertices, labels included, since a shadow labels a vertex by its
skeleton vertex and an edge end by its key (`endLabelOf_iff_of_skelOf`). The maps into the skeleton
are given, so no choice is made. -/
theorem shadowEquiv_iff_covers (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) {δ ε : PairDiagram L M T} (mδ : δ.SkelMap) (mε : ε.SkelMap) :
    ShadowEquiv L M T δ ε ↔ ∀ V, δ.Covers V ↔ ε.Covers V := by
  constructor
  · rintro ⟨i⟩ V
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨i.vertex.forward v, (i.vertexLabel v V).mp hv⟩
    · rintro ⟨w, hw⟩
      refine ⟨i.vertex.backward w, (i.vertexLabel _ V).mpr ?_⟩
      rw [i.vertex.rightInv]
      exact hw
  · intro hcov
    obtain ⟨ev, hev⟩ := exists_indexBijection
      (R := fun (v : Fin δ.graph.vertexCount) (w : Fin ε.graph.vertexCount) =>
        mε.vertex w = mδ.vertex v)
      (fun v => by
        obtain ⟨w, hw⟩ := (hcov _).mp ⟨v, mδ.vertexLabel v⟩
        exact ⟨w, ((mε.vertexLabelOf_iff hs w _).mp hw).symm⟩)
      (fun w => by
        obtain ⟨v, hv⟩ := (hcov _).mpr ⟨w, mε.vertexLabel w⟩
        exact ⟨v, (mδ.vertexLabelOf_iff hs v _).mp hv⟩)
      (fun _ _ _ h h' => mε.vertex_injective hs hA hF (h.trans h'.symm))
      (fun _ _ _ h h' => mδ.vertex_injective hs hA hF (h.symm.trans h'))
    obtain ⟨ee, hee⟩ := exists_indexBijection
      (R := fun (e : Fin δ.graph.edgeCount) (e' : Fin ε.graph.edgeCount) =>
        ∃ c, mε.key e' c = mδ.key e false ∧ mε.key e' (!c) = mδ.key e true)
      (fun e => mε.exists_edge hs hA hF (mδ.skelLink_dart (e, false))
        ((hcov _).mp (mδ.covers_key hs e false)) ((hcov _).mp (mδ.covers_key hs e true)))
      (fun e' => by
        obtain ⟨e, c, h₀, h₁⟩ := mδ.exists_edge hs hA hF (mε.skelLink_dart (e', false))
          ((hcov _).mpr (mε.covers_key hs e' false)) ((hcov _).mpr (mε.covers_key hs e' true))
        refine ⟨e, c, ?_, ?_⟩ <;> cases c
        · exact h₀.symm
        · exact h₁.symm
        · exact h₁.symm
        · exact h₀.symm)
      (fun _ _ _ ⟨_, h, _⟩ ⟨_, h', _⟩ => (mε.end_eq_of_key hs hA hF (h.trans h'.symm)).1)
      (fun e₁ e₂ _ ⟨c₁, h₁, h₁'⟩ ⟨c₂, h₂, h₂'⟩ => by
        cases c₁ <;> cases c₂
        · exact (mδ.end_eq_of_key hs hA hF (h₁.symm.trans h₂)).1
        · exact absurd (mδ.end_eq_of_key hs hA hF (h₁'.symm.trans h₂)).2 Bool.noConfusion
        · exact absurd (mδ.end_eq_of_key hs hA hF (h₁.symm.trans h₂')).2 Bool.noConfusion
        · exact (mδ.end_eq_of_key hs hA hF (h₁.symm.trans h₂)).1)
    refine ⟨{ vertex := ev, edge := ee, vertexLabel := fun v lab => ?_, edgeEnds := fun e => ?_ }⟩
    · rw [mδ.vertexLabelOf_iff hs, mε.vertexLabelOf_iff hs, hev v]
    · obtain ⟨c, hc₀, hc₁⟩ := hee e
      refine ⟨c, fun b => ?_⟩
      have hk : mε.key (ee.forward e) (b ^^ c) = mδ.key e b := by
        cases b <;> cases c
        · exact hc₀
        · exact hc₀
        · exact hc₁
        · exact hc₁
      have hε := mε.keyOf (ee.forward e) (b ^^ c)
      rw [hk] at hε
      refine ⟨mε.vertex_injective hs hA hF ?_, endLabelOf_iff_of_skelOf (mδ.keyOf e b) hε⟩
      rw [hev, ← mε.key_vertex hs, hk, mδ.key_vertex hs]

/-- **Every star meets each linked key of its skeleton vertex in a ray with a partner** (support;
ledger S0.H3c): so a saturated diagram, which links every such ray, reaches along every edge of the
skeleton at each of its vertices (`SkelMap.covers_of_joined`). Automatic for a star that is no
alternative; for an alternative, the even split and the typing give it at a case-typed site, and
`BundleRaysReached` at an R00 site (`keysReached_of_universe`). -/
def KeysReached (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k V K K', Occurs (pairUnion M T) k → VertexLabelOf L M T k V → K.vertex = V →
    SkelLink L M T K K' → ∃ p, SkelOf L M T k p K ∧ HasPartner L (pairUnion M T) k p

/-- **If one alternative of a split meets a bundle at an R00 site in a ray with a partner, so does
every alternative of the split** (support; ledger S0.H3c), unless the site is case-typed. The
hypothesis that the single shadow needs beyond H3_c: at a case-typed site the even split and the
typing give it, since there a ray is dual to every opposite ray; at an R00 site partners are by
unification, and an alternative whose ray there has no partner is a saturated diagram's end (the
module docstring's counterexample). -/
def BundleRaysReached (L : Location S) (M T : RawConstellation signature) : Prop :=
  ∀ k k' d p b ℓ t, AltIn L M T k d → AltIn L M T k' d → sideOf k = sideOf k' →
    (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
    HasPartner L (pairUnion M T) k p →
      L.IsCaseTyped ℓ ∨ ∃ p' t',
        (pairUnion M T).rayRef k' p' = some (LocalisedStellar.siteRay b ℓ t') ∧
          HasPartner L (pairUnion M T) k' p'

/-- **H3_c (ii): a key is linked to at most one key** (support; ledger S0.H3c; H report l. 177,
"AtMostOnePartner on the skeleton"). -/
theorem H3c.skelLink_unique (hH : H3c L M T) {K K₁ K₂ : SkelKey} (h₁ : SkelLink L M T K K₁)
    (h₂ : SkelLink L M T K K₂) : K₁ = K₂ :=
  let ⟨_, _, _, _, ha, hb, hp⟩ := h₁
  let ⟨_, _, _, _, ha', hb', hp'⟩ := h₂
  hH.skeleton _ _ _ _ _ _ _ _ _ _ _ ha ha' hp hp' hb hb'

/-- **A site ray of a typed pair has a plain payload** (support; ledger S0.universe). -/
theorem plainTerm_of_typed (hM : Typed S L M) (hT : Typed S L T) {k p : Nat} {b : Bool}
    {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) : PlainTerm t := by
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hr
  obtain ⟨Γ, hΓ⟩ := typed_pairUnion hM hT k _ r.found
  have h : RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t) := hrv ▸ hΓ r.index
  rcases payload_of_rayTyped h with ⟨_, -, hin⟩ | ⟨-, hr00⟩
  · exact hin.plainTerm
  · exact hr00.1

/-- **The rays of `M ⊎ T` are those of its two sides** (support; ledger S0.universe). -/
theorem rayRef_pairUnion (k p : Nat) :
    (pairUnion M T).rayRef k p = if k % 2 = 0 then M.rayRef (k / 2) p else T.rayRef (k / 2) p := by
  unfold RawConstellation.rayRef pairUnion RawConstellation.disjointUnion
  by_cases h : k % 2 = 0 <;> simp [h]

/-- **The even split: two alternatives of one split hold rays at the same signed sites** (support;
ledger S0.H3c; H report l. 159; one side). -/
theorem exists_siteRay_of_alternative {Φ : RawConstellation signature} (hw : SplitsWellShaped L Φ)
    {i i' : Nat} {d : StableSite} (hi : IsAlternative L Φ i d) (hi' : IsAlternative L Φ i' d)
    {p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : Φ.rayRef i p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p' t', Φ.rayRef i' p' = some (LocalisedStellar.siteRay b ℓ t') := by
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hr
  obtain ⟨_, _, hp₀⟩ := hi'.2.1
  obtain ⟨r', -, -⟩ := RawConstellation.exists_ray_of_rayRef hp₀
  obtain ⟨e, he⟩ := hw.even i i' d _ _ hi hi' r.found r'.found
  have hq : SiteRayAt ⟨r.count, r.star⟩ r.index b ℓ := ⟨t, hrv⟩
  obtain ⟨t', ht'⟩ := (he ⟨r.index, b, ℓ, hq⟩ b ℓ).mp hq
  let r'' : IndexedRay Φ i' := ⟨r'.count, r'.star, r'.found, (e.forward ⟨r.index, b, ℓ, hq⟩).1⟩
  exact ⟨_, t', r''.rayRef_eq.trans (congrArg some ht')⟩

/-- **The even split, on `M ⊎ T`** (support; ledger S0.H3c): two alternatives of one side's split
hold rays at the same signed sites. -/
theorem exists_siteRay_of_altIn (hH : H3c L M T) {k k' : Nat} {d : StableSite}
    (hk : AltIn L M T k d) (hk' : AltIn L M T k' d) (hside : sideOf k = sideOf k') {p : Nat}
    {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p' t', (pairUnion M T).rayRef k' p' = some (LocalisedStellar.siteRay b ℓ t') := by
  rw [rayRef_pairUnion] at hr
  unfold sideOf at hside
  rcases hk with ⟨h0, hi⟩ | ⟨h1, hi⟩ <;> rcases hk' with ⟨h0', hi'⟩ | ⟨h1', hi'⟩
  · rw [ite_eq_left h0] at hr
    obtain ⟨p', t', h⟩ := exists_siteRay_of_alternative hH.splitsMember hi hi' hr
    exact ⟨p', t', by rw [rayRef_pairUnion, ite_eq_left h0']; exact h⟩
  · rw [h0, h1'] at hside
    exact absurd hside (by decide)
  · rw [h1, h0'] at hside
    exact absurd hside (by decide)
  · rw [ite_eq_right (show ¬ k % 2 = 0 by omega)] at hr
    obtain ⟨p', t', h⟩ := exists_siteRay_of_alternative hH.splitsTest hi hi' hr
    exact ⟨p', t', by rw [rayRef_pairUnion, ite_eq_right (show ¬ k' % 2 = 0 by omega)]; exact h⟩

/-- **The universe and `BundleRaysReached` give `KeysReached`** (support; ledger S0.H3c): at a
case-typed site, an alternative holds a ray at the signed site of a linked bundle by the even split
(H3_c (i)), with a plain payload by the typing, and that ray is dual to the bundle's partners. -/
theorem keysReached_of_universe (hU : PairUniverseCore L M T) (hR : BundleRaysReached L M T) :
    KeysReached L M T := by
  intro k V K K' _ hV hKV hl
  obtain ⟨k₁, p₁, j, q, hk₁, -, hp⟩ := hl
  cases K with
  | ray k₀ p₀ =>
      rcases hV with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · cases hKV
      · have hKV' : VertexLabel.star k₀ = .star k := hKV
        injection hKV' with hk
        rcases hk₁ with ⟨_, _, _, _, _, _, heq⟩ | ⟨hn₁, heq⟩
        · cases heq
        · injection heq with hk₀ hp₀
          refine ⟨p₀, ?_, j, q, ?_⟩
          · rw [← hk]
            exact .inr ⟨hk₀ ▸ hn₁, rfl⟩
          · rw [← hk, hk₀, hp₀]
            exact hp
  | bundle s d ℓ b =>
      rcases hV with ⟨d', hd', rfl⟩ | ⟨_, rfl⟩
      · have hKV' : VertexLabel.alt s d = .alt (sideOf k) d' := hKV
        injection hKV' with hs hd
        rw [← hd] at hd'
        rcases hk₁ with ⟨d₁, hd₁, b₁, ℓ₁, t₁, hr₁, heq⟩ | ⟨_, heq⟩
        · injection heq with hs₁ hd₁' hℓ hb
          rw [← hℓ, ← hb] at hr₁
          rw [← hd₁'] at hd₁
          have hside : sideOf k₁ = sideOf k := hs₁.symm.trans hs
          have hkey : SkelKey.bundle s d ℓ b = .bundle (sideOf k) d ℓ b := by rw [hs]
          rcases hR k₁ k d p₁ b ℓ t₁ hd₁ hd' hside hr₁ ⟨j, q, hp⟩ with hc | ⟨p', t', hr', hp'⟩
          · obtain ⟨p', t', hr'⟩ := exists_siteRay_of_altIn hU.h3c hd₁ hd' hside hr₁
            obtain ⟨x, y, hx, hy, hxy⟩ := hp
            rw [hr₁] at hx
            obtain ⟨u, rfl, -, hu, -⟩ := hxy.of_siteRay (Option.some.inj hx).symm
            exact ⟨p', .inl ⟨d, hd', b, ℓ, t', hr', hkey⟩, j, q, _, _, hr', hy,
              dualC_of_caseTyped hc (plainTerm_of_typed hU.member.1 hU.test.1 hr') hu⟩
          · exact ⟨p', .inl ⟨d, hd', b, ℓ, t', hr', hkey⟩, hp'⟩
        · cases heq
      · cases hKV

namespace LinkDiagram

variable {δ : PairDiagram L M T}

/-- **A ray with a partner is a linkable port** (support; ledger S0.psh): `D_c[X]` has an edge with
an end there. -/
theorem linkable_of_hasPartner {v : Fin δ.graph.vertexCount} {p : Nat}
    (h : HasPartner L (pairUnion M T) (δ.map.vertex v) p) : δ.Linkable ⟨v, p⟩ := by
  obtain ⟨_, _, _, _, hx, hy, hxy⟩ := h
  obtain ⟨r, hrp, hrv⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact ⟨true, ⟨_, _, r, r', by rw [hrv, hr'v]; exact hxy⟩, rfl, hrp⟩

/-- **A saturated diagram reaches along every edge of the skeleton** (support; ledger S0.H3c): from
a vertex on a skeleton vertex, `KeysReached` gives a ray with a partner in each linked key, which
saturation links, and H3_c (ii) sends the link to the edge's other end. -/
theorem SkelMap.covers_of_skelAdj (hH : H3c L M T) (hK : KeysReached L M T) (hsat : δ.Saturated)
    (m : δ.SkelMap) {V W : VertexLabel} (hadj : SkelAdj L M T V W) (hV : δ.Covers V) :
    δ.Covers W := by
  obtain ⟨K, K', hl, rfl, rfl⟩ := hadj
  obtain ⟨u, hu⟩ := hV
  obtain ⟨p, hp, hpart⟩ := hK _ _ K K' (δ.map.vertexDefined u) hu rfl hl
  obtain ⟨e, b, heb⟩ := hsat ⟨u, p⟩ (linkable_of_hasPartner hpart)
  have hkey : m.key e b = K := by
    have h := m.keyOf e b
    rw [heb] at h
    exact skelOf_unique hH.oneSplit h hp
  have hlink : SkelLink L M T (m.key e b) (m.key e (!b)) := m.skelLink_dart (e, b)
  rw [hkey] at hlink
  have hK' : m.key e (!b) = K' := hH.skelLink_unique hlink hl
  exact ⟨(δ.map.endPort e (!b)).vertex, hK' ▸ (m.keyOf e (!b)).vertexLabelOf⟩

/-- **A saturated diagram covers the whole component of each skeleton vertex it covers** (support;
ledger S0.H3c): saturation reaches the whole component. -/
theorem SkelMap.covers_of_joined (hH : H3c L M T) (hK : KeysReached L M T) (hsat : δ.Saturated)
    (m : δ.SkelMap) {V W : VertexLabel} (h : SkelJoined L M T V W) (hV : δ.Covers V) :
    δ.Covers W := by
  induction h with
  | refl _ => exact hV
  | step adj _ ih => exact ih (m.covers_of_skelAdj hH hK hsat adj hV)

/-- **A walk of a diagram maps to a walk of the skeleton** (support; ledger S0.H3c). -/
theorem SkelMap.joined_of_walk (hs : OneSplit L M T) (m : δ.SkelMap)
    {u w : Fin δ.graph.vertexCount} (walk : δ.graph.Walk u w) :
    SkelJoined L M T (m.vertex u) (m.vertex w) := by
  induction walk with
  | refl _ => exact .refl _
  | step e adjacent _ ih =>
      refine .step ?_ ih
      rcases adjacent with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨m.key e false, m.key e true, m.skelLink_dart (e, false), ?_, ?_⟩
        · rw [m.key_vertex hs, hu]
          rfl
        · rw [m.key_vertex hs, hv]
          rfl
      · refine ⟨m.key e true, m.key e false, m.skelLink_dart (e, true), ?_, ?_⟩
        · rw [m.key_vertex hs, hu]
          rfl
        · rw [m.key_vertex hs, hv]
          rfl

/-- **A diagram lives in one component of the skeleton** (support; ledger S0.H3c; plan §3, F3):
the skeleton vertices of any two of its vertices are joined. -/
theorem SkelMap.joined (hs : OneSplit L M T) (m : δ.SkelMap) (u w : Fin δ.graph.vertexCount) :
    SkelJoined L M T (m.vertex u) (m.vertex w) :=
  m.joined_of_walk hs (δ.connected.2 u w)

/-- **A diagram covers skeleton vertices of one component only** (support; ledger S0.H3c). -/
theorem SkelMap.joined_of_covers (hs : OneSplit L M T) (m : δ.SkelMap)
    (u : Fin δ.graph.vertexCount) {V : VertexLabel} (hV : δ.Covers V) :
    SkelJoined L M T (m.vertex u) V := by
  obtain ⟨v, hv⟩ := hV
  rw [(m.vertexLabelOf_iff hs v V).mp hv]
  exact m.joined hs u v

end LinkDiagram

/-- **Over a forest, saturated diagrams in one component have one trace shadow** (support; ledger
S0.psh; VH report l. 179, per component): each covers its whole component
(`SkelMap.covers_of_joined`), so the same skeleton vertices (`shadowEquiv_iff_covers`). Correctness
is not needed. -/
theorem shadowEquiv_of_saturated (hH : H3c L M T) (hA : KeyRaysApart L M T)
    (hK : KeysReached L M T) (hF : SkeletonForest L M T) {δ ε : PairDiagram L M T}
    (mδ : δ.SkelMap) (mε : ε.SkelMap) (hδ : δ.Saturated) (hε : ε.Saturated)
    (hj : ∃ v w, SkelJoined L M T (mδ.vertex v) (mε.vertex w)) : ShadowEquiv L M T δ ε := by
  obtain ⟨v, w, hvw⟩ := hj
  refine (shadowEquiv_iff_covers hH.oneSplit hA hF mδ mε).mpr fun V => ⟨fun hV => ?_, fun hV => ?_⟩
  · exact mε.covers_of_joined hH hK hε (hvw.symm.trans (mδ.joined_of_covers hH.oneSplit v hV))
      ⟨w, mε.vertexLabel w⟩
  · exact mδ.covers_of_joined hH hK hδ (hvw.trans (mε.joined_of_covers hH.oneSplit w hV))
      ⟨v, mδ.vertexLabel v⟩

/-- **Over a tree, saturated diagrams have one trace shadow** (support; ledger S0.psh; VH report
l. 179, "The skeleton is a tree. So by T2 every correct saturated diagram covers it with a single
shadow"), given the maps into the skeleton. -/
theorem shadowEquiv_of_tree_of_skelMap (hH : H3c L M T) (hA : KeyRaysApart L M T)
    (hK : KeysReached L M T) (hT : SkeletonTree L M T) {δ ε : PairDiagram L M T}
    (mδ : δ.SkelMap) (mε : ε.SkelMap) (hδ : δ.Saturated) (hε : ε.Saturated) :
    ShadowEquiv L M T δ ε :=
  shadowEquiv_of_saturated hH hA hK hT.forest mδ mε hδ hε
    ⟨⟨0, δ.connected.1⟩, ⟨0, ε.connected.1⟩, hT.connected _ _
      ⟨_, δ.map.vertexDefined _, mδ.vertexLabel _⟩ ⟨_, ε.map.vertexDefined _, mε.vertexLabel _⟩⟩

/-- **One shadow class over a forest, exactly** (support; ledger S0.psh; VH report l. 179): given
T2's hypotheses, the correct saturated diagrams form one shadow class exactly when there is one and
all of them cover the same skeleton vertices. Over a tree, saturation reaching the whole tree is the
case that `shadowClassCount_one_of_tree_of_labelled` gets from `KeysReached`. -/
theorem shadowClassCount_one_iff_covers (hs : OneSplit L M T) (hA : KeyRaysApart L M T)
    (hF : SkeletonForest L M T) (hl : Labelled L M T) :
    ShadowClassCount L M T 1 ↔ ∃ δ₀ : PairDiagram L M T, δ₀.CorrectSaturated ∧
      ∀ δ : PairDiagram L M T, δ.CorrectSaturated → ∀ V, δ.Covers V ↔ δ₀.Covers V := by
  constructor
  · rintro ⟨rep, hrep, -, hcov⟩
    refine ⟨rep ⟨0, Nat.one_pos⟩, hrep _, fun δ hδ => ?_⟩
    obtain ⟨i, hi⟩ := hcov δ hδ
    have h0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
    subst h0
    obtain ⟨mδ⟩ := LinkDiagram.SkelMap.ofLabelled hl δ
    obtain ⟨m₀⟩ := LinkDiagram.SkelMap.ofLabelled hl (rep ⟨0, Nat.one_pos⟩)
    exact (shadowEquiv_iff_covers hs hA hF mδ m₀).mp hi
  · rintro ⟨δ₀, h₀, hall⟩
    refine ⟨fun _ => δ₀, fun _ => h₀, fun i j _ => Fin.ext ?_, fun δ hδ => ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
    · have := i.isLt
      have := j.isLt
      omega
    · obtain ⟨mδ⟩ := LinkDiagram.SkelMap.ofLabelled hl δ
      obtain ⟨m₀⟩ := LinkDiagram.SkelMap.ofLabelled hl δ₀
      exact (shadowEquiv_iff_covers hs hA hF mδ m₀).mpr (hall δ hδ)

/-- **The single shadow, for the pole's own notions** (support; ledger S0.psh; VH report l. 179;
plan §0, Finding 3): for a pair in the universe whose skeleton is a tree, with `BundleRaysApart` and
`BundleRaysReached` at its R00 bundles, any two correct saturated diagrams are `ShadowEquiv`. The
stars' skeleton vertices are given (`Labelled`), so no choice is made. -/
theorem shadowEquiv_of_tree_of_labelled (hU : PairUniverseCore L M T) (hl : Labelled L M T)
    (hR : BundleRaysApart L M T) (hR' : BundleRaysReached L M T) (hT : SkeletonTree L M T)
    {δ ε : PairDiagram L M T} (hδ : δ.CorrectSaturated) (hε : ε.CorrectSaturated) :
    ShadowEquiv L M T δ ε :=
  let ⟨mδ⟩ := LinkDiagram.SkelMap.ofLabelled hl δ
  let ⟨mε⟩ := LinkDiagram.SkelMap.ofLabelled hl ε
  shadowEquiv_of_tree_of_skelMap hU.h3c (keyRaysApart_of_h3c hU.h3c hR)
    (keysReached_of_universe hU hR') hT mδ mε hδ.2 hε.2

/-- **The single shadow** (support; ledger S0.psh; VH report l. 179): as
`shadowEquiv_of_tree_of_labelled`, with the stars labelled classically (`labelled_classical`), so
with `Classical.choice`. -/
theorem shadowEquiv_of_tree (hU : PairUniverseCore L M T) (hR : BundleRaysApart L M T)
    (hR' : BundleRaysReached L M T) (hT : SkeletonTree L M T) {δ ε : PairDiagram L M T}
    (hδ : δ.CorrectSaturated) (hε : ε.CorrectSaturated) : ShadowEquiv L M T δ ε :=
  shadowEquiv_of_tree_of_labelled hU labelled_classical hR hR' hT hδ hε

/-- **One shadow class over a tree** (support; ledger S0.psh; VH report l. 179): given one correct
saturated diagram, the correct saturated diagrams form exactly one shadow class. Choice-free, with
the stars labelled. -/
theorem shadowClassCount_one_of_tree_of_labelled (hU : PairUniverseCore L M T)
    (hl : Labelled L M T) (hR : BundleRaysApart L M T) (hR' : BundleRaysReached L M T)
    (hT : SkeletonTree L M T) (h : ∃ δ : PairDiagram L M T, δ.CorrectSaturated) :
    ShadowClassCount L M T 1 := by
  obtain ⟨δ₀, h₀⟩ := h
  refine ⟨fun _ => δ₀, fun _ => h₀, fun i j _ => Fin.ext ?_, fun δ hδ => ⟨⟨0, Nat.one_pos⟩,
    shadowEquiv_of_tree_of_labelled hU hl hR hR' hT hδ h₀⟩⟩
  have := i.isLt
  have := j.isLt
  omega

/-- **One shadow class over a tree** (support; ledger S0.psh): as
`shadowClassCount_one_of_tree_of_labelled`, with the stars labelled classically, so with
`Classical.choice`. -/
theorem shadowClassCount_one_of_tree (hU : PairUniverseCore L M T) (hR : BundleRaysApart L M T)
    (hR' : BundleRaysReached L M T) (hT : SkeletonTree L M T)
    (h : ∃ δ : PairDiagram L M T, δ.CorrectSaturated) : ShadowClassCount L M T 1 :=
  shadowClassCount_one_of_tree_of_labelled hU labelled_classical hR hR' hT h

/-- **The pole over a tree** (support; ledger S0.psh; VH report l. 179): a pair of the universe
whose skeleton is a tree, with `BundleRaysApart` and `BundleRaysReached`, passes as soon as it has
a correct saturated diagram. Choice-free, with the stars labelled. -/
theorem pSh_of_tree_of_labelled (hU : PairUniverseCore L M T) (hl : Labelled L M T)
    (hR : BundleRaysApart L M T) (hR' : BundleRaysReached L M T) (hT : SkeletonTree L M T)
    (h : ∃ δ : PairDiagram L M T, δ.CorrectSaturated) : PSh L M T :=
  have hc := shadowClassCount_one_of_tree_of_labelled hU hl hR hR' hT h
  ⟨⟨hU, 1, hc⟩, hc⟩

/-- **The pole over a tree** (support; ledger S0.psh): as `pSh_of_tree_of_labelled`, with the stars
labelled classically, so with `Classical.choice`. -/
theorem pSh_of_tree (hU : PairUniverseCore L M T) (hR : BundleRaysApart L M T)
    (hR' : BundleRaysReached L M T) (hT : SkeletonTree L M T)
    (h : ∃ δ : PairDiagram L M T, δ.CorrectSaturated) : PSh L M T :=
  pSh_of_tree_of_labelled hU labelled_classical hR hR' hT h

end Shadows

/-! ## Isolated stars and bundles -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The diagram of one star, with no edge** (support; ledger S0.psh): one vertex, at the star `k`
of `X`. Moved here unchanged from `CaseTyped.PointTests`, when F3 became its second consumer. -/
def single (X : RawConstellation signature) (R : LinkRelation) (k : Nat) (hk : Occurs X k) :
    LinkDiagram X R where
  graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
  map :=
    { vertex := fun _ => k
      vertexDefined := fun _ => hk
      edge := Fin.elim0
      preservesSource := fun e => e.elim0
      preservesTarget := fun e => e.elim0 }
  connected := FiniteMultigraph.singleton_connected
  rayInjective := fun e => e.elim0

/-- **The diagram of one star is correct** (support; ledger S0.psh): it has no equation. -/
theorem single_correct (k : Nat) (hk : Occurs X k) : (single X R k hk).Correct :=
  ⟨fun v x => .var v x, fun e => e.elim0⟩

/-- **With no link at its star, the diagram of one star is saturated** (support; ledger S0.psh): no
port is linkable. -/
theorem single_saturated {k : Nat} (hk : Occurs X k)
    (h : ∀ d : LinkEdge X R, d.source ≠ k ∧ d.target ≠ k) : (single X R k hk).Saturated := by
  rintro _ ⟨out, d, hd, -⟩
  cases out
  · exact absurd hd (h d).2
  · exact absurd hd (h d).1

/-- **A diagram with no link at a vertex's star is that vertex alone** (support; ledger S0.psh; plan
§3, F3, "isolated bundles"): it has no edge and no other vertex, over any link relation. -/
theorem eq_of_noLinkAt (δ : LinkDiagram X R) (v : Fin δ.graph.vertexCount)
    (h : ∀ d : LinkEdge X R, d.source ≠ δ.map.vertex v ∧ d.target ≠ δ.map.vertex v) :
    (∀ w, w = v) ∧ δ.graph.edgeCount = 0 := by
  have hend : ∀ e, δ.graph.source e ≠ v ∧ δ.graph.target e ≠ v := fun e =>
    ⟨fun hs => (h (δ.map.edge e)).1 (by rw [δ.map.preservesSource, hs]),
      fun ht => (h (δ.map.edge e)).2 (by rw [δ.map.preservesTarget, ht])⟩
  have hall : ∀ w, w = v := fun w => by
    cases δ.connected.2 v w with
    | refl => rfl
    | step e adjacent _ =>
        rcases adjacent with ⟨hs, -⟩ | ⟨ht, -⟩
        · exact ((hend e).1 hs.symm).elim
        · exact ((hend e).2 ht.symm).elim
  exact ⟨hall, Nat.eq_zero_of_not_pos fun hpos => (hend ⟨0, hpos⟩).1 (hall _)⟩

end LinkDiagram

section Isolated

variable {L : Location S} {M T : RawConstellation signature}

/-- **An isolated skeleton vertex** (support; ledger S0.H3c; plan §3, F3, "isolated bundles"): no
ray of a star on it has a partner. For a split, no bundle of it has a partner; for a star that is
no alternative, none of its rays. It is a component of the skeleton on its own. -/
def Isolated (L : Location S) (M T : RawConstellation signature) (V : VertexLabel) : Prop :=
  ∀ k p, VertexLabelOf L M T k V → ¬ HasPartner L (pairUnion M T) k p

/-- **No link of `D_c[M ⊎ T]` ends at a star on an isolated skeleton vertex** (support; ledger
S0.H3c). -/
theorem noLinkAt_of_isolated {k : Nat} {V : VertexLabel} (hk : VertexLabelOf L M T k V)
    (hiso : Isolated L M T V) (d : LinkEdge (pairUnion M T) (DualC L)) :
    d.source ≠ k ∧ d.target ≠ k := by
  constructor
  · intro hs
    apply hiso k d.left.index.val hk
    rw [← hs]
    exact ⟨d.target, d.right.index.val, _, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩
  · intro ht
    apply hiso k d.right.index.val hk
    rw [← ht]
    exact ⟨d.source, d.left.index.val, _, _, d.right.rayRef_eq, d.left.rayRef_eq, d.link.symm⟩

/-- **A bundle or star with no partner gives only one-vertex diagrams** (support; ledger S0.psh;
plan §3, F3): a diagram with a vertex on an isolated skeleton vertex is that vertex alone, with no
edge. -/
theorem LinkDiagram.eq_of_isolated (δ : PairDiagram L M T) {v : Fin δ.graph.vertexCount}
    {V : VertexLabel} (hv : VertexLabelOf L M T (δ.map.vertex v) V) (hiso : Isolated L M T V) :
    (∀ w, w = v) ∧ δ.graph.edgeCount = 0 :=
  δ.eq_of_noLinkAt v (noLinkAt_of_isolated hv hiso)

/-- **The diagram of a star on an isolated skeleton vertex is correct and saturated** (support;
ledger S0.psh). -/
theorem single_correctSaturated_of_isolated {k : Nat} {V : VertexLabel}
    (hk : Occurs (pairUnion M T) k) (hkV : VertexLabelOf L M T k V) (hiso : Isolated L M T V) :
    (LinkDiagram.single (pairUnion M T) (DualC L) k hk).CorrectSaturated :=
  ⟨LinkDiagram.single_correct k hk, LinkDiagram.single_saturated hk (noLinkAt_of_isolated hkV hiso)⟩

/-- **Diagrams on an isolated skeleton vertex have one trace shadow** (support; ledger S0.psh): each
is one vertex on it, with no edge; the alternatives of an isolated split are not told apart, a star
that is no alternative keeps its identity (plan §1.2 (a), (c)). -/
theorem shadowEquiv_of_isolated (hs : OneSplit L M T) {V : VertexLabel} (hiso : Isolated L M T V)
    {δ ε : PairDiagram L M T} (hδ : δ.Covers V) (hε : ε.Covers V) : ShadowEquiv L M T δ ε := by
  obtain ⟨v, hv⟩ := hδ
  obtain ⟨w, hw⟩ := hε
  obtain ⟨hvall, hvz⟩ := δ.eq_of_isolated hv hiso
  obtain ⟨hwall, hwz⟩ := ε.eq_of_isolated hw hiso
  have hδe : Fin δ.graph.edgeCount → False := fun e =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt hvz)
  have hεe : Fin ε.graph.edgeCount → False := fun e =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt hwz)
  refine ⟨{ vertex := ⟨fun _ => w, fun _ => v, fun x => (hvall x).symm, fun y => (hwall y).symm⟩
            edge := ⟨fun e => (hδe e).elim, fun e => (hεe e).elim, fun e => (hδe e).elim,
              fun e => (hεe e).elim⟩
            vertexLabel := fun x lab => ?_
            edgeEnds := fun e => (hδe e).elim }⟩
  rw [hvall x]
  exact ⟨fun h => vertexLabelOf_unique hs hv h ▸ hw, fun h => vertexLabelOf_unique hs hw h ▸ hv⟩

end Isolated

/-! ## Components -/

section Components

variable {L : Location S} {M T : RawConstellation signature}

/-- **A diagram lies on the skeleton vertices `C`** (support; ledger S0.psh): each of its vertices
lies on a skeleton vertex in `C`. -/
def LinkDiagram.LiesIn (δ : PairDiagram L M T) (C : VertexLabel → Prop) : Prop :=
  ∀ v, ∃ V, VertexLabelOf L M T (δ.map.vertex v) V ∧ C V

/-- **The number of shadow classes on the skeleton vertices `C`** (support; ledger S0.psh): the
correct saturated diagrams that lie in `C`, by trace shadows. For a component, or a union of
components, these are the shadow classes the component contributes. -/
def ShadowClassCountIn (L : Location S) (M T : RawConstellation signature)
    (C : VertexLabel → Prop) (n : Nat) : Prop :=
  ClassCount (fun δ : PairDiagram L M T => δ.CorrectSaturated ∧ δ.LiesIn C) (ShadowEquiv L M T) n

/-- **A shadow isomorphism keeps where a diagram lies** (support; ledger S0.psh). -/
theorem ShadowIso.liesIn_iff {δ ε : PairDiagram L M T} (i : ShadowIso L M T δ ε)
    (C : VertexLabel → Prop) : δ.LiesIn C ↔ ε.LiesIn C := by
  constructor
  · intro h w
    obtain ⟨V, hV, hC⟩ := h (i.vertex.backward w)
    have h' := (i.vertexLabel _ V).mp hV
    rw [i.vertex.rightInv] at h'
    exact ⟨V, h', hC⟩
  · intro h v
    obtain ⟨V, hV, hC⟩ := h (i.vertex.forward v)
    exact ⟨V, (i.vertexLabel v V).mpr hV, hC⟩

/-- **A diagram lies in at most one of two disjoint sets of skeleton vertices** (support; ledger
S0.psh). -/
theorem LinkDiagram.liesIn_disjoint (hs : OneSplit L M T) (δ : PairDiagram L M T)
    {C₁ C₂ : VertexLabel → Prop} (hdisj : ∀ V, C₁ V → C₂ V → False) (h₁ : δ.LiesIn C₁)
    (h₂ : δ.LiesIn C₂) : False := by
  obtain ⟨V₁, hV₁, hC₁⟩ := h₁ ⟨0, δ.connected.1⟩
  obtain ⟨V₂, hV₂, hC₂⟩ := h₂ ⟨0, δ.connected.1⟩
  exact hdisj V₁ hC₁ (vertexLabelOf_unique hs hV₂ hV₁ ▸ hC₂)

/-- **A set of skeleton vertices closed along edges is closed along walks** (support; ledger
S0.H3c). -/
theorem SkelJoined.closed {C : VertexLabel → Prop} (hcl : ∀ V W, SkelAdj L M T V W → C V → C W)
    {V W : VertexLabel} (h : SkelJoined L M T V W) (hV : C V) : C W := by
  induction h with
  | refl _ => exact hV
  | step adj _ ih => exact ih (hcl _ _ adj hV)

/-- **A correct saturated diagram lives in one component of the skeleton** (support; ledger
S0.H3c; plan §3, F3): any two skeleton vertices it covers are joined. Every diagram does. -/
theorem LinkDiagram.skelJoined_of_covers (hs : OneSplit L M T) (hl : Labelled L M T)
    (δ : PairDiagram L M T) {V W : VertexLabel} (hV : δ.Covers V) (hW : δ.Covers W) :
    SkelJoined L M T V W := by
  obtain ⟨m⟩ := LinkDiagram.SkelMap.ofLabelled hl δ
  obtain ⟨v, hv⟩ := hV
  rw [(m.vertexLabelOf_iff hs v V).mp hv]
  exact m.joined_of_covers hs v hW

/-- **A diagram lies in one part of a splitting of the skeleton** (support; ledger S0.H3c): if two
sets of skeleton vertices are closed along edges and every star lies in one of them, every diagram
lies in one of them. A component and its complement are such a splitting. -/
theorem LinkDiagram.liesIn_or (hs : OneSplit L M T) {C₁ C₂ : VertexLabel → Prop}
    (hcl₁ : ∀ V W, SkelAdj L M T V W → C₁ V → C₁ W)
    (hcl₂ : ∀ V W, SkelAdj L M T V W → C₂ V → C₂ W)
    (hcov : ∀ k, Occurs (pairUnion M T) k → ∃ V, VertexLabelOf L M T k V ∧ (C₁ V ∨ C₂ V))
    (δ : PairDiagram L M T) : δ.LiesIn C₁ ∨ δ.LiesIn C₂ := by
  obtain ⟨m⟩ := LinkDiagram.SkelMap.nonempty δ fun v =>
    let ⟨V, hV, _⟩ := hcov _ (δ.map.vertexDefined v)
    ⟨V, hV⟩
  let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  obtain ⟨V₀, hV₀, hC⟩ := hcov _ (δ.map.vertexDefined v₀)
  rw [(m.vertexLabelOf_iff hs v₀ V₀).mp hV₀] at hC
  rcases hC with hC | hC
  · exact .inl fun v => ⟨m.vertex v, m.vertexLabel v, (m.joined hs v₀ v).closed hcl₁ hC⟩
  · exact .inr fun v => ⟨m.vertex v, m.vertexLabel v, (m.joined hs v₀ v).closed hcl₂ hC⟩

/-- **Two finite families, one after the other** (support; no ledger item). -/
def finAppend {α : Type} {m n : Nat} (f : Fin m → α) (g : Fin n → α) (i : Fin (m + n)) : α :=
  if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val - m, by have := i.isLt; omega⟩

/-- **An index of an appended family is one of the first or one of the second** (support; no ledger
item). -/
theorem finAppend_cases {α : Type} {m n : Nat} (f : Fin m → α) (g : Fin n → α) (i : Fin (m + n)) :
    (∃ j : Fin m, i.val = j.val ∧ finAppend f g i = f j) ∨
      (∃ j : Fin n, i.val = m + j.val ∧ finAppend f g i = g j) := by
  unfold finAppend
  split
  · rename_i h
    exact .inl ⟨⟨i.val, h⟩, rfl, rfl⟩
  · rename_i h
    exact .inr ⟨⟨i.val - m, by have := i.isLt; omega⟩, by simp only; omega, rfl⟩

/-- **The first family, in the appended one** (support; no ledger item). -/
theorem finAppend_left {α : Type} {m n : Nat} (f : Fin m → α) (g : Fin n → α) (j : Fin m)
    (h : j.val < m + n) : finAppend f g ⟨j.val, h⟩ = f j := by
  unfold finAppend
  split
  · rfl
  · rename_i h'
    exact absurd j.isLt h'

/-- **The second family, in the appended one** (support; no ledger item). -/
theorem finAppend_right {α : Type} {m n : Nat} (f : Fin m → α) (g : Fin n → α) (j : Fin n)
    (h : m + j.val < m + n) : finAppend f g ⟨m + j.val, h⟩ = g j := by
  unfold finAppend
  split
  · rename_i h'
    exact absurd h' (by simp only; omega)
  · congr 1
    exact Fin.ext (Nat.add_sub_cancel_left ..)

/-- **Class counts add over a splitting** (support; ledger S0.psh): if `r` relates no member of one
part to a member of the other, the classes of the whole are those of the two parts. For any `r`; no
equivalence is assumed. -/
theorem ClassCount.add {α : Type} {P Q₁ Q₂ : α → Prop} {r : α → α → Prop}
    (hdisj : ∀ a, P a → Q₁ a → Q₂ a → False)
    (hinv : ∀ a b, P a → P b → r a b → (Q₁ a ↔ Q₁ b) ∧ (Q₂ a ↔ Q₂ b))
    (hcov : ∀ a, P a → Q₁ a ∨ Q₂ a) {n₁ n₂ : Nat}
    (h₁ : ClassCount (fun a => P a ∧ Q₁ a) r n₁) (h₂ : ClassCount (fun a => P a ∧ Q₂ a) r n₂) :
    ClassCount P r (n₁ + n₂) := by
  obtain ⟨rep₁, hp₁, hu₁, hc₁⟩ := h₁
  obtain ⟨rep₂, hp₂, hu₂, hc₂⟩ := h₂
  refine ⟨finAppend rep₁ rep₂, fun i => ?_, fun i j hij => ?_, fun a ha => ?_⟩
  · rcases finAppend_cases rep₁ rep₂ i with ⟨j, -, he⟩ | ⟨j, -, he⟩
    · rw [he]
      exact (hp₁ j).1
    · rw [he]
      exact (hp₂ j).1
  · rcases finAppend_cases rep₁ rep₂ i with ⟨i', hi, hei⟩ | ⟨i', hi, hei⟩ <;>
      rcases finAppend_cases rep₁ rep₂ j with ⟨j', hj, hej⟩ | ⟨j', hj, hej⟩ <;>
      rw [hei, hej] at hij
    · exact Fin.ext (by rw [hi, hj, hu₁ i' j' hij])
    · exact (hdisj _ (hp₂ j').1 ((hinv _ _ (hp₁ i').1 (hp₂ j').1 hij).1.mp (hp₁ i').2)
        (hp₂ j').2).elim
    · exact (hdisj _ (hp₁ j').1 (hp₁ j').2
        ((hinv _ _ (hp₂ i').1 (hp₁ j').1 hij).2.mp (hp₂ i').2)).elim
    · exact Fin.ext (by rw [hi, hj, hu₂ i' j' hij])
  · rcases hcov a ha with hq | hq
    · obtain ⟨i, hi⟩ := hc₁ a ⟨ha, hq⟩
      exact ⟨⟨i.val, by have := i.isLt; omega⟩, by rw [finAppend_left]; exact hi⟩
    · obtain ⟨i, hi⟩ := hc₂ a ⟨ha, hq⟩
      exact ⟨⟨n₁ + i.val, by have := i.isLt; omega⟩, by rw [finAppend_right]; exact hi⟩

/-- **One class lies in one part** (support; ledger S0.psh): if the whole has exactly one class,
one part has it and the other none. -/
theorem ClassCount.one_cases {α : Type} {P Q₁ Q₂ : α → Prop} {r : α → α → Prop}
    (hdisj : ∀ a, P a → Q₁ a → Q₂ a → False)
    (hinv : ∀ a b, P a → P b → r a b → (Q₁ a ↔ Q₁ b) ∧ (Q₂ a ↔ Q₂ b))
    (hcov : ∀ a, P a → Q₁ a ∨ Q₂ a) (h : ClassCount P r 1) :
    (ClassCount (fun a => P a ∧ Q₁ a) r 1 ∧ ClassCount (fun a => P a ∧ Q₂ a) r 0) ∨
      (ClassCount (fun a => P a ∧ Q₁ a) r 0 ∧ ClassCount (fun a => P a ∧ Q₂ a) r 1) := by
  obtain ⟨rep, hp, -, hc⟩ := h
  have hi0 : ∀ i : Fin 1, i = ⟨0, Nat.one_pos⟩ := fun i => Fin.ext (by have := i.isLt; omega)
  have h0 : ∀ a, P a → r a (rep ⟨0, Nat.one_pos⟩) := fun a ha => by
    obtain ⟨i, hi⟩ := hc a ha
    rwa [hi0 i] at hi
  have hp0 := hp ⟨0, Nat.one_pos⟩
  have one : ∀ {Q : α → Prop}, Q (rep ⟨0, Nat.one_pos⟩) → ClassCount (fun a => P a ∧ Q a) r 1 :=
    fun hq => ⟨rep, fun i => by rw [hi0 i]; exact ⟨hp0, hq⟩,
      fun i j _ => (hi0 i).trans (hi0 j).symm, fun a ha => ⟨⟨0, Nat.one_pos⟩, h0 a ha.1⟩⟩
  rcases hcov _ hp0 with hq | hq
  · refine .inl ⟨one hq, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a ha => ?_⟩
    exact (hdisj _ hp0 hq ((hinv _ _ ha.1 hp0 (h0 a ha.1)).2.mp ha.2)).elim
  · refine .inr ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a ha => ?_⟩, one hq⟩
    exact (hdisj _ hp0 ((hinv _ _ ha.1 hp0 (h0 a ha.1)).1.mp ha.2) hq).elim

/-- **The pair's shadow classes are the union of those of the parts of a splitting** (support;
ledger S0.psh; plan §3, F3): if every correct saturated diagram lies in one of two disjoint sets of
skeleton vertices (`LinkDiagram.liesIn_or`: for instance a component and the rest), the counts add.
-/
theorem shadowClassCount_add (hs : OneSplit L M T) {C₁ C₂ : VertexLabel → Prop}
    (hdisj : ∀ V, C₁ V → C₂ V → False)
    (hcov : ∀ δ : PairDiagram L M T, δ.CorrectSaturated → δ.LiesIn C₁ ∨ δ.LiesIn C₂) {n₁ n₂ : Nat}
    (h₁ : ShadowClassCountIn L M T C₁ n₁) (h₂ : ShadowClassCountIn L M T C₂ n₂) :
    ShadowClassCount L M T (n₁ + n₂) :=
  ClassCount.add (fun δ _ h h' => δ.liesIn_disjoint hs hdisj h h')
    (fun _ _ _ _ ⟨i⟩ => ⟨i.liesIn_iff C₁, i.liesIn_iff C₂⟩) hcov h₁ h₂

/-- **The verdict, part by part** (support; ledger S0.psh; plan §3, F3): over a splitting of the
skeleton, the pair passes exactly when it is in the universe and one part has one shadow class and
the other none. -/
theorem pSh_iff_split (hs : OneSplit L M T) {C₁ C₂ : VertexLabel → Prop}
    (hdisj : ∀ V, C₁ V → C₂ V → False)
    (hcov : ∀ δ : PairDiagram L M T, δ.CorrectSaturated → δ.LiesIn C₁ ∨ δ.LiesIn C₂) :
    PSh L M T ↔ PairUniverse L M T ∧
      ((ShadowClassCountIn L M T C₁ 1 ∧ ShadowClassCountIn L M T C₂ 0) ∨
        (ShadowClassCountIn L M T C₁ 0 ∧ ShadowClassCountIn L M T C₂ 1)) := by
  have hd : ∀ δ : PairDiagram L M T, δ.CorrectSaturated → δ.LiesIn C₁ → δ.LiesIn C₂ → False :=
    fun δ _ h h' => δ.liesIn_disjoint hs hdisj h h'
  have hi : ∀ δ ε : PairDiagram L M T, δ.CorrectSaturated → ε.CorrectSaturated →
      ShadowEquiv L M T δ ε → (δ.LiesIn C₁ ↔ ε.LiesIn C₁) ∧ (δ.LiesIn C₂ ↔ ε.LiesIn C₂) :=
    fun _ _ _ _ ⟨i⟩ => ⟨i.liesIn_iff C₁, i.liesIn_iff C₂⟩
  constructor
  · rintro ⟨hU, h⟩
    exact ⟨hU, ClassCount.one_cases hd hi hcov h⟩
  · rintro ⟨hU, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact ⟨hU, ClassCount.add hd hi hcov h₁ h₂⟩
    · exact ⟨hU, ClassCount.add hd hi hcov h₁ h₂⟩

/-- **A component and the rest split the skeleton** (support; ledger S0.H3c): the shadow classes of
the pair are those of the component of `V₀` and those of the rest. Whether a skeleton vertex is in
the component is taken as decided, as it is by excluded middle. -/
theorem shadowClassCount_add_component (hs : OneSplit L M T) (hl : Labelled L M T)
    (V₀ : VertexLabel) (hdec : ∀ V, SkelJoined L M T V₀ V ∨ ¬ SkelJoined L M T V₀ V) {n₁ n₂ : Nat}
    (h₁ : ShadowClassCountIn L M T (SkelJoined L M T V₀) n₁)
    (h₂ : ShadowClassCountIn L M T (fun V => ¬ SkelJoined L M T V₀ V) n₂) :
    ShadowClassCount L M T (n₁ + n₂) :=
  shadowClassCount_add hs (fun _ h h' => h' h)
    (fun δ _ => δ.liesIn_or hs (fun _ _ adj h => h.trans (.step adj (.refl _)))
      (fun _ _ adj h h' => h (h'.trans (.step adj.symm (.refl _))))
      (fun k hk => let ⟨V, hV⟩ := hl k hk; ⟨V, hV, hdec V⟩)) h₁ h₂

/-- **An isolated skeleton vertex contributes one shadow class** (support; ledger S0.psh; plan §3,
F3): the diagrams on it are its stars alone, correct, saturated and of one shadow. -/
theorem shadowClassCountIn_isolated (hs : OneSplit L M T) {V : VertexLabel}
    (hiso : Isolated L M T V) (hV : SkelVertex L M T V) : ShadowClassCountIn L M T (· = V) 1 := by
  obtain ⟨k, hk, hkV⟩ := hV
  refine ⟨fun _ => LinkDiagram.single _ _ k hk,
    fun _ => ⟨single_correctSaturated_of_isolated hk hkV hiso, fun _ => ⟨V, hkV, rfl⟩⟩,
    fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun δ hδ => ⟨⟨0, Nat.one_pos⟩,
      shadowEquiv_of_isolated hs hiso ?_ ⟨⟨0, Nat.one_pos⟩, hkV⟩⟩⟩
  obtain ⟨W, hW, rfl⟩ := hδ.2 ⟨0, δ.connected.1⟩
  exact ⟨_, hW⟩

/-- **The verdict of a pair whose skeleton is a forest, component by component** (support; ledger
S0.psh; plan §3, F3; VH report l. 179): each component of a forest carries at most one shadow class
(`shadowEquiv_of_saturated`), so the pair passes exactly when its correct saturated diagrams all
lie in one component and there is one. A component whose stars give no correct saturated diagram
contributes nothing; an isolated one always contributes its stars' class
(`shadowClassCountIn_isolated`). Choice-free, with the stars labelled. -/
theorem pSh_iff_of_forest_of_labelled (hU : PairUniverseCore L M T) (hl : Labelled L M T)
    (hR : BundleRaysApart L M T) (hR' : BundleRaysReached L M T) (hF : SkeletonForest L M T) :
    PSh L M T ↔ ∃ V₀, (∃ δ : PairDiagram L M T, δ.CorrectSaturated ∧ δ.Covers V₀) ∧
      ∀ δ : PairDiagram L M T, δ.CorrectSaturated → ∀ V, δ.Covers V → SkelJoined L M T V₀ V := by
  have hs := hU.h3c.oneSplit
  constructor
  · rintro ⟨-, rep, hrep, -, hcov⟩
    obtain ⟨m₀⟩ := LinkDiagram.SkelMap.ofLabelled hl (rep ⟨0, Nat.one_pos⟩)
    refine ⟨m₀.vertex ⟨0, (rep ⟨0, Nat.one_pos⟩).connected.1⟩,
      ⟨_, hrep _, _, m₀.vertexLabel _⟩, fun δ hδ V hV => ?_⟩
    obtain ⟨i, ⟨iso⟩⟩ := hcov δ hδ
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    obtain ⟨v, hv⟩ := hV
    exact m₀.joined_of_covers hs _ ⟨_, (iso.vertexLabel v V).mp hv⟩
  · rintro ⟨V₀, ⟨δ₀, h₀, -⟩, hall⟩
    have hA := keyRaysApart_of_h3c hU.h3c hR
    have hK := keysReached_of_universe hU hR'
    have heq : ∀ δ ε : PairDiagram L M T, δ.CorrectSaturated → ε.CorrectSaturated →
        ShadowEquiv L M T δ ε := by
      intro δ ε hδ hε
      obtain ⟨mδ⟩ := LinkDiagram.SkelMap.ofLabelled hl δ
      obtain ⟨mε⟩ := LinkDiagram.SkelMap.ofLabelled hl ε
      exact shadowEquiv_of_saturated hU.h3c hA hK hF mδ mε hδ.2 hε.2
        ⟨⟨0, δ.connected.1⟩, ⟨0, ε.connected.1⟩,
          (hall δ hδ _ ⟨_, mδ.vertexLabel _⟩).symm.trans (hall ε hε _ ⟨_, mε.vertexLabel _⟩)⟩
    have hc : ShadowClassCount L M T 1 :=
      ⟨fun _ => δ₀, fun _ => h₀, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun δ hδ => ⟨⟨0, Nat.one_pos⟩, heq δ δ₀ hδ h₀⟩⟩
    exact ⟨⟨hU, 1, hc⟩, hc⟩

/-- **The verdict over a forest, component by component** (support; ledger S0.psh): as
`pSh_iff_of_forest_of_labelled`, with the stars labelled classically, so with `Classical.choice`.
-/
theorem pSh_iff_of_forest (hU : PairUniverseCore L M T) (hR : BundleRaysApart L M T)
    (hR' : BundleRaysReached L M T) (hF : SkeletonForest L M T) :
    PSh L M T ↔ ∃ V₀, (∃ δ : PairDiagram L M T, δ.CorrectSaturated ∧ δ.Covers V₀) ∧
      ∀ δ : PairDiagram L M T, δ.CorrectSaturated → ∀ V, δ.Covers V → SkelJoined L M T V₀ V :=
  pSh_iff_of_forest_of_labelled hU labelled_classical hR hR' hF

end Components

end TranscendentalSyntax.MLL.CaseTyped
