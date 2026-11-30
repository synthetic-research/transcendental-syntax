import Experiments.CaseTyped.Grounding

/-!
# R_c⁺: the skeleton, the tree lemma (H's T2) and components (F3)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is F3 of the R_c⁺ Lean plan
(issuecomment-7284732686, §0 Finding 3 and §3, "F: foundations"). This first part defines the
skeleton as a graph and proves the tree lemma, H's T2, with the hypotheses it needs; the module
docstring is completed with the rest of F3.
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

/-- **The tail of a traversal is the vertex of its first end** (support; no ledger item). -/
theorem dartTail_eq (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) :
    g.dartTail d = if d.2 then g.target d.1 else g.source d.1 := rfl

/-! ## Rays with partners -/

section Partners

variable {L : Location S}

/-- **`D_c` is symmetric** (support; ledger S0.duality). -/
theorem DualC.symm {x y : Term signature} (h : DualC L x y) : DualC L y x := by
  obtain ⟨b, ℓ, t, u, hx, hy, ht, hu, hc⟩ := h
  refine ⟨!b, ℓ, u, t, hy, ?_, hu, ht, hc.imp id LocalisedStellar.Unifiable.symm⟩
  rw [Bool.not_not]
  exact hx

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

/-- **Partners are symmetric** (support; ledger S0.H3c). -/
theorem PartnerC.symm {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) : PartnerC L X j q k p :=
  let ⟨x, y, hx, hy, hd⟩ := h
  ⟨y, x, hy, hx, hd.symm⟩

/-- **A ray with a partner is a site ray with a plain payload** (support; ledger S0.H3c). -/
theorem PartnerC.exists_siteRay {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) :
    ∃ b ℓ t, X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧ PlainTerm t := by
  obtain ⟨x, y, hx, -, b, ℓ, t, u, rfl, -, ht, -⟩ := h
  exact ⟨b, ℓ, t, hx, ht⟩

/-- **The ray at `(k, p)` of `X` has a partner under `D_c`** (support; ledger S0.H3c): it is an
edge end of `D_c[X]`, so a saturated diagram links it. -/
def HasPartner (L : Location S) (X : RawConstellation signature) (k p : Nat) : Prop :=
  ∃ j q, PartnerC L X k p j q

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

end TranscendentalSyntax.MLL.CaseTyped
