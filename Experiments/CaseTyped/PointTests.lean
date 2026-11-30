import Experiments.CaseTyped.Targets

/-!
# R_c⁺: tests with a `−` ray at the site, against points

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module begins the plan's `PointTests`
(issuecomment-7284732686, §5: IC1–IC2, tests against points) with the branch of Lemma B that the
review of #474 (issuecomment-7288615250, P1) separated: the tests with a `−` ray at the site. It
proves the target `negativeTestRejection` and the fixture `Fixtures.fixtureNegativeSingleton`, the
review's counterexample to the unrestricted Lemma B, both stated in `CaseTyped.Targets`. Lemma B
proper, for the tests with no `−` ray at the site (`lemmaB`), stays a target; it is IC1, in wave 2.

**What it proves.**
- `negativeTestRejection_holds`: at a single case-typed site `{o : τ}`, an interface test `T` with a
  `−` ray at `o` has no `+` ray at `o`, since the two would be dual under `D_c` and `T` has no
  internal links (`not_plus_of_minus`); and against every point `[−o(t)]` the shadow classes number
  at least two, so `P_sh` fails. No ray of `[−o(t)] ⊎ T` has a partner (`not_dualC_pair`): every
  site ray of either side is a `−` ray at `o`. So every diagram is one vertex with no edge
  (`LinkDiagram.edgeCount_eq_zero`, `LinkDiagram.noEdge`, `LinkDiagram.vertex_eq_of_noLink`), the
  one-vertex diagrams at the point's star and at a star of `T` are correct and saturated
  (`LinkDiagram.single`,
  `LinkDiagram.single_correctSaturated`), and a shadow isomorphism between edgeless diagrams keeps
  the label of their one vertex (`vertexLabelOf_iff_of_shadowIso`): no star of the union is an
  alternative (`not_altIn_pair`), so a star's label is the star itself
  (`vertexLabelOf_iff_of_noAlt`), and the two stars cannot share a class.
- `Fixtures.fixtureNegativeSingleton_holds`: the test `[−o(⋆)]` against the point `[−o(⋆)]` at
  `{o : 1}` is an interface test, the pair is in `PairUniverseCore` (H3_c vacuously: no ray has a
  partner), it has exactly two shadow classes, the two one-vertex diagrams (every correct saturated
  diagram is shadow-isomorphic to one of them, `shadowIsoSingle`), and the test is `~E` to no family
  of consumers with blank stars, since `~E` keeps the site rays with their signs
  (`hasSiteRay_of_erasedEquivalent`) and those families have no `−` ray
  (`not_hasSiteRay_false_consumers_blanks`).

**Choices made here.** None: these are proofs of the statements in `CaseTyped.Targets`, about its
definitions, unchanged.

**Axioms.** The proofs use no choice of their own. `~E` is defined through R00's `erasePlain` and
`forgetSite`, which decide with classical instances, so the fixture's last clause, and the fixture,
depend on `Classical.choice` through those definitions; `negativeTestRejection_holds` does not
mention `~E`.

**Ledger** (plan §4). Scope: base. Generated here: `negativeTestRejection_holds` (G0.lemmaB, given
S0.*). Calibration: `Fixtures.fixtureNegativeSingleton_holds` (G0.lemmaB). Support: the lemmas
above, on typed payloads (S0.sorts, S0.universe), links (S0.duality), diagrams and shadows (S0.psh),
and erasure (S0.interface). Supplied here: nothing.

**Imports.** `CaseTyped.Targets`, for the statements; through it the regime's definitions, and R00's
`HasSiteRay`, `siteRay_inj`, `oneRay_rayRef`, `rayRef_oneRay_union`, `hasSiteRay_keepRays_notPlain`
and `HasSiteRay.of_plainSite`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Typed rays at one case-typed site -/

/-- **The terms of a sort are plain** (support; ledger S0.sorts): they are built from variables and
the plain constructor symbols. -/
theorem InTWith.plainTerm {V : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) : PlainTerm t := by
  induction h with
  | var _ => exact .var _
  | unit => exact plainTerm_ctorTerm (plainTerm_branchTerm _)
  | inl _ ih => exact plainTerm_ctorTerm ih
  | inr _ ih => exact plainTerm_ctorTerm ih
  | pair _ _ ih₁ ih₂ => exact plainTerm_ctorTerm (plainTerm_dot ih₁ ih₂)
  | base _ ih => exact plainTerm_ctorTerm (plainTerm_argsTerm _ ih)

/-- **A ray of a typed constellation is typed** (support; ledger S0.universe), under its star's sort
context. -/
theorem Typed.rayTyped {L : Location S} {Φ : RawConstellation signature} (h : Typed S L Φ)
    {k p : Nat} {x : Term signature} (hx : Φ.rayRef k p = some x) : ∃ Γ, RayTyped S L Γ x := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨Γ, hΓ⟩ := h k ⟨r.count, r.star⟩ r.found
  exact ⟨Γ, hΓ r.index⟩

/-- **A site ray of a constellation typed at `{o : τ}` is at `o`, with a payload in `T_τ`**
(support; ledger S0.universe). -/
theorem siteRay_of_typed_single {o : StableSite} {τ : CaseSort S.Base}
    {Φ : RawConstellation signature} (h : Typed S (Location.single o τ) Φ) {k p : Nat} {b : Bool}
    {ℓ : StableSite} {u : Term signature}
    (hx : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u)) : ℓ = o ∧ ∃ Γ, InT S Γ τ u := by
  obtain ⟨Γ, hΓ⟩ := h.rayTyped hx
  rcases hΓ with ⟨b', ℓ', u', he, hsite, hsort⟩ | hpad
  · obtain ⟨-, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    have hℓ : ℓ = o := hsite
    subst hℓ
    have hτ : (Location.single ℓ τ).sortAt ℓ = some τ := ite_eq_left rfl
    rcases hsort with ⟨τ', hτ', hin⟩ | ⟨hnone, -⟩
    · rw [hτ] at hτ'
      cases hτ'
      exact ⟨rfl, Γ, hin⟩
    · rw [hτ] at hnone
      cases hnone
  · exact absurd hpad.1 LocalisedStellar.siteRay_not_plain

/-- **A test at `{o : τ}` with a `−` ray at `o` has no `+` ray there** (support; ledger S0.duality):
the two would be dual under `D_c`, at a case-typed site, and a test has no internal links. -/
theorem not_plus_of_minus {o : StableSite} {τ : CaseSort S.Base} {T : RawConstellation signature}
    (hT : TestUniverse (Location.single o τ) T) (hm : LocalisedStellar.HasSiteRay T false o) :
    ¬ LocalisedStellar.HasSiteRay T true o := by
  rintro ⟨j, q, u, hu⟩
  obtain ⟨k, p, t, ht⟩ := hm
  obtain ⟨-, Γu, hinu⟩ := siteRay_of_typed_single hT.1.1 hu
  obtain ⟨-, Γt, hint⟩ := siteRay_of_typed_single hT.1.1 ht
  exact hT.2 j q k p _ _ hu ht
    ⟨true, o, u, t, rfl, rfl, InTWith.plainTerm hinu, InTWith.plainTerm hint,
      .inl ⟨τ, rfl, ite_eq_left rfl⟩⟩

/-- **No `+` site ray in `[−o(t)] ⊎ T`** (support; ledger S0.duality), when `T`, typed at
`{o : τ}`, has no `+` ray at `o`. -/
theorem not_plus_pair {o : StableSite} {τ : CaseSort S.Base} {t : Term signature}
    {T : RawConstellation signature} (hT : Typed S (Location.single o τ) T)
    (hp : ¬ LocalisedStellar.HasSiteRay T true o) {k p : Nat} {ℓ : StableSite} {u : Term signature}
    (h : (pairUnion (point o t) T).rayRef k p = some (LocalisedStellar.siteRay true ℓ u)) :
    False := by
  rcases LocalisedStellar.rayRef_oneRay_union h with ⟨-, -, he⟩ | ⟨-, hk⟩
  · exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1
  · obtain ⟨rfl, -⟩ := siteRay_of_typed_single hT hk
    exact hp ⟨_, _, _, hk⟩

/-- **No two rays of `[−o(t)] ⊎ T` are dual under `D_c`** (support; ledger S0.duality), when `T`,
typed at `{o : τ}`, has no `+` ray at `o`: one of two dual site rays is a `+` ray. -/
theorem not_dualC_pair {o : StableSite} {τ : CaseSort S.Base} {t : Term signature}
    {T : RawConstellation signature} (hT : Typed S (Location.single o τ) T)
    (hp : ¬ LocalisedStellar.HasSiteRay T true o) {k p j q : Nat} {x y : Term signature}
    (hx : (pairUnion (point o t) T).rayRef k p = some x)
    (hy : (pairUnion (point o t) T).rayRef j q = some y) :
    ¬ DualC (Location.single o τ) x y := by
  rintro ⟨b, ℓ, t₁, u₁, rfl, rfl, -⟩
  cases b with
  | true => exact not_plus_pair hT hp hx
  | false => exact not_plus_pair hT hp hy

/-- **No star of `[−o(t)] ⊎ T` is an alternative** (support; ledger S0.H3c), when `T`, typed at
`{o : τ}`, has no `+` ray at `o`: an alternative holds a `+` ray. -/
theorem not_altIn_pair {o : StableSite} {τ : CaseSort S.Base} {t : Term signature}
    {T : RawConstellation signature} (hT : Typed S (Location.single o τ) T)
    (hp : ¬ LocalisedStellar.HasSiteRay T true o) (k : Nat) (d : StableSite) :
    ¬ AltIn (Location.single o τ) (point o t) T k d := by
  rintro (⟨-, -, ⟨q, u, hq⟩, -⟩ | ⟨-, -, ⟨q, u, hq⟩, -⟩)
  · obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef hq
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1
  · obtain ⟨rfl, -⟩ := siteRay_of_typed_single hT hq
    exact hp ⟨_, _, _, hq⟩

/-! ## Diagrams with no link -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **With no link, a diagram has no edge** (support; ledger S0.psh). -/
theorem edgeCount_eq_zero (hR : LinkEdge X R → False) (δ : LinkDiagram X R) :
    δ.graph.edgeCount = 0 :=
  Nat.eq_zero_of_not_pos fun hpos => hR (δ.map.edge ⟨0, hpos⟩)

/-- **With no link, a diagram has no edge to name** (support; ledger S0.psh). -/
theorem noEdge (hR : LinkEdge X R → False) (δ : LinkDiagram X R) (e : Fin δ.graph.edgeCount) :
    False :=
  Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt (edgeCount_eq_zero hR δ))

/-- **With no link, a diagram has one vertex** (support; ledger S0.psh): it is connected and has no
edge. -/
theorem vertex_eq_of_noLink (hR : LinkEdge X R → False) (δ : LinkDiagram X R)
    (u v : Fin δ.graph.vertexCount) : u = v :=
  δ.connected.vertex_eq_of_edgeless (edgeCount_eq_zero hR δ) u v

/-- **The diagram of one star, with no edge** (support; ledger S0.psh): one vertex, at the star `k`
of `X`. -/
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

/-- **With no link, the diagram of one star is correct and saturated** (support; ledger S0.psh): it
has no equation, and no port is linkable. -/
theorem single_correctSaturated (hR : LinkEdge X R → False) (k : Nat) (hk : Occurs X k) :
    (single X R k hk).CorrectSaturated :=
  ⟨⟨fun v x => .var v x, fun e => e.elim0⟩, fun _ ⟨_, d, _⟩ => (hR d).elim⟩

end LinkDiagram

/-! ## Shadows of edgeless diagrams -/

section Shadows

variable {L : Location S} {M T : RawConstellation signature}

/-- **A shadow isomorphism of edgeless diagrams keeps the label of their one vertex** (support;
ledger S0.psh). -/
theorem vertexLabelOf_iff_of_shadowIso (hR : LinkEdge (pairUnion M T) (DualC L) → False)
    {δ ε : PairDiagram L M T} (i : ShadowIso L M T δ ε) (v : Fin δ.graph.vertexCount)
    (w : Fin ε.graph.vertexCount) (lab : VertexLabel) :
    VertexLabelOf L M T (δ.map.vertex v) lab ↔ VertexLabelOf L M T (ε.map.vertex w) lab := by
  rw [LinkDiagram.vertex_eq_of_noLink hR ε w (i.vertex.forward v)]
  exact i.vertexLabel v lab

/-- **The label of a star that is no alternative is the star** (support; ledger S0.psh). -/
theorem vertexLabelOf_iff_of_noAlt {k : Nat} (h : ∀ d, ¬ AltIn L M T k d) (lab : VertexLabel) :
    VertexLabelOf L M T k lab ↔ lab = .star k := by
  constructor
  · rintro (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (h d hd).elim
    · rfl
  · rintro rfl
    exact .inr ⟨fun ⟨d, hd⟩ => h d hd, rfl⟩

/-- **Two edgeless diagrams whose stars are no alternatives share a shadow only at one star**
(support; ledger S0.psh). -/
theorem star_eq_of_shadowIso (hR : LinkEdge (pairUnion M T) (DualC L) → False)
    (hA : ∀ k d, ¬ AltIn L M T k d) {δ ε : PairDiagram L M T} (i : ShadowIso L M T δ ε)
    (v : Fin δ.graph.vertexCount) (w : Fin ε.graph.vertexCount) :
    δ.map.vertex v = ε.map.vertex w := by
  have h := (vertexLabelOf_iff_of_shadowIso hR i v w (.star (δ.map.vertex v))).mp
    ((vertexLabelOf_iff_of_noAlt (hA _) _).mpr rfl)
  have h' := (vertexLabelOf_iff_of_noAlt (hA _) _).mp h
  injection h'

/-- **An edgeless diagram is shadow-isomorphic to the diagram of its star** (support; ledger
S0.psh). -/
def shadowIsoSingle (hR : LinkEdge (pairUnion M T) (DualC L) → False)
    (δ : PairDiagram L M T) (v₀ : Fin δ.graph.vertexCount) (k : Nat) (hk : Occurs (pairUnion M T) k)
    (hv : δ.map.vertex v₀ = k) : ShadowIso L M T δ (LinkDiagram.single _ _ k hk) where
  vertex :=
    { forward := fun _ => ⟨0, Nat.one_pos⟩
      backward := fun _ => v₀
      leftInv := fun x => LinkDiagram.vertex_eq_of_noLink hR δ v₀ x
      rightInv := fun y => Fin.ext (Nat.lt_one_iff.mp y.isLt).symm }
  edge :=
    { forward := fun e => (LinkDiagram.noEdge hR δ e).elim
      backward := fun e => e.elim0
      leftInv := fun e => (LinkDiagram.noEdge hR δ e).elim
      rightInv := fun e => e.elim0 }
  vertexLabel := fun v lab => by
    show VertexLabelOf L M T (δ.map.vertex v) lab ↔ VertexLabelOf L M T k lab
    rw [LinkDiagram.vertex_eq_of_noLink hR δ v v₀, hv]
  edgeEnds := fun e => (LinkDiagram.noEdge hR δ e).elim

end Shadows

/-! ## The negative-test rejection -/

/-- **IC1's other branch, proved** (generated; ledger G0.lemmaB, given S0.*): at `{o : τ}`, a test
of the universe with a `−` ray at `o` has no `+` ray there, and every point fails it, with at least
two shadow classes (`negativeTestRejection`). -/
theorem negativeTestRejection_holds : negativeTestRejection := by
  intro S τ o T hT hm
  have hp := not_plus_of_minus hT hm
  refine ⟨hp, fun Γ t _ => ?_⟩
  have hR : LinkEdge (pairUnion (point o t) T) (DualC (Location.single o τ)) → False :=
    fun d => not_dualC_pair hT.1.1 hp d.left.rayRef_eq d.right.rayRef_eq d.link
  have hA := not_altIn_pair (t := t) hT.1.1 hp
  obtain ⟨k, p, u, hku⟩ := hm
  have h₀ : Occurs (pairUnion (point o t) T) 0 :=
    RawConstellation.isSome_of_rayRef (LocalisedStellar.rayRef_oneRay_union_zero (Φ := T))
  have h₁ : Occurs (pairUnion (point o t) T) (2 * k + 1) :=
    LocalisedStellar.isSome_oneRay_union_odd (RawConstellation.isSome_of_rayRef hku)
  have count : ∀ n, ShadowClassCount (Location.single o τ) (point o t) T n → 2 ≤ n := by
    rintro n ⟨rep, -, -, hcover⟩
    obtain ⟨i₀, ⟨e₀⟩⟩ := hcover _ (LinkDiagram.single_correctSaturated hR 0 h₀)
    obtain ⟨i₁, ⟨e₁⟩⟩ := hcover _ (LinkDiagram.single_correctSaturated hR (2 * k + 1) h₁)
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hi : i₀ = i₁ := Fin.ext (by have := i₀.isLt; have := i₁.isLt; omega)
      subst hi
      have a := star_eq_of_shadowIso hR hA e₀ ⟨0, Nat.one_pos⟩ (e₀.vertex.forward ⟨0, Nat.one_pos⟩)
      have b := star_eq_of_shadowIso hR hA e₁ ⟨0, Nat.one_pos⟩ (e₀.vertex.forward ⟨0, Nat.one_pos⟩)
      have c : (0 : Nat) = 2 * k + 1 := a.trans b.symm
      omega
    · exact hn
  exact ⟨count, fun h => absurd (count 1 h.2) (by decide)⟩

/-! ## The negative singleton -/

/-- **`~E` keeps the site rays, with their signs** (support; ledger S0.interface): erasing the plain
rays keeps every site ray (R00's `hasSiteRay_keepRays_notPlain`), and the equivalence up to the
sites of plain rays keeps them (R00's `HasSiteRay.of_plainSite`). -/
theorem hasSiteRay_of_erasedEquivalent {Φ Φ' : RawConstellation signature}
    (h : LocalisedStellar.ErasedEquivalent Φ Φ') {s : Bool} {ℓ : StableSite}
    (hΦ : LocalisedStellar.HasSiteRay Φ s ℓ) : LocalisedStellar.HasSiteRay Φ' s ℓ :=
  LocalisedStellar.hasSiteRay_keepRays_notPlain.mp
    (LocalisedStellar.HasSiteRay.of_plainSite h
      (LocalisedStellar.hasSiteRay_keepRays_notPlain.mpr hΦ))

/-- **A ray of a list of stars is a ray of one of them** (support; ledger S0.interface). -/
theorem rayRef_ofList_mem {l : List (RawStar signature)} {j p : Nat} {x : Term signature}
    (h : (RawConstellation.ofList l).rayRef j p = some x) : ∃ s ∈ l, ∃ i : Fin s.1, s.2 i = x := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  exact ⟨⟨r.count, r.star⟩, List.mem_of_getElem? r.found, r.index, rfl⟩

/-- **Consumers with blank stars have no `−` ray** (support; ledger S0.pres): every ray of
`familyConsumers ℓ G ⊎ blanks k` is a consumer's `+` ray. -/
theorem not_hasSiteRay_false_consumers_blanks (ℓ o : StableSite) (G : GuardFamily S) (k : Nat) :
    ¬ LocalisedStellar.HasSiteRay ((familyConsumers ℓ G).disjointUnion (blanks k)) false o := by
  rintro ⟨j, p, u, h⟩
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · obtain ⟨s, hs, i, hi⟩ := rayRef_ofList_mem h
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hs
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj hi).1
  · obtain ⟨s, hs, i, -⟩ := rayRef_ofList_mem h
    obtain rfl := List.eq_of_mem_replicate hs
    exact i.elim0

namespace Fixtures

/-- **The point `[−o(⋆)]` is typed at `{o : 1}`** (calibration; ledger G0.lemmaB). -/
theorem typed_pointUnit : Typed genSignature locUnit pointUnit := by
  have hsort : locUnit.sortAt (rootSite 1) = some .one := by
    show (if rootSite 1 = rootSite 1 then some CaseSort.one else none) = some .one
    exact ite_eq_left rfl
  intro k s hs
  cases k with
  | zero =>
      cases hs
      exact ⟨fun _ => none, fun _ => .inl ⟨false, rootSite 1, unitTerm, rfl, rfl,
        .inl ⟨.one, hsort, InTWith.unit⟩⟩⟩
  | succ k => cases hs

/-- **The point `[−o(⋆)]` has no `+` ray** (calibration; ledger G0.lemmaB). -/
theorem not_plus_pointUnit : ¬ LocalisedStellar.HasSiteRay pointUnit true (rootSite 1) := by
  rintro ⟨k, p, u, h⟩
  obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef h
  exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1

/-- **The negative singleton, proved** (calibration; ledger G0.lemmaB; `fixtureNegativeSingleton`):
the review of #474's counterexample to the unrestricted Lemma B holds in Lean. -/
theorem fixtureNegativeSingleton_holds : fixtureNegativeSingleton := by
  have hU : UniverseOne locUnit pointUnit :=
    ⟨typed_pointUnit, 1, fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn
      simp at this
      omega⟩
  have hD : ∀ {k p j q : Nat} {x y : Term signature},
      (pairUnion pointUnit pointUnit).rayRef k p = some x →
      (pairUnion pointUnit pointUnit).rayRef j q = some y → ¬ DualC locUnit x y :=
    fun hx hy => not_dualC_pair typed_pointUnit not_plus_pointUnit hx hy
  have hR : LinkEdge (pairUnion pointUnit pointUnit) (DualC locUnit) → False :=
    fun d => hD d.left.rayRef_eq d.right.rayRef_eq d.link
  have hA : ∀ k d, ¬ AltIn locUnit pointUnit pointUnit k d :=
    not_altIn_pair typed_pointUnit not_plus_pointUnit
  have hNoAlt : ∀ k d, ¬ IsAlternative locUnit pointUnit k d := by
    rintro k d ⟨-, ⟨q, u, hq⟩, -⟩
    obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef hq
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1
  have hSplits : SplitsWellShaped locUnit pointUnit :=
    { oneGuard := fun k d h => (hNoAlt k d h).elim
      disjoint := fun k _ d h => (hNoAlt k d h).elim
      oneSplit := fun k d _ h => (hNoAlt k d h).elim
      even := fun k _ d _ _ h => (hNoAlt k d h).elim }
  have h₀ : Occurs (pairUnion pointUnit pointUnit) 0 :=
    RawConstellation.isSome_of_rayRef (LocalisedStellar.rayRef_oneRay_union_zero (Φ := pointUnit))
  have h₁ : Occurs (pairUnion pointUnit pointUnit) 1 :=
    LocalisedStellar.isSome_oneRay_union_odd (k := 0)
      (RawConstellation.isSome_of_rayRef (LocalisedStellar.rayRef_oneRay_union_zero
        (Φ := emptyConstellation signature)))
  refine ⟨⟨hU, fun k p j q x y hx hy => ?_⟩, ⟨hU, hU, ?_⟩, ?_, fun G k hE => ?_⟩
  · -- No two rays of the test are dual: both are `−o(⋆)`.
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hx
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hy
    rintro ⟨b, ℓ, t, u, he, he', -⟩
    have e₁ := (LocalisedStellar.siteRay_inj he).1
    have e₂ := (LocalisedStellar.siteRay_inj he').1
    subst e₁
    exact Bool.noConfusion e₂
  · -- H3_c, vacuously: no ray has a partner.
    exact
      { splitsMember := hSplits
        splitsTest := hSplits
        skeleton := fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, hx, hy, hd⟩ => (hD hx hy hd).elim
        oneRayPerStar := fun _ _ _ _ _ ⟨_, _, hx, hy, hd⟩ => (hD hx hy hd).elim }
  · -- Two shadow classes: the diagrams of the two stars, `0` the point's and `1` the test's.
    have hocc : ∀ i : Fin 2, Occurs (pairUnion pointUnit pointUnit) i.val := by
      rintro ⟨_ | _ | n, hn⟩
      · exact h₀
      · exact h₁
      · exact absurd hn (by omega)
    refine ⟨fun i => LinkDiagram.single _ _ i.val (hocc i),
      fun i => LinkDiagram.single_correctSaturated hR i.val (hocc i),
      fun i j ⟨e⟩ => Fin.ext (star_eq_of_shadowIso hR hA e ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩),
      fun δ _ => ?_⟩
    -- Every diagram is the diagram of its one star, `0` or `1`.
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    have hlt : δ.map.vertex v₀ < 2 := by
      rcases LocalisedStellar.isSome_oneRay_union (δ.map.vertexDefined v₀) with h0 | ⟨-, hsome⟩
      · omega
      · have := RawConstellation.ofList_isSome_iff.mp hsome
        simp at this
        omega
    exact ⟨⟨δ.map.vertex v₀, hlt⟩, ⟨shadowIsoSingle hR δ v₀ _ _ rfl⟩⟩
  · -- `~E` keeps the test's `−` ray, which no family of consumers with blanks has.
    exact not_hasSiteRay_false_consumers_blanks (rootSite 1) (rootSite 1) G k
      (hasSiteRay_of_erasedEquivalent hE ⟨0, 0, unitTerm, rfl⟩)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
