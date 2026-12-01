import Experiments.CaseTyped.PointTests
import Experiments.CaseTyped.Symmetry
import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the negations by role, and B18's test families

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. The review of #474 (issuecomment-7288615250, its P1 gate
requirement) asked that the role swaps of the transported sequent convention be explicit targets;
`CaseTyped.Targets` states them. This module proves what they need that holds by the definitions
alone, with no symmetry of `P_sh`, and then, with the symmetry (`pshSymm_holds`, in
`CaseTyped.Symmetry`), the role swaps at a case-typed literal: B18's test families, by the route of
the re-review of #477 (issuecomment-7290506708, §2).

**What it proves, by the definitions alone.**
- `polarGalois_holds`: the negations by role, `testsOf` and `membersOf`, form a Galois connection
  between the members' and the tests' universes, each into its own codomain, with idempotent
  closures (`polarGalois`). It is a fact about any relation between two universes: no symmetry.
- `parC_iff`: `parC`'s second closure changes nothing once the unions of the operands' tests are
  tests at the union location, which is how R00's local par reads: the members orthogonal to every
  union of a test of each operand. The roles are kept: the inner `membersOf` takes tests.
- `formulaLocation_dual`: a formula and its dual have one location, the location of
  `interpDualC`.
- `testsC_negAtom_iff`: the tests of a negative case-typed literal are the co-points of its type, by
  the definitions: the third clause of `b18TestFamilies`.
- `arrowSequentTests_of_b18TestFamilies`: the sequent-test characterisation follows from B18's
  families, by the definition of `placedTestsC`.

**What it proves with the symmetry of `P_sh`: B18's families** (`b18TestFamilies_holds`, and so
`arrowSequentTests_holds`), at `{o : τ}` with the base sorts inhabited, by the review's route:
- (a) the closed points are members of `⟦τ⟧`, by the Galois connection (`caseType_of_basisPoints`);
- (b) the generic consumer `ε = [+o(X)]` passes every point of `T_τ` (`psh_point_discardStar`), a
  one-edge calibration: `[−o(t)] ⊎ [+o(X)]` is in the pair's universe
  (`pairUniverseCore_point_discardStar`), and its saturated diagrams all have the shadow of its one
  edge (`shadowEquiv_pointConsumerDiagram`), which is correct and saturated; so `ε` is a test of the
  basis (`discardStar_testsOf_basis`);
- (c) `ε` is a co-point, by the triple-polar identity (`discardStar_coPoints`);
- (d) no member of `⟦τ⟧` has an internal link (`noInternalLinks_of_caseType`): a link would give one
  of its rays two partners, `ε`'s ray and its own, with skeleton keys on the two sides, against
  H3_c (ii) (`not_h3c_of_internalLink`);
- (e) no member of `Xᵢ = ⟦τ⟧^⊥` has an internal link (`noInternalLinks_of_membersOf_caseType`), by
  the same lemma against a closed point, which inhabited sorts give;
- (f) so `Xᵢ`, a set of members, is the set of co-points, by the symmetry; and the tests of `Xᵢ` are
  the members of `⟦τ⟧`, by the symmetry and the Galois identity.

**What stays a target.** `interpDualC` and `testsDualC`, for every formula: an open research target
(the re-review of #477, §2, P2). No proof here uses them, or builds a probe from them.

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Behaviours` and
`CaseTyped.Shadows`, unchanged. The route's steps hold as the review states them; the proof of (d)
reads `ε`'s membership in the tests of `⟦τ⟧` from (c), as the review does, though (b) gives it
directly.

**Ledger** (plan §4). Scope: base. Generated here: `polarGalois_holds`, `testsC_negAtom_iff`,
`b18TestFamilies_holds` and `arrowSequentTests_holds` (G0.roles). Support: `parC_iff`,
`formulaLocation_dual`, `literalLocation_eq`, `formulaLocation_literal` and
`arrowSequentTests_of_b18TestFamilies` (S0.sequent, G0.roles); steps (a)–(e) (G0.roles); and the
lemmas on `[−o(t)] ⊎ [+o(g)]`, on typing (S0.universe, S0.interface), links (S0.duality), the
skeleton (S0.H3c) and diagrams (S0.psh). Supplied here: nothing. No proof uses the axiom of choice:
where a skeleton key needs a case split on whether a star is an alternative, the goal is `False`,
and the split is taken under a double negation.

**Imports.** `CaseTyped.Targets`, for the statements; `CaseTyped.Symmetry`, for `pshSymm_holds`;
`CaseTyped.PointTests`, for its lemmas on typed rays (`siteRay_of_typed_single`,
`InTWith.plainTerm`); through them the regime's definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The Galois connection by role -/

/-- **The negations by role form a Galois connection, with their own codomains** (generated; ledger
G0.roles, given S0.interface and S0.psh): `polarGalois`, for any relation between the two
universes, so with no symmetry of `P_sh`. -/
theorem polarGalois_holds : polarGalois := by
  intro S L
  refine ⟨fun _ _ h => h.1, fun _ _ h => h.1, fun A B hA hB => ⟨?_, ?_⟩, fun A hA T => ⟨?_, ?_⟩,
    fun B hB M => ⟨?_, ?_⟩⟩
  · intro h T hT
    exact ⟨hB T hT, fun M hM => (h M hM).2 T hT⟩
  · intro h M hM
    exact ⟨hA M hM, fun T hT => (h T hT).2 M hM⟩
  · intro h
    exact ⟨h.1, fun M hM => h.2 M ⟨hA M hM, fun T' hT' => hT'.2 M hM⟩⟩
  · intro h
    exact ⟨h.1, fun M hM => hM.2 T h⟩
  · intro h
    exact ⟨h.1, fun T hT => h.2 T ⟨hB T hT, fun M' hM' => hM'.2 T hT⟩⟩
  · intro h
    exact ⟨h.1, fun T hT => hT.2 M h⟩

/-- **`parC`'s second closure changes nothing** (support; ledger S0.sequent): once every union of a
test of `A` at `L₁` with a test of `B` at `L₂` is a test at `L₁ ∪ L₂`, as for the operands of a
formula, whose sites are apart, `parC L₁ L₂ A B` is the set of members orthogonal to every such
union: R00's local par, with the roles kept (`polarGalois_holds`, its last clause). -/
theorem parC_iff {L₁ L₂ : Location S} {A B : PreBehaviour signature}
    (h : ∀ T₁ T₂, testsOf L₁ A T₁ → testsOf L₂ B T₂ →
      TestUniverse (L₁.union L₂) (T₁.disjointUnion T₂))
    (M : RawConstellation signature) :
    parC L₁ L₂ A B M ↔ membersOf (L₁.union L₂) ((testsOf L₁ A).pretensor (testsOf L₂ B)) M :=
  (polarGalois_holds S (L₁.union L₂)).2.2.2.2 _
    (by rintro _ ⟨T₁, T₂, h₁, h₂, rfl⟩; exact h T₁ T₂ h₁ h₂) M

/-! ## Locations -/

/-- **A formula and its dual have one location** (support; ledger S0.sequent), as their sites
(R00's `formulaSites_dual`). -/
theorem formulaLocation_dual (κ : Nat → Option (CaseSort S.Base)) :
    ∀ (C : Formula) (w : SequentVertex), formulaLocation κ C.dual w = formulaLocation κ C w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      show (formulaLocation κ a.dual (child w .left)).union
          (formulaLocation κ b.dual (child w .right)) = _
      rw [formulaLocation_dual κ a, formulaLocation_dual κ b]
      rfl
  | .par a b, w => by
      show (formulaLocation κ a.dual (child w .left)).union
          (formulaLocation κ b.dual (child w .right)) = _
      rw [formulaLocation_dual κ a, formulaLocation_dual κ b]
      rfl

/-- **The location of a case-typed literal is its type's** (support; ledger S0.sequent):
`literalLocation κ i ℓ = {ℓ : τ}` when `κ i = some τ`. -/
theorem literalLocation_eq {κ : Nat → Option (CaseSort S.Base)} {i : Nat} {τ : CaseSort S.Base}
    (hκ : κ i = some τ) (ℓ : StableSite) : literalLocation κ i ℓ = Location.single ℓ τ := by
  unfold literalLocation Location.single
  rw [hκ]

/-- **The location of a case-typed literal formula is its type's** (support; ledger S0.sequent):
`formulaLocation κ (.negAtom i) w = {w : τ}` when `κ i = some τ`, and so for `.atom i`. -/
theorem formulaLocation_literal {κ : Nat → Option (CaseSort S.Base)} {i : Nat}
    {τ : CaseSort S.Base} (hκ : κ i = some τ) (w : SequentVertex) :
    formulaLocation κ (.atom i) w = Location.single (.address w) τ ∧
      formulaLocation κ (.negAtom i) w = Location.single (.address w) τ := by
  constructor <;>
  · show (⟨addressSite w, fun ℓ => if ℓ = .address w then κ i else none⟩ : Location S) = _
    unfold Location.single
    rw [hκ]
    rfl

/-! ## B18's families, what the definitions give -/

/-- **The tests of a negative case-typed literal are the co-points of its type** (generated; ledger
G0.roles, given S0.sequent and S0.pres): the third clause of `b18TestFamilies`, by the definitions,
with no symmetry of `P_sh`. -/
theorem testsC_negAtom_iff {κ : Nat → Option (CaseSort S.Base)} {i : Nat} {τ : CaseSort S.Base}
    (hκ : κ i = some τ) (w : SequentVertex) (T : RawConstellation signature) :
    testsC κ (.negAtom i) w T ↔ coPoints τ (.address w) T := by
  have hI : interpC κ (.negAtom i) w = caseType τ (.address w) := by
    show negLiteral κ i (.address w) = _
    unfold negLiteral
    rw [hκ]
  show testsOf (formulaLocation κ (.negAtom i) w) (interpC κ (.negAtom i) w) T ↔ _
  rw [(formulaLocation_literal hκ w).2, hI]
  rfl

/-- **The sequent-test characterisation follows from B18's families** (support; ledger G0.roles):
`placedTestsC` is the pre-tensor of its formulas' tests, ending with `∅`. -/
theorem arrowSequentTests_of_b18TestFamilies (h : b18TestFamilies) : arrowSequentTests := by
  intro S κ a b A B hS ha hb T
  have hA := (h S κ a A (0, []) hS ha).2.1
  have hB := (h S κ b B (1, []) hS hb).2.2
  constructor
  · rintro ⟨P, R, hP, ⟨Q, E, hQ, hE, rfl⟩, rfl⟩
    refine ⟨P, Q, (hA P).mp hP, (hB Q).mp hQ, ?_⟩
    rw [hE]
  · rintro ⟨P, Q, hP, hQ, rfl⟩
    exact ⟨P, Q.disjointUnion (emptyConstellation signature), (hA P).mpr hP,
      ⟨Q, _, (hB Q).mpr hQ, rfl, rfl⟩, rfl⟩

/-! ## A point against a consumer: the one-edge calibration -/

section OneEdge

variable {L : Location S} {o : StableSite} {t g : Term signature}

/-- **The rays of `[−o(t)] ⊎ [+o(g)]`** (support; ledger S0.pres): `−o(t)` at `(0, 0)` and
`+o(g)` at `(1, 0)`. -/
theorem rayRef_point_consumer {n p : Nat} {x : Term signature}
    (h : (pairUnion (point o t) (consumer o g)).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false o t) ∨
      (n = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o g) :=
  LocalisedStellar.rayRef_oneRay_pair h

/-- **The stars of `[−o(t)] ⊎ [+o(g)]` are `0` and `1`** (support; ledger S0.pres). -/
theorem lt_two_of_occurs_point_consumer {n : Nat}
    (h : Occurs (pairUnion (point o t) (consumer o g)) n) : n < 2 := by
  have h' : (if n % 2 = 0 then point o t (n / 2) else consumer o g (n / 2)).isSome = true := h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h'
    have h₁ : n / 2 < 1 := RawConstellation.ofList_isSome_iff.mp h'
    omega
  · rw [ite_eq_right hn] at h'
    have h₁ : n / 2 < 1 := RawConstellation.ofList_isSome_iff.mp h'
    omega

/-- **No ray is linked with itself under `D_c`** (support; ledger S0.duality): a link joins opposite
signs. -/
theorem not_dualC_self {x : Term signature} : ¬ DualC L x x := by
  rintro ⟨b, ℓ, u, u', rfl, h, -⟩
  have hb := (LocalisedStellar.siteRay_inj h).1
  cases b <;> cases hb

/-- **The partners in `[−o(t)] ⊎ [+o(g)]`** (support; ledger S0.duality): the point's ray and the
consumer's, each the other's. -/
theorem partnerC_point_consumer {k p j q : Nat}
    (h : PartnerC L (pairUnion (point o t) (consumer o g)) k p j q) :
    p = 0 ∧ q = 0 ∧ ((k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0)) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases rayRef_point_consumer hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases rayRef_point_consumer hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd hd not_dualC_self
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · exact absurd hd not_dualC_self

/-- **The links of `[−o(t)] ⊎ [+o(g)]`** (support; ledger S0.psh): between the point's star and the
consumer's, at the position of their one ray. -/
theorem linkEdge_point_consumer (d : LinkEdge (pairUnion (point o t) (consumer o g)) (DualC L)) :
    d.left.index.val = 0 ∧ d.right.index.val = 0 ∧
      ((d.source = 0 ∧ d.target = 1) ∨ (d.source = 1 ∧ d.target = 0)) :=
  partnerC_point_consumer ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩

/-- **No star of `[−o(t)] ⊎ [+o(g)]` is an alternative** (support; ledger S0.H3c): the point holds
no `+` ray, and the consumer is one star. -/
theorem not_altIn_point_consumer (k : Nat) (d : StableSite) :
    ¬ AltIn L (point o t) (consumer o g) k d := by
  rintro (⟨-, -, ⟨q, u, hq⟩, -⟩ | ⟨-, -, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩)
  · obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef hq
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1
  · obtain ⟨h₁, -, -⟩ := LocalisedStellar.oneRay_rayRef hq
    obtain ⟨h₂, -, -⟩ := LocalisedStellar.oneRay_rayRef hq'
    exact hk' (h₂.trans h₁.symm)

/-- **A constellation with no alternative has well-shaped splits** (support; ledger S0.H3c): every
clause is about alternatives. -/
theorem splitsWellShaped_of_noAlt {Φ : RawConstellation signature}
    (h : ∀ k d, ¬ IsAlternative L Φ k d) : SplitsWellShaped L Φ where
  oneGuard k d hk := (h k d hk).elim
  disjoint k _ d hk := (h k d hk).elim
  oneSplit k d _ hk := (h k d hk).elim
  even k _ d _ _ hk := (h k d hk).elim

/-- **H3_c holds on `([−o(t)], [+o(g)])`** (support; ledger S0.H3c): no star is an alternative, and
the one partner of each ray is the other ray. -/
theorem h3c_point_consumer : H3c L (point o t) (consumer o g) := by
  have hskel : ∀ {k p : Nat} {K : SkelKey}, SkelOf L (point o t) (consumer o g) k p K →
      K = .ray k p := by
    rintro k p K (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (not_altIn_point_consumer k d hd).elim
    · rfl
  refine ⟨splitsWellShaped_of_noAlt ?_, splitsWellShaped_of_noAlt ?_, ?_, ?_⟩
  · rintro k d ⟨-, ⟨q, u, hq⟩, -⟩
    obtain ⟨-, -, he⟩ := LocalisedStellar.oneRay_rayRef hq
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj he).1
  · rintro k d ⟨-, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩
    obtain ⟨h₁, -, -⟩ := LocalisedStellar.oneRay_rayRef hq
    obtain ⟨h₂, -, -⟩ := LocalisedStellar.oneRay_rayRef hq'
    exact hk' (h₂.trans h₁.symm)
  · intro k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj'
    obtain ⟨ek, -⟩ := SkelKey.ray.inj ((hskel hk).symm.trans (hskel hk'))
    obtain ⟨-, hq, hkj⟩ := partnerC_point_consumer hp
    obtain ⟨-, hq', hkj'⟩ := partnerC_point_consumer hp'
    have hjj : j = j' := by omega
    rw [hskel hj, hskel hj', hjj, hq, hq']
  · intro k p j q q' hp hp'
    exact (partnerC_point_consumer hp).2.1.trans (partnerC_point_consumer hp').2.1.symm

/-- **A point of `T_τ` is typed at `{o : τ}`** (support; ledger S0.universe). -/
theorem typed_point {τ : CaseSort S.Base} {Γ : SortCtx S} (h : InT S Γ τ t) :
    Typed S (Location.single o τ) (point o t) := by
  intro k s hs
  cases k with
  | zero =>
      cases hs
      exact ⟨Γ, fun _ => .inl ⟨false, o, t, rfl, rfl, .inl ⟨τ, ite_eq_left rfl, h⟩⟩⟩
  | succ k => cases hs

/-- **A point of `T_τ` is in the universe at `{o : τ}`** (support; ledger S0.universe): typed, with
one star. -/
theorem universeOne_point {τ : CaseSort S.Base} {Γ : SortCtx S} (h : InT S Γ τ t) :
    UniverseOne (Location.single o τ) (point o t) :=
  ⟨typed_point h, 1, fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega⟩

/-- **The generic consumer `ε = [+o(X)]` is typed at `{o : τ}`**, when `τ` is inhabited (support;
ledger S0.universe): `X` takes the sort `τ`, which Z2 asks to be inhabited. -/
theorem typed_discardStar {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    Typed S (Location.single o τ) (discardStar o) := by
  intro k s hs
  cases k with
  | zero =>
      cases hs
      exact ⟨fun _ => some τ, fun _ => .inl ⟨true, o, X, rfl, rfl,
        .inl ⟨τ, ite_eq_left rfl, InTWith.var ⟨rfl, hτ⟩⟩⟩⟩
  | succ k => cases hs

/-- **`ε` is an interface test at `{o : τ}`**, when `τ` is inhabited (support; ledger
S0.interface): typed, with one star, and its one ray is linked with no ray of `ε`. -/
theorem testUniverse_discardStar {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    TestUniverse (Location.single o τ) (discardStar o) := by
  refine ⟨⟨typed_discardStar hτ, 1, fun n hn => ?_⟩, fun k p j q x y hx hy => ?_⟩
  · have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hx
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hy
    exact not_dualC_self

/-- **`([−o(t)], ε)` is in the pair's universe, without its finiteness clause**, for `t ∈ T_τ` with
`τ` inhabited (support; ledger S0.universe). -/
theorem pairUniverseCore_point_discardStar {τ : CaseSort S.Base} (hτ : SortInhabited S τ)
    {Γ : SortCtx S} (h : InT S Γ τ t) :
    PairUniverseCore (Location.single o τ) (point o t) (discardStar o) :=
  ⟨universeOne_point h, (testUniverse_discardStar hτ).1, h3c_point_consumer⟩

/-- **The link of `[−o(t)] ⊎ [+o(g)]`** (support; ledger S0.psh): from the point's ray to the
consumer's. -/
def pointConsumerLink
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o g)) :
    LinkEdge (pairUnion (point o t) (consumer o g)) (DualC L) where
  source := 0
  target := 1
  left := ⟨1, fun _ => LocalisedStellar.siteRay false o t, rfl, ⟨0, Nat.one_pos⟩⟩
  right := ⟨1, fun _ => LocalisedStellar.siteRay true o g, rfl, ⟨0, Nat.one_pos⟩⟩
  link := hlink

private theorem fin_two_cases (v : Fin 2) : v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ := by
  obtain ⟨_ | _ | n, h⟩ := v
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd h (by omega)

/-- **The one-edge diagram of `[−o(t)] ⊎ [+o(g)]`** (support; ledger S0.psh): the point's star at
vertex `0` and the consumer's at vertex `1`, joined by their link. -/
def pointConsumerDiagram
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o g)) :
    PairDiagram L (point o t) (consumer o g) where
  graph := ⟨2, 1, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  map :=
    { vertex := fun v => v.val
      vertexDefined := fun v => by
        rcases fin_two_cases v with rfl | rfl <;> rfl
      edge := fun _ => pointConsumerLink hlink
      preservesSource := fun _ => rfl
      preservesTarget := fun _ => rfl }
  connected := ⟨by decide, fun u v => by
    rcases fin_two_cases u with rfl | rfl <;> rcases fin_two_cases v with rfl | rfl
    · exact .refl _
    · exact .step ⟨0, Nat.one_pos⟩ (.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step ⟨0, Nat.one_pos⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayInjective := fun e f b c h => by
    have he : e.val < 1 := e.isLt
    have hf : f.val < 1 := f.isLt
    refine ⟨Fin.ext (by omega), ?_⟩
    cases b <;> cases c
    · rfl
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.zero_ne_one
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.one_ne_zero
    · rfl

/-- **The ports of the one-edge diagram** (support; ledger S0.psh): its edge's source end at vertex
`0` and its target end at vertex `1`, both at position `0`. -/
theorem pointConsumerDiagram_endPort
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o g))
    (e : Fin (pointConsumerDiagram hlink).graph.edgeCount) (b : Bool) :
    ((pointConsumerDiagram hlink).map.endPort e b).vertex.val = cond b 1 0 ∧
      ((pointConsumerDiagram hlink).map.endPort e b).position = 0 := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- **A substitution that fixes the variables of one vertex fixes the terms there** (support; ledger
S0.psh). -/
theorem subst_fromTerm_of_fix {ι : Type} {θ : ι → Nat → ScopedTerm signature ι} {v : ι}
    (h : ∀ x, θ v x = .var v x) (s : Term signature) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm v s) = ScopedTerm.fromTerm v s := by
  induction s with
  | var x => exact h x
  | app head args ih =>
      show ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm v (args i))
      exact congrArg _ (funext ih)

/-- **The one-edge diagram of `[−o(t)] ⊎ [+o(X)]` is correct** (support; ledger S0.psh): its one
equation, between `t` at the point's vertex and `X` at the consumer's, is solved by sending that `X`
to `t` and fixing the point's vertex. -/
theorem pointConsumerDiagram_correct
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o X)) :
    (pointConsumerDiagram hlink).Correct := by
  let θ : Fin 2 → Nat → ScopedTerm signature (Fin 2) := fun v x =>
    if v.val = 0 then .var v x else ScopedTerm.fromTerm ⟨0, Nat.zero_lt_two⟩ (Term.underlying t)
  refine ⟨θ, fun _ => ?_⟩
  exact congrArg (ScopedTerm.app _) (funext fun _ =>
    subst_fromTerm_of_fix (θ := θ) (v := ⟨0, Nat.zero_lt_two⟩) (fun _ => rfl) _)

/-- **The one-edge diagram is saturated** (support; ledger S0.psh): both rays of the union end its
edge. -/
theorem pointConsumerDiagram_saturated
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o g)) :
    (pointConsumerDiagram hlink).Saturated := by
  rintro ⟨v, pos⟩ ⟨out, d, -, hpos⟩
  obtain ⟨hl, hr, -⟩ := linkEdge_point_consumer d
  have h0 : pos = 0 := by
    refine Eq.trans hpos.symm ?_
    cases out
    · exact hr
    · exact hl
  subst h0
  rcases fin_two_cases v with rfl | rfl
  · exact ⟨⟨0, Nat.one_pos⟩, false, rfl⟩
  · exact ⟨⟨0, Nat.one_pos⟩, true, rfl⟩

/-- **Every saturated diagram of `[−o(t)] ⊎ [+o(g)]` has the one-edge diagram's shadow** (support;
ledger S0.psh). Each star holds one ray, so by ray-injectivity a vertex meets at most one edge;
saturation gives an edge; by connectedness that edge is the only one and its two ends are the only
vertices, at the point's star and the consumer's. The isomorphism keeps each vertex's star and each
edge end's position, so the labels agree. -/
theorem shadowEquiv_pointConsumerDiagram
    (hlink : DualC L (LocalisedStellar.siteRay false o t) (LocalisedStellar.siteRay true o g))
    (δ : PairDiagram L (point o t) (consumer o g)) (hsat : δ.Saturated) :
    ShadowEquiv L (point o t) (consumer o g) δ (pointConsumerDiagram hlink) := by
  have hstar : ∀ v, δ.map.vertex v < 2 := fun v =>
    lt_two_of_occurs_point_consumer (δ.map.vertexDefined v)
  have hedge := fun e => linkEdge_point_consumer (δ.map.edge e)
  have hinc : ∀ v e, (δ.graph.source e = v ∨ δ.graph.target e = v) →
      ∃ b, δ.map.endPort e b = ⟨v, 0⟩ := by
    rintro v e (rfl | rfl)
    · exact ⟨false, congrArg (RayPort.mk _) (hedge e).1⟩
    · exact ⟨true, congrArg (RayPort.mk _) (hedge e).2.1⟩
  have huniq : δ.graph.UniqueIncidentEdge := fun v e f he hf => by
    obtain ⟨b, hb⟩ := hinc v e he
    obtain ⟨c, hc⟩ := hinc v f hf
    exact (δ.rayInjective e f b c (hb.trans hc.symm)).1
  -- An edge, at the one port of vertex `0`.
  obtain ⟨e₀, -, -⟩ : δ.PortUsed ⟨0, δ.connected.1⟩ 0 := hsat ⟨⟨0, δ.connected.1⟩, 0⟩ (by
    rcases Nat.eq_zero_or_pos (δ.map.vertex ⟨0, δ.connected.1⟩) with h | h
    · exact ⟨true, pointConsumerLink hlink, h.symm, rfl⟩
    · have h2 := hstar ⟨0, δ.connected.1⟩
      exact ⟨false, pointConsumerLink hlink, by show 1 = δ.map.vertex ⟨0, δ.connected.1⟩; omega,
        rfl⟩)
  have hall : ∀ e, e = e₀ := δ.connected.edge_eq_of_uniqueIncidentEdge huniq e₀
  have hends : ∀ v, v = δ.graph.source e₀ ∨ v = δ.graph.target e₀ :=
    δ.connected.vertex_endpoint_of_uniqueIncidentEdge huniq e₀
  have hne : δ.map.vertex (δ.graph.target e₀) ≠ δ.map.vertex (δ.graph.source e₀) := by
    rw [← δ.map.preservesSource e₀, ← δ.map.preservesTarget e₀]
    have := (hedge e₀).2.2
    omega
  refine ⟨⟨⟨fun v => ⟨δ.map.vertex v, hstar v⟩, fun w =>
      if w.val = δ.map.vertex (δ.graph.source e₀) then δ.graph.source e₀ else δ.graph.target e₀,
      fun v => ?_, fun w => ?_⟩,
    ⟨fun _ => ⟨0, Nat.one_pos⟩, fun _ => e₀, fun e => (hall e).symm,
      fun w => Fin.ext (by show 0 = w.val; have h : w.val < 1 := w.isLt; omega)⟩,
    fun _ _ => Iff.rfl, fun e => ?_⟩⟩
  · rcases hends v with rfl | rfl
    · exact ite_eq_left rfl
    · exact ite_eq_right hne
  · apply Fin.ext
    show δ.map.vertex (if w.val = δ.map.vertex (δ.graph.source e₀) then δ.graph.source e₀
      else δ.graph.target e₀) = w.val
    have hw : w.val < 2 := w.isLt
    have hs := hstar (δ.graph.source e₀)
    have ht := hstar (δ.graph.target e₀)
    split <;> omega
  · obtain ⟨hl, hr, hst⟩ := hedge e
    have hvδ : ∀ b, δ.map.vertex (δ.map.endPort e b).vertex =
        cond b (δ.map.edge e).target (δ.map.edge e).source := by
      intro b
      cases b
      · exact (δ.map.preservesSource e).symm
      · exact (δ.map.preservesTarget e).symm
    have hpδ : ∀ b, (δ.map.endPort e b).position = 0 := by
      intro b
      cases b
      · exact hl
      · exact hr
    obtain ⟨c, hc⟩ : ∃ c : Bool, ∀ b : Bool,
        cond b (δ.map.edge e).target (δ.map.edge e).source = cond (b ^^ c) 1 0 := by
      rcases hst with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨false, fun b => by cases b <;> assumption⟩
      · exact ⟨true, fun b => by cases b <;> assumption⟩
    have key : ∀ {k k' p p' : Nat} (lab : EndLabel), k = k' → p = p' →
        (EndLabelOf L (point o t) (consumer o g) k p lab ↔
          EndLabelOf L (point o t) (consumer o g) k' p' lab) := by
      rintro k k' p p' lab rfl rfl
      exact Iff.rfl
    refine ⟨c, fun b => ⟨Fin.ext ?_, fun lab => key lab ?_ ?_⟩⟩
    · exact ((hvδ b).trans (hc b)).trans
        (pointConsumerDiagram_endPort hlink ⟨0, Nat.one_pos⟩ (b ^^ c)).1.symm
    · exact ((hvδ b).trans (hc b)).trans
        (pointConsumerDiagram_endPort hlink ⟨0, Nat.one_pos⟩ (b ^^ c)).1.symm
    · exact (hpδ b).trans (pointConsumerDiagram_endPort hlink ⟨0, Nat.one_pos⟩ (b ^^ c)).2.symm

/-- **`ε` passes every point of `T_τ`** (support; ledger G0.roles; step (b) of the re-review of
#477's route, its "one-edge singleton-star calibration"), at `{o : τ}` with `τ` inhabited: the pair
is in the universe, and its correct saturated diagrams form one shadow class, the one-edge
diagram's. It is Lemma B's count for `G = {X}` and no blank star (TFa record 7230024791 §1). -/
theorem psh_point_discardStar {τ : CaseSort S.Base} (hτ : SortInhabited S τ) {Γ : SortCtx S}
    (h : InT S Γ τ t) : PSh (Location.single o τ) (point o t) (discardStar o) := by
  have hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t)
      (LocalisedStellar.siteRay true o X) :=
    ⟨false, o, t, X, rfl, rfl, InTWith.plainTerm h, plainTerm_X, .inl ⟨τ, rfl, ite_eq_left rfl⟩⟩
  have hone : ShadowClassCount (Location.single o τ) (point o t) (discardStar o) 1 :=
    ⟨fun _ => pointConsumerDiagram hlink,
      fun _ => ⟨pointConsumerDiagram_correct hlink, pointConsumerDiagram_saturated hlink⟩,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ hδ => ⟨⟨0, Nat.one_pos⟩, shadowEquiv_pointConsumerDiagram hlink δ hδ.2⟩⟩
  exact ⟨⟨pairUniverseCore_point_discardStar hτ h, 1, hone⟩, hone⟩

end OneEdge

/-! ## Internal links against a test -/

/-- **The rays of the member's star `k`, at `2k` in `M ⊎ T`** (support; ledger S0.universe). -/
theorem rayRef_pairUnion_even (M T : RawConstellation signature) (k p : Nat) :
    (pairUnion M T).rayRef (2 * k) p = M.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega),
    show 2 * k / 2 = k by omega]

/-- **The rays of the test's star `k`, at `2k + 1` in `M ⊎ T`** (support; ledger S0.universe). -/
theorem rayRef_pairUnion_odd (M T : RawConstellation signature) (k p : Nat) :
    (pairUnion M T).rayRef (2 * k + 1) p = T.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
    show (2 * k + 1) / 2 = k by omega]

/-- **An internal link fails H3_c against a test with a ray at its site** (support; ledger S0.H3c;
H3_c (ii); VTb (d), plan §1.4, A1 (c)). If a member has a `!s` ray and an `s` ray at a case-typed
site `o`, and the test has an `s` ray at `o` in a star that is no alternative, the member's `!s` ray
has two partners whose skeleton keys differ: the test's ray, keyed by itself, on the test's side,
and the member's `s` ray, keyed by itself or by its bundle, on the member's side. -/
theorem not_h3c_of_internalLink {L : Location S} {o : StableSite} (hct : L.IsCaseTyped o)
    {M T : RawConstellation signature} (s : Bool) {k p k' p' j q : Nat} {u u' w : Term signature}
    (hu : M.rayRef k p = some (LocalisedStellar.siteRay (!s) o u))
    (hu' : M.rayRef k' p' = some (LocalisedStellar.siteRay s o u'))
    (hw : T.rayRef j q = some (LocalisedStellar.siteRay s o w))
    (pu : PlainTerm u) (pu' : PlainTerm u') (pw : PlainTerm w)
    (hj : ∀ d, ¬ IsAlternative L T j d) : ¬ H3c L M T := by
  intro h
  have hr₁ : (pairUnion M T).rayRef (2 * k) p = some (LocalisedStellar.siteRay (!s) o u) :=
    (rayRef_pairUnion_even M T k p).trans hu
  have hr₂ : (pairUnion M T).rayRef (2 * k') p' = some (LocalisedStellar.siteRay s o u') :=
    (rayRef_pairUnion_even M T k' p').trans hu'
  have hr₃ : (pairUnion M T).rayRef (2 * j + 1) q = some (LocalisedStellar.siteRay s o w) :=
    (rayRef_pairUnion_odd M T j q).trans hw
  have hs : ∀ v : Term signature,
      LocalisedStellar.siteRay s o v = LocalisedStellar.siteRay (!!s) o v := by
    intro v
    rw [Bool.not_not]
  have hP₁ : PartnerC L (pairUnion M T) (2 * k) p (2 * j + 1) q :=
    ⟨_, _, hr₁, hr₃, !s, o, u, w, rfl, hs w, pu, pw, .inl hct⟩
  have hP₂ : PartnerC L (pairUnion M T) (2 * k) p (2 * k') p' :=
    ⟨_, _, hr₁, hr₂, !s, o, u, u', rfl, hs u', pu, pu', .inl hct⟩
  have hK₁ : SkelOf L M T (2 * j + 1) q (.ray (2 * j + 1) q) := by
    refine .inr ⟨?_, rfl⟩
    rintro ⟨d, (⟨h2, -⟩ | ⟨-, hd⟩)⟩
    · omega
    · rw [show (2 * j + 1) / 2 = j by omega] at hd
      exact hj d hd
  -- Whether a member's star is an alternative is decided under a double negation: the goal is
  -- `False`.
  have em : ∀ P : Prop, (P ∨ ¬ P → False) → False := fun P hP => hP (.inr fun hp => hP (.inl hp))
  apply em (∃ d, AltIn L M T (2 * k) d)
  intro hk
  obtain ⟨K, hK⟩ : ∃ K, SkelOf L M T (2 * k) p K := by
    rcases hk with ⟨d, hd⟩ | hnd
    · exact ⟨_, .inl ⟨d, hd, !s, o, u, hr₁, rfl⟩⟩
    · exact ⟨_, .inr ⟨hnd, rfl⟩⟩
  apply em (∃ d, AltIn L M T (2 * k') d)
  intro hk'
  obtain ⟨K₂, hK₂, hne⟩ : ∃ K₂, SkelOf L M T (2 * k') p' K₂ ∧ K₂ ≠ .ray (2 * j + 1) q := by
    rcases hk' with ⟨d, hd⟩ | hnd
    · exact ⟨_, .inl ⟨d, hd, s, o, u', hr₂, rfl⟩, fun e => SkelKey.noConfusion e⟩
    · exact ⟨_, .inr ⟨hnd, rfl⟩, fun e => by injection e with e₁; omega⟩
  exact hne (h.skeleton _ _ _ _ _ _ _ _ _ _ _ hK hK hP₁ hP₂ hK₁ hK₂).symm

/-! ## B18's families: the role swaps proper -/

section Families

variable {o : StableSite} {τ : CaseSort S.Base}

/-- **The closed points are members of their type** (support; ledger G0.roles; step (a)): by the
Galois connection (`polarGalois_holds`), the basis lies in its biorthogonal. -/
theorem caseType_of_basisPoints {Φ : RawConstellation signature} (hΦ : basisPoints S τ o Φ) :
    caseType τ o Φ := by
  refine ((polarGalois_holds S (Location.single o τ)).2.2.1 (basisPoints S τ o)
    (testsOf (Location.single o τ) (basisPoints S τ o)) ?_ (fun _ hT => hT.1)).mpr
    (fun _ hT => hT) Φ hΦ
  rintro _ ⟨v, hv, rfl⟩
  exact universeOne_point (isValue_iff_inT_none.mp hv)

/-- **`ε` is a test of the basis** (support; ledger G0.roles; step (b)): it passes every closed
point (`psh_point_discardStar`), and is an interface test when `τ` is inhabited. -/
theorem discardStar_testsOf_basis (hτ : SortInhabited S τ) :
    testsOf (Location.single o τ) (basisPoints S τ o) (discardStar o) := by
  refine ⟨testUniverse_discardStar hτ, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact psh_point_discardStar hτ (isValue_iff_inT_none.mp hv)

/-- **`ε` is a co-point** (support; ledger G0.roles; step (c)): a test of the basis is a test of its
biorthogonal `⟦τ⟧`, by the triple-polar identity (`polarGalois_holds`). -/
theorem discardStar_coPoints (hτ : SortInhabited S τ) : coPoints τ o (discardStar o) := by
  refine ((polarGalois_holds S (Location.single o τ)).2.2.2.1 (basisPoints S τ o) ?_
    (discardStar o)).mpr (discardStar_testsOf_basis hτ)
  rintro _ ⟨v, hv, rfl⟩
  exact universeOne_point (isValue_iff_inT_none.mp hv)

/-- **No member of `⟦τ⟧` has an internal link** (support; ledger G0.roles; step (d)): a member
passes `ε` (`discardStar_coPoints`), and a link would fail H3_c against `ε`
(`not_h3c_of_internalLink`, with `ε`'s `+` ray). -/
theorem noInternalLinks_of_caseType (hτ : SortInhabited S τ) {M : RawConstellation signature}
    (hM : caseType τ o M) : NoInternalLinks (Location.single o τ) M := by
  intro k p j q x y hx hy hd
  have hε := (discardStar_coPoints hτ).2 M hM
  obtain ⟨b, ℓ, u, u', rfl, rfl, -, -, -⟩ := hd
  obtain ⟨hℓ, Γ, hu⟩ := siteRay_of_typed_single hM.1.1 hx
  obtain ⟨-, Γ', hu'⟩ := siteRay_of_typed_single hM.1.1 hy
  rw [hℓ] at hx hy
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  have hw : (discardStar o).rayRef 0 0 = some (LocalisedStellar.siteRay true o X) := rfl
  have hj : ∀ d, ¬ IsAlternative (Location.single o τ) (discardStar o) 0 d := by
    rintro d ⟨-, -, k', hk', q', u'', hq'⟩
    exact hk' (LocalisedStellar.oneRay_rayRef hq').1
  cases b with
  | false =>
      exact not_h3c_of_internalLink hct true hx hy hw (InTWith.plainTerm hu)
        (InTWith.plainTerm hu') plainTerm_X hj hε.1.core.h3c
  | true =>
      exact not_h3c_of_internalLink hct true hy hx hw (InTWith.plainTerm hu')
        (InTWith.plainTerm hu) plainTerm_X hj hε.1.core.h3c

/-- **No member of `Xᵢ = ⟦τ⟧^⊥` has an internal link** (support; ledger G0.roles; step (e)): when
`τ` is inhabited, a closed point is a member of `⟦τ⟧` (`caseType_of_basisPoints`), so a test that
every member of `⟦τ⟧^⊥` passes, and a link would fail H3_c against it (`not_h3c_of_internalLink`,
with the point's `−` ray). -/
theorem noInternalLinks_of_membersOf_caseType (hτ : SortInhabited S τ)
    {Φ : RawConstellation signature} (hΦ : membersOf (Location.single o τ) (caseType τ o) Φ) :
    NoInternalLinks (Location.single o τ) Φ := by
  intro k p j q x y hx hy hd
  obtain ⟨v, hv⟩ := hτ
  have hP := hΦ.2 (point o v) (caseType_of_basisPoints ⟨v, hv, rfl⟩)
  obtain ⟨b, ℓ, u, u', rfl, rfl, -, -, -⟩ := hd
  obtain ⟨hℓ, Γ, hu⟩ := siteRay_of_typed_single hΦ.1.1 hx
  obtain ⟨-, Γ', hu'⟩ := siteRay_of_typed_single hΦ.1.1 hy
  rw [hℓ] at hx hy
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  have hw : (point o v).rayRef 0 0 = some (LocalisedStellar.siteRay false o v) := rfl
  have hj : ∀ d, ¬ IsAlternative (Location.single o τ) (point o v) 0 d := by
    rintro d ⟨-, ⟨q', u'', hq'⟩, -⟩
    exact Bool.noConfusion
      (LocalisedStellar.siteRay_inj (LocalisedStellar.oneRay_rayRef hq').2.2).1
  have pv : PlainTerm v := InTWith.plainTerm (isValue_iff_inT_none.mp hv)
  cases b with
  | false =>
      exact not_h3c_of_internalLink hct false hy hx hw (InTWith.plainTerm hu')
        (InTWith.plainTerm hu) pv hj hP.1.core.h3c
  | true =>
      exact not_h3c_of_internalLink hct false hx hy hw (InTWith.plainTerm hu)
        (InTWith.plainTerm hu') pv hj hP.1.core.h3c

end Families

/-- **B18's test families are the points and the co-points, proved** (generated; ledger G0.roles,
given S0.*): `b18TestFamilies`, by the re-review of #477's route (step (f)). The positive literal
`Xᵢ` is the set of members orthogonal to `⟦τ⟧`; its members have no internal link (step (e)), so by
the symmetry of `P_sh` (`pshSymm_holds`) they are the co-points. The tests of `Xᵢ` are then the
members orthogonal to the co-points, the members of `⟦τ⟧` by the Galois identity, once the members
of `⟦τ⟧` are tests, which they are, having no internal link (step (d)). The third clause is
`testsC_negAtom_iff`. -/
theorem b18TestFamilies_holds : b18TestFamilies := by
  intro S κ i τ w hS hκ
  have hτ := sortInhabited_of_bases hS τ
  have hpos : posLiteral κ i (.address w) =
      membersOf (Location.single (.address w) τ) (caseType τ (.address w)) := by
    unfold posLiteral
    rw [hκ, literalLocation_eq hκ]
  have c1 : ∀ Φ, membersOf (Location.single (.address w) τ) (caseType τ (.address w)) Φ ↔
      coPoints τ (.address w) Φ := by
    intro Φ
    constructor
    · intro h
      exact ⟨⟨h.1, noInternalLinks_of_membersOf_caseType hτ h⟩,
        fun P hP => (pshSymm_holds S _ Φ P).mp (h.2 P hP)⟩
    · intro h
      exact ⟨h.1.1, fun P hP => (pshSymm_holds S _ P Φ).mp (h.2 P hP)⟩
  refine ⟨fun Φ => by rw [hpos]; exact c1 Φ, fun T => ?_, testsC_negAtom_iff hκ w⟩
  have galois := (polarGalois_holds S (Location.single (.address w) τ)).2.2.2.2
    (testsOf (Location.single (.address w) τ) (basisPoints S τ (.address w))) (fun _ h => h.1) T
  show testsOf (formulaLocation κ (.atom i) w) (posLiteral κ i (.address w)) T ↔ _
  rw [(formulaLocation_literal hκ w).1, hpos]
  constructor
  · intro h
    exact galois.mp ⟨h.1.1, fun Q hQ => (pshSymm_holds S _ Q T).mp (h.2 Q ((c1 Q).mpr hQ))⟩
  · intro h
    exact ⟨⟨h.1, noInternalLinks_of_caseType hτ h⟩, fun Φ hΦ => hΦ.2 T h⟩

/-- **The sequent-test characterisation of B18, proved** (generated; ledger G0.roles, given S0.*):
`arrowSequentTests`, from `b18TestFamilies_holds` by `arrowSequentTests_of_b18TestFamilies`. -/
theorem arrowSequentTests_holds : arrowSequentTests :=
  arrowSequentTests_of_b18TestFamilies b18TestFamilies_holds

end TranscendentalSyntax.MLL.CaseTyped
