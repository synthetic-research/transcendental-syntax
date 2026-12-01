import Experiments.CaseTyped.PointTests
import Experiments.CaseTyped.TreeComponents
import Experiments.CaseTyped.Grounding
import Experiments.LocalisedStellar.ErasedMatching

/-!
# R_c⁺: Lemma B, the tests with no `−` ray at the site, against points

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC1 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "a test with no − ray at the site
(`NoMinusRayAt`) is G ⊎ k blank stars, with [G = ∅ or t unifies with a guard] + k classes"). It
proves the target `lemmaB` of `CaseTyped.Targets`; the other branch, a test with a `−` ray at the
site, is `negativeTestRejection_holds`, in `CaseTyped.PointTests`, which the plan's `PointTests`
began. It is a module of its own because `PointTests` would otherwise pass the plan's size.

**What it proves.** Throughout, a point `[−o(t)]` and a test `T` at `{o : τ}`, typed, with no `−`
ray at `o`.
- *The rays and the links.* Every site ray of `T` is a `+` ray at `o` (`plus_of_noMinus`), every
  other ray a pad (`plain_or_plus`), and every link of `[−o(t)] ⊎ T` joins the point's ray to such a
  `+` ray (`partnerC_pointUnion`). Under H3_c, a star of `T` holds at most one (`guard_unique`,
  from H3_c (iii)); conversely the test's well-shaped splits and that bound give H3_c on the pair
  (`h3c_point_of_structure`).
- *The count* (`shadowClassCount_of_testLists`, choice-free, with the consumers and the blank stars
  listed in `TestLists`): the shadow classes number `[no consumer, or a guard unifying with t] + k`,
  `k` the blank stars. With F3's components (`ClassCount.add`, `LinkDiagram.liesIn_or`): each blank
  star is isolated, one class each (`shadowClassCountIn_blanks`); in the point's part the skeleton
  has one link at most, so is a forest (`skeletonForest_of_link`, `skelLink_point_cases`), F3's
  corrected hypotheses `BundleRaysApart` and `BundleRaysReached` hold at the one case-typed site
  (`bundleRaysApart_point`, `bundleRaysReached_point`), and saturation reaches the whole part
  (`shadowEquiv_of_saturated`). There the count is one when there is no consumer
  (`shadowClassCountIn_point_isolated`) or a consumer's guard unifies with `t`, whose one-edge
  diagram is correct and saturated (`pointLinkDiagram`, `shadowClassCountIn_point_of_unifiable`),
  and zero otherwise, since an edge of a correct diagram is a unification of `t` with a guard
  (`unifiable_of_edge`, `shadowClassCountIn_point_zero`).
- *The normal form* (`exists_normalForm`): `T` is `~E` to `G ⊎ k` blank stars, `G` the guards of
  its consumers, in `T_τ` and pairwise non-unifiable. The stars are listed
  (`presentationEquivalent_ofList`), sorted into consumers and blank stars by a permutation, and
  matched one by one through their erasures (`erasedEquivalent_ofList`, `eraseStar_consumer`,
  `eraseStar_blank`).
- `lemmaB_holds`: `lemmaB`.
- *Shadow equivalence is an equivalence* (`ShadowIso.symm`, `ShadowIso.trans`), so a pair with one
  shadow class has no other count (`shadowClassCount_eq_one`, from `ClassCount.eq_one`), and a pair
  of the universe passes exactly when its count is one (`pSh_iff_of_count`): what reads Lemma B's
  counts as verdicts (the co-points, `CaseTyped.CoPoints`).

**Choices made here.** None: these are proofs of `lemmaB` about the definitions of
`CaseTyped.Targets`, unchanged. The hypothesis `t ∈ T_τ` of `lemmaB` is not used: the pair's
universe types the point.

**What is not claimed.** Lemma B for the tests with a `−` ray at the site, which is false
(`Fixtures.fixtureNegativeSingleton`); their branch is `negativeTestRejection`. Anything at a
location with more than one site, or with R00 sites.

**Choice.** The count, the structure lemmas, the one-edge diagram and the shadow equivalences use no
choice. R00's erasure decides plainness classically (`LocalisedStellar.erasePlain`, `eraseStar`), so
every declaration whose statement mentions `~E`, `EStar` or `eraseStar` depends on
`Classical.choice`: `eraseStar_of_one`, `eraseStar_of_plain`, `eStar_of_eraseStar_eq`,
`erasedEquivalent_ofList`, `eraseStar_unaryStar`, `eraseStar_blankStar`, `eraseStar_consumer`,
`eraseStar_blank`, `exists_normalForm` and `lemmaB_holds`. Besides, `exists_normalForm` decides
classically whether a star holds a `+` ray, and `lemmaB_holds` whether `t` unifies with a guard.
`presentationEquivalent_ofList` uses it only through core's `List.idxOf_lt_length_of_mem` (at
`Nat`); the other lemmas on lists are proved by hand (`range_nodup`, `filter_eq_nil_of`,
`filter_eq_singleton`), since core's `List.nodup_range` and `List.filter_eq_nil_iff` use it.

**Ledger** (plan §4). Scope: base. Generated here: `lemmaB_holds` (G0.lemmaB, given S0.*).
Support: the lemmas above, on typed rays (S0.universe), links (S0.duality), the skeleton and H3_c
(S0.H3c), diagrams and shadows (S0.psh) and erasure (S0.interface); `TestLists`,
`shadowClassCount_of_testLists` and `exists_normalForm` (G0.lemmaB). Supplied here: nothing.

**Imports.** `CaseTyped.PointTests`, for its lemmas on typed rays (`siteRay_of_typed_single`,
`Typed.rayTyped`); through it `CaseTyped.Targets`, for the statement. `CaseTyped.TreeComponents`
(F3: `ClassCount.add`, `LinkDiagram.liesIn_or`, `shadowEquiv_of_saturated`,
`shadowEquiv_of_isolated`, `keyRaysApart_of_h3c`, `keysReached_of_universe`, the skeleton and its
map). `CaseTyped.Grounding` (F1: `LinkDiagram.Solves`, `LinkDiagram.correct_of_solves`,
`LinkDiagram.solves_of_correct`, `LinkDiagram.edgeHolds_iff_payloads`, for the one-edge diagram and
for `unifiable_of_edge`). Both came through `CaseTyped.PointTests` until the layering follow-up
after D4 (the review of #481, §4), which cut `CaseTyped.PointTests` loose from F3 and F3 from F1,
so this module, which uses both, imports them itself. `LocalisedStellar.ErasedMatching`, for `~E`
star by star (`erasedEquivalent_iff_stars`, `EStar`, `eStar_iff`, `eraseStar`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}


/-! ## Tests with no `−` ray at the site: their rays and their partners

Throughout, `[−o(t)] ⊎ T` is the union of a pair whose test `T` is typed at `{o : τ}` with no
`−` ray at `o` (`NoMinusRayAt`): every site ray of `T` is a `+` ray at `o`, and every other ray is
a pad. So every link of the union joins the point's ray, at `(0, 0)`, to a `+` ray of the test. -/

section NoMinus

variable {τ : CaseSort S.Base} {o : StableSite} {t : Term signature}
  {T : RawConstellation signature}

/-- **A site ray of a test with no `−` ray at `o`, typed at `{o : τ}`, is a `+` ray at `o`**
(support; ledger S0.universe), with its payload in `T_τ`. -/
theorem plus_of_noMinus (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    {j p : Nat} {b : Bool} {ℓ : StableSite} {u : Term signature}
    (h : T.rayRef j p = some (LocalisedStellar.siteRay b ℓ u)) :
    b = true ∧ ℓ = o ∧ ∃ Γ, InT S Γ τ u := by
  obtain ⟨rfl, Γ, hu⟩ := siteRay_of_typed_single hT h
  cases b with
  | false => exact (hm ⟨j, p, u, h⟩).elim
  | true => exact ⟨rfl, rfl, Γ, hu⟩

/-- **A ray of such a test is a pad or a `+` ray at `o`** (support; ledger S0.universe). -/
theorem plain_or_plus (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    {j p : Nat} {x : Term signature} (h : T.rayRef j p = some x) :
    PlainTerm x ∨ ∃ g, x = LocalisedStellar.siteRay true o g ∧ ∃ Γ, InT S Γ τ g := by
  obtain ⟨Γ, hΓ⟩ := hT.rayTyped h
  rcases hΓ with ⟨b, ℓ, u, rfl, -, -⟩ | hpad
  · obtain ⟨rfl, rfl, Γ', hu⟩ := plus_of_noMinus hT hm h
    exact .inr ⟨u, rfl, Γ', hu⟩
  · exact .inl hpad.1

/-- **The rays of `[−o(t)] ⊎ T`** (support; ledger S0.pres): the point's, at `(0, 0)`, and the
test's, at the odd stars. -/
theorem rayRef_pointUnion {n p : Nat} {x : Term signature}
    (h : (pairUnion (point o t) T).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false o t) ∨
      (n % 2 = 1 ∧ T.rayRef (n / 2) p = some x) :=
  LocalisedStellar.rayRef_oneRay_union h

/-- **The rays of the test's star `j`, at `2j + 1`** (support; ledger S0.pres). -/
theorem rayRef_pointUnion_odd (j p : Nat) :
    (pairUnion (point o t) T).rayRef (2 * j + 1) p = T.rayRef j p :=
  LocalisedStellar.rayRef_oneRay_union_odd j p

/-- **The partners in `[−o(t)] ⊎ T`** (support; ledger S0.duality): the point's ray, at `(0, 0)`,
and a `+` ray at `o` of a star of the test, each the other's. -/
theorem partnerC_pointUnion (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    {k p j q : Nat} (h : PartnerC (Location.single o τ) (pairUnion (point o t) T) k p j q) :
    (k = 0 ∧ p = 0 ∧ j % 2 = 1 ∧
        ∃ g, T.rayRef (j / 2) q = some (LocalisedStellar.siteRay true o g)) ∨
      (j = 0 ∧ q = 0 ∧ k % 2 = 1 ∧
        ∃ g, T.rayRef (k / 2) p = some (LocalisedStellar.siteRay true o g)) := by
  obtain ⟨x, y, hx, hy, b, ℓ, u, w, rfl, rfl, -, -, -⟩ := h
  cases b with
  | false =>
      rcases rayRef_pointUnion hx with ⟨rfl, rfl, he⟩ | ⟨-, hk⟩
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        rcases rayRef_pointUnion hy with ⟨-, -, he'⟩ | ⟨hj, hjq⟩
        · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
        · exact .inl ⟨rfl, rfl, hj, w, hjq⟩
      · exact absurd (plus_of_noMinus hT hm hk).1 (by decide)
  | true =>
      rcases rayRef_pointUnion hx with ⟨-, -, he⟩ | ⟨hk, hkp⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · obtain ⟨-, rfl, -⟩ := plus_of_noMinus hT hm hkp
        rcases rayRef_pointUnion hy with ⟨rfl, rfl, -⟩ | ⟨-, hjq⟩
        · exact .inr ⟨rfl, rfl, hk, u, hkp⟩
        · exact absurd (plus_of_noMinus hT hm hjq).1 (by decide)

/-- **The point's ray is a partner of every `+` ray of the test at `o`** (support; ledger
S0.duality): `D_c` at a case-typed site. -/
theorem partnerC_point_guard (ht : PlainTerm t) {j q : Nat} {g : Term signature}
    (hg : PlainTerm g) (h : T.rayRef j q = some (LocalisedStellar.siteRay true o g)) :
    PartnerC (Location.single o τ) (pairUnion (point o t) T) 0 0 (2 * j + 1) q :=
  ⟨_, _, LocalisedStellar.rayRef_oneRay_union_zero,
    (LocalisedStellar.rayRef_oneRay_union_odd j q).trans h,
    dualC_of_caseTyped (b := false) ⟨τ, rfl, ite_eq_left rfl⟩ ht hg⟩

/-- **Under H3_c, a star of the test has at most one `+` ray at `o`** (support; ledger S0.H3c):
two would be two partners of the point's ray in one star, against H3_c (iii). -/
theorem guard_unique (hH : H3c (Location.single o τ) (point o t) T) (ht : PlainTerm t)
    {j q q' : Nat} {g g' : Term signature} (hg : PlainTerm g) (hg' : PlainTerm g')
    (h : T.rayRef j q = some (LocalisedStellar.siteRay true o g))
    (h' : T.rayRef j q' = some (LocalisedStellar.siteRay true o g')) : q = q' :=
  hH.oneRayPerStar 0 0 (2 * j + 1) q q' (partnerC_point_guard ht hg h)
    (partnerC_point_guard ht hg' h')

/-- **The payload of a point typed at `{o : τ}` is plain** (support; ledger S0.universe). -/
theorem plainTerm_of_point (h : Typed S (Location.single o τ) (point o t)) : PlainTerm t :=
  let ⟨_, _, ht⟩ := siteRay_of_typed_single h (k := 0) (p := 0) rfl
  ht.plainTerm

/-- **In a pair of the universe, a star of the test has at most one `+` ray at `o`** (support;
ledger S0.H3c): `guard_unique`, with the payloads plain by the typing. -/
theorem guard_unique_of_universe (hU : PairUniverseCore (Location.single o τ) (point o t) T) :
    ∀ j q q' g g', T.rayRef j q = some (LocalisedStellar.siteRay true o g) →
      T.rayRef j q' = some (LocalisedStellar.siteRay true o g') → q = q' := by
  intro j q q' g g' h h'
  obtain ⟨-, _, hg⟩ := siteRay_of_typed_single hU.test.1 h
  obtain ⟨-, _, hg'⟩ := siteRay_of_typed_single hU.test.1 h'
  exact guard_unique hU.h3c (plainTerm_of_point hU.member.1) hg.plainTerm hg'.plainTerm h h'

/-- **The point holds no `+` ray** (support; ledger S0.H3c). -/
theorem not_holdsPlusAt_point (k : Nat) (d : StableSite) : ¬ HoldsPlusAt (point o t) k d := by
  rintro ⟨q, u, hq⟩
  exact Bool.noConfusion (LocalisedStellar.siteRay_inj (LocalisedStellar.oneRay_rayRef hq).2.2).1

/-- **A member's star `0` with no `+` ray is no alternative** (support; ledger S0.H3c). -/
theorem not_altIn_zero {M : RawConstellation signature} (hM : ∀ d, ¬ HoldsPlusAt M 0 d)
    (d : StableSite) : ¬ AltIn (Location.single o τ) M T 0 d := by
  rintro (⟨-, -, hd, -⟩ | ⟨h1, -⟩)
  · exact hM d hd
  · exact absurd h1 (by decide)

/-- **At one case-typed site, a star is an alternative of at most one split** (support; ledger
S0.H3c): the split's site is `o`. -/
theorem oneSplit_single {M : RawConstellation signature} :
    OneSplit (Location.single o τ) M T := by
  have key : ∀ {k d}, AltIn (Location.single o τ) M T k d → d = o := by
    rintro k d (⟨-, ⟨τ', hd, -⟩, -⟩ | ⟨-, ⟨τ', hd, -⟩, -⟩) <;> exact hd
  exact fun k d d' h h' => (key h).trans (key h').symm

/-- **The point's ray is its own skeleton key** (support; ledger S0.H3c). -/
theorem skelOf_zero_zero : SkelOf (Location.single o τ) (point o t) T 0 0 (.ray 0 0) :=
  .inr ⟨fun ⟨d, hd⟩ => not_altIn_zero (fun d => not_holdsPlusAt_point 0 d) d hd, rfl⟩

/-- **The skeleton key of the point's ray** (support; ledger S0.H3c). -/
theorem skelOf_zero {K : SkelKey}
    (h : SkelOf (Location.single o τ) (point o t) T 0 0 K) : K = .ray 0 0 := by
  rcases h with ⟨d, hd, -⟩ | ⟨-, rfl⟩
  · exact (not_altIn_zero (fun d => not_holdsPlusAt_point 0 d) d hd).elim
  · rfl

/-- **Two stars of the test with `+` rays at `o` are alternatives of its split at `o`** (support;
ledger S0.H3c). -/
theorem altIn_of_two (hct : (Location.single o τ).IsCaseTyped o) {j j' : Nat} (hj : j % 2 = 1)
    (hne : j / 2 ≠ j' / 2) (h : HoldsPlusAt T (j / 2) o) (h' : HoldsPlusAt T (j' / 2) o) :
    AltIn (Location.single o τ) (point o t) T j o :=
  .inr ⟨hj, hct, h, j' / 2, fun e => hne e.symm, h'⟩

/-- **The key of a `+` ray at `o` of an alternative of the test's split** (support; ledger
S0.H3c): its bundle `(test, o, o, +)`. -/
theorem skelOf_of_altIn {M : RawConstellation signature} {j q : Nat} {g : Term signature}
    {K : SkelKey} (hj : j % 2 = 1) (ha : AltIn (Location.single o τ) M T j o)
    (hr : (pairUnion M T).rayRef j q = some (LocalisedStellar.siteRay true o g))
    (h : SkelOf (Location.single o τ) M T j q K) : K = .bundle true o o true := by
  rcases h with ⟨d, hd, b, ℓ, u, hr', rfl⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    have hdo : d = o := oneSplit_single _ _ _ hd ha
    subst hdo
    have hs : sideOf j = true := by unfold sideOf; rw [hj]; rfl
    rw [hs]
  · exact (hn ⟨o, ha⟩).elim

/-- **H3_c for a point against a test with no `−` ray at `o`, from the test's shape** (support;
ledger S0.H3c): the test's splits well-shaped and at most one `+` ray at `o` in each star. Every
link joins the point's ray to a `+` ray at `o`, whose keys are its own key, when its star is alone
with a `+` ray at `o`, or the test's bundle at `o` (`skelOf_of_altIn`); so H3_c (ii) holds, and
(iii) is the hypothesis. The converse of `guard_unique`, with H3_c (i). -/
theorem h3c_point_of_structure (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (hs : SplitsWellShaped (Location.single o τ) T)
    (hone : ∀ j q q' g g', T.rayRef j q = some (LocalisedStellar.siteRay true o g) →
      T.rayRef j q' = some (LocalisedStellar.siteRay true o g') → q = q') :
    H3c (Location.single o τ) (point o t) T := by
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  have hodd : ∀ {j q g}, j % 2 = 1 →
      T.rayRef (j / 2) q = some (LocalisedStellar.siteRay true o g) →
        (pairUnion (point o t) T).rayRef j q = some (LocalisedStellar.siteRay true o g) := by
    intro j q g hj h
    rw [show j = 2 * (j / 2) + 1 by omega, LocalisedStellar.rayRef_oneRay_union_odd]
    exact h
  have hpt : SplitsWellShaped (Location.single o τ) (point o t) :=
    have h : ∀ k d, ¬ IsAlternative (Location.single o τ) (point o t) k d :=
      fun k d ⟨_, hk, _⟩ => not_holdsPlusAt_point k d hk
    ⟨fun k d hk => (h k d hk).elim, fun k _ d hk => (h k d hk).elim,
      fun k d _ hk => (h k d hk).elim, fun k _ d _ _ hk => (h k d hk).elim⟩
  refine ⟨hpt, hs, ?_, ?_⟩
  · intro k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj'
    rcases partnerC_pointUnion hT hm hp with ⟨rfl, rfl, hjo, g, hg⟩ | ⟨rfl, rfl, hko, g, hg⟩
    · have hK := skelOf_zero hk
      subst hK
      obtain ⟨rfl, rfl⟩ : k' = 0 ∧ p' = 0 := by
        rcases hk' with ⟨_, _, _, _, _, _, he⟩ | ⟨_, he⟩
        · cases he
        · injection he with e₁ e₂
          exact ⟨e₁.symm, e₂.symm⟩
      rcases partnerC_pointUnion hT hm hp' with ⟨-, -, hjo', g', hg'⟩ | ⟨-, -, h1, -⟩
      · by_cases hjj : j / 2 = j' / 2
        · have hjj' : j = j' := by omega
          subst hjj'
          have hq := hone _ _ _ _ _ hg (hjj ▸ hg')
          subst hq
          exact skelOf_unique oneSplit_single hj hj'
        · have ha := altIn_of_two (t := t) hct hjo hjj ⟨q, g, hg⟩ ⟨q', g', hg'⟩
          have ha' := altIn_of_two (t := t) hct hjo' (Ne.symm hjj) ⟨q', g', hg'⟩ ⟨q, g, hg⟩
          rw [skelOf_of_altIn hjo ha (hodd hjo hg) hj,
            skelOf_of_altIn hjo' ha' (hodd hjo' hg') hj']
      · exact absurd h1 (by decide)
    · rcases partnerC_pointUnion hT hm hp' with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · have hK := skelOf_zero hk'
        subst hK
        rcases hk with ⟨_, _, _, _, _, _, he⟩ | ⟨_, he⟩
        · cases he
        · injection he with e₁
          omega
      · exact (skelOf_zero hj).trans (skelOf_zero hj').symm
  · intro k p j q q' hp hp'
    rcases partnerC_pointUnion hT hm hp with ⟨rfl, rfl, -, g, hg⟩ | ⟨rfl, rfl, hko, -⟩
    · rcases partnerC_pointUnion hT hm hp' with ⟨-, -, -, g', hg'⟩ | ⟨-, -, h1, -⟩
      · exact hone _ _ _ _ _ hg hg'
      · exact absurd h1 (by decide)
    · rcases partnerC_pointUnion hT hm hp' with ⟨rfl, -, -⟩ | ⟨-, rfl, -⟩
      · exact absurd hko (by decide)
      · rfl

/-- **The stars of `[−o(t)] ⊎ T`** (support; ledger S0.pres): the point's, `0`, and the test's, at
the odd indices. Proved by hand: R00's `isSome_oneRay_union` uses `Classical.choice`. -/
theorem occurs_pointUnion {k : Nat} (h : Occurs (pairUnion (point o t) T) k) :
    k = 0 ∨ (k % 2 = 1 ∧ Occurs T (k / 2)) := by
  have h' : (if k % 2 = 0 then point o t (k / 2) else T (k / 2)).isSome = true := h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h'
    have : k / 2 < 1 := RawConstellation.ofList_isSome_iff.mp h'
    exact .inl (by omega)
  · rw [ite_eq_right hk] at h'
    exact .inr ⟨by omega, h'⟩

/-- **The point's star occurs** (support; ledger S0.pres). -/
theorem occurs_pointUnion_zero : Occurs (pairUnion (point o t) T) 0 :=
  RawConstellation.isSome_of_rayRef (LocalisedStellar.rayRef_oneRay_union_zero (Φ := T))

/-- **The skeleton vertex of the point's star is the star itself** (support; ledger S0.H3c). -/
theorem vertexLabelOf_zero : VertexLabelOf (Location.single o τ) (point o t) T 0 (.star 0) :=
  .inr ⟨fun ⟨d, hd⟩ => not_altIn_zero (fun d => not_holdsPlusAt_point 0 d) d hd, rfl⟩

/-- **A star of the test with no `+` ray at `o` is no alternative** (support; ledger S0.H3c). -/
theorem not_altIn_of_not_holds {j : Nat} (h : ¬ HoldsPlusAt T j o) (d : StableSite) :
    ¬ AltIn (Location.single o τ) (point o t) T (2 * j + 1) d := by
  rintro (⟨h0, -⟩ | ⟨-, ⟨τ', hd, -⟩, hk, -⟩)
  · omega
  · have hj : (2 * j + 1) / 2 = j := by omega
    rw [hj] at hk
    have hd' : d = o := hd
    subst hd'
    exact h hk

/-- **The skeleton vertex of a star of the test with no `+` ray at `o` is the star itself**
(support; ledger S0.H3c). -/
theorem vertexLabelOf_of_not_holds {j : Nat} (h : ¬ HoldsPlusAt T j o) :
    VertexLabelOf (Location.single o τ) (point o t) T (2 * j + 1) (.star (2 * j + 1)) :=
  .inr ⟨fun ⟨d, hd⟩ => not_altIn_of_not_holds h d hd, rfl⟩

/-- **A star labelled by a star is that star** (support; ledger S0.psh). -/
theorem eq_of_vertexLabelOf_star {M : RawConstellation signature} {k m : Nat}
    (h : VertexLabelOf (Location.single o τ) M T k (.star m)) : k = m := by
  rcases h with ⟨d, -, he⟩ | ⟨-, he⟩
  · cases he
  · injection he with e
    exact e.symm

end NoMinus

/-! ## Lemma B's count

The correct saturated diagrams of `[−o(t)] ⊎ T` lie in two parts of the skeleton (F3's
components): the blank stars, each isolated, one class each (`shadowClassCountIn_blanks`); and the
point with the consumers, where the skeleton has at most one link, so is a forest, and saturation
reaches the whole of it (`shadowEquiv_of_saturated`). There the class count is `1` if there is no
consumer (the point stands alone) or some consumer's guard unifies with `t` (their one-edge
diagram), and `0` otherwise: a saturated diagram there has an edge, whose equation is `t` against
a guard (`unifiable_of_edge`). The stars are listed (`TestLists`), so no choice is made. -/

/-- **The consumers and the blank stars of a test, listed** (support; ledger G0.lemmaB): `cs`, the
stars with a `+` ray at `o`, and `bl`, the other stars, without repetition. With no `−` ray at `o`
and typing, the stars of `bl` hold pads only. -/
structure TestLists (o : StableSite) (T : RawConstellation signature) (cs bl : List Nat) :
    Prop where
  /-- The consumers. -/
  consumers : ∀ j, j ∈ cs ↔ HoldsPlusAt T j o
  /-- The blank stars. -/
  blanks : ∀ j, j ∈ bl ↔ Occurs T j ∧ ¬ HoldsPlusAt T j o
  /-- No blank star twice. -/
  nodup : bl.Nodup

section Count

variable {τ : CaseSort S.Base} {o : StableSite} {t : Term signature}
  {T : RawConstellation signature} {cs bl : List Nat}

/-- **The stars' skeleton vertices, from the lists** (support; ledger S0.H3c), with no choice: a
consumer is an alternative exactly when the list has another one. -/
theorem labelled_of_testLists (hl : TestLists o T cs bl) :
    Labelled (Location.single o τ) (point o t) T := by
  intro k hk
  rcases occurs_pointUnion hk with rfl | ⟨hk1, -⟩
  · exact ⟨_, vertexLabelOf_zero⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have hj : (2 * j + 1) / 2 = j := by omega
    by_cases hc : j ∈ cs
    · have hh := (hl.consumers j).mp hc
      cases hb : cs.any (fun j' => j' != j) with
      | true =>
          obtain ⟨j', hj', hne⟩ := List.any_eq_true.mp hb
          have hne' : j' ≠ j := bne_iff_ne.mp hne
          have hh' := (hl.consumers j').mp hj'
          refine ⟨.alt (sideOf (2 * j + 1)) o, .inl ⟨o, .inr ⟨by omega, ?_⟩, rfl⟩⟩
          rw [hj]
          exact ⟨⟨τ, rfl, ite_eq_left rfl⟩, hh, j', hne', hh'⟩
      | false =>
          refine ⟨.star (2 * j + 1), .inr ⟨?_, rfl⟩⟩
          rintro ⟨d, ⟨h0, -⟩ | ⟨-, ⟨τ', hd, -⟩, -, j', hne, hh'⟩⟩
          · omega
          · have hd' : d = o := hd
            subst hd'
            rw [hj] at hne
            have hmem : (cs.any fun j' => j' != j) = true :=
              List.any_eq_true.mpr ⟨j', (hl.consumers j').mpr hh', bne_iff_ne.mpr hne⟩
            rw [hb] at hmem
            cases hmem
    · exact ⟨_, vertexLabelOf_of_not_holds fun h => hc ((hl.consumers j).mpr h)⟩

/-- **A star of the test with no `+` ray at `o` is isolated** (support; ledger S0.H3c): its rays
are pads, with no partner. -/
theorem isolated_blank (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T) {j : Nat}
    (hj : ¬ HoldsPlusAt T j o) :
    Isolated (Location.single o τ) (point o t) T (.star (2 * j + 1)) := by
  intro k p hk hp
  have hk' := eq_of_vertexLabelOf_star hk
  subst hk'
  obtain ⟨j', q', hpc⟩ := hp
  rcases partnerC_pointUnion hT hm hpc with ⟨h0, -⟩ | ⟨-, -, -, g, hg⟩
  · omega
  · rw [show (2 * j + 1) / 2 = j by omega] at hg
    exact hj ⟨p, g, hg⟩

/-- **With no consumer, the point's star is isolated** (support; ledger S0.H3c). -/
theorem isolated_point (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (hno : ∀ j, ¬ HoldsPlusAt T j o) :
    Isolated (Location.single o τ) (point o t) T (.star 0) := by
  intro k p hk hp
  have hk' := eq_of_vertexLabelOf_star hk
  subst hk'
  obtain ⟨j, q, hpc⟩ := hp
  rcases partnerC_pointUnion hT hm hpc with ⟨-, -, -, g, hg⟩ | ⟨-, -, h1, -⟩
  · exact hno _ ⟨q, g, hg⟩
  · exact absurd h1 (by decide)

/-- **No edge of the skeleton leaves a blank star** (support; ledger S0.H3c). -/
theorem not_skelAdj_blank (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    {j : Nat} (hj : ¬ HoldsPlusAt T j o) (W : VertexLabel) :
    ¬ SkelAdj (Location.single o τ) (point o t) T (.star (2 * j + 1)) W := by
  rintro ⟨K, K', ⟨k, p, j', q, hK, -, hpc⟩, hKV, -⟩
  exact isolated_blank hT hm hj k p (hKV ▸ hK.vertexLabelOf) ⟨j', q, hpc⟩

/-- **The blank stars contribute one shadow class each** (support; ledger S0.psh; plan §3, F3's
isolated stars): the diagrams lying on them are their one-star diagrams, which no shadow
isomorphism identifies, since a star that is no alternative keeps its identity (plan §1.2 (c)). -/
theorem shadowClassCountIn_blanks (hU : PairUniverseCore (Location.single o τ) (point o t) T)
    (hm : NoMinusRayAt o T) (hl : TestLists o T cs bl) :
    ShadowClassCountIn (Location.single o τ) (point o t) T
      (fun V => ∃ j ∈ bl, V = .star (2 * j + 1)) bl.length := by
  have hT := hU.test.1
  have hb : ∀ {j}, j ∈ bl → Occurs T j ∧ ¬ HoldsPlusAt T j o := fun h => (hl.blanks _).mp h
  refine ⟨fun i => LinkDiagram.single _ _ (2 * bl[i.val]'i.isLt + 1)
      (LocalisedStellar.isSome_oneRay_union_odd (hb (List.getElem_mem i.isLt)).1),
    fun i => ⟨single_correctSaturated_of_isolated _
        (vertexLabelOf_of_not_holds (hb (List.getElem_mem i.isLt)).2)
        (isolated_blank hT hm (hb (List.getElem_mem i.isLt)).2),
      fun _ => ⟨_, vertexLabelOf_of_not_holds (hb (List.getElem_mem i.isLt)).2, _,
        List.getElem_mem i.isLt, rfl⟩⟩,
    fun i i' hii => ?_, fun δ hδ => ?_⟩
  · obtain ⟨iso⟩ := hii
    have h := (iso.vertexLabel ⟨0, Nat.one_pos⟩ (.star (2 * bl[i.val]'i.isLt + 1))).mp
      (vertexLabelOf_of_not_holds (hb (List.getElem_mem i.isLt)).2)
    have e := eq_of_vertexLabelOf_star h
    have e' : bl[i'.val]'i'.isLt = bl[i.val]'i.isLt := by
      change 2 * bl[i'.val]'i'.isLt + 1 = 2 * bl[i.val]'i.isLt + 1 at e
      omega
    have h₁ := hl.nodup.idxOf_getElem i.val i.isLt
    have h₂ := hl.nodup.idxOf_getElem i'.val i'.isLt
    rw [e'] at h₂
    exact Fin.ext (h₁.symm.trans h₂)
  · obtain ⟨V, hV, j, hj, rfl⟩ := hδ.2 ⟨0, δ.connected.1⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    exact ⟨⟨i, hi⟩, shadowEquiv_of_isolated oneSplit_single (isolated_blank hT hm (hb hj).2)
      ⟨_, hV⟩ ⟨⟨0, Nat.one_pos⟩, vertexLabelOf_of_not_holds (hb hj).2⟩⟩

/-- **The site of a site ray of `[−o(t)] ⊎ T` is `o`** (support; ledger S0.universe). -/
theorem site_eq_pointUnion (hT : Typed S (Location.single o τ) T) {k p : Nat} {b : Bool}
    {ℓ : StableSite} {u : Term signature}
    (h : (pairUnion (point o t) T).rayRef k p = some (LocalisedStellar.siteRay b ℓ u)) :
    ℓ = o := by
  rcases rayRef_pointUnion h with ⟨-, -, he⟩ | ⟨-, hT'⟩
  · exact (LocalisedStellar.siteRay_inj he).2.1
  · exact (siteRay_of_typed_single hT hT').1

/-- **`BundleRaysApart` holds at one case-typed site** (support; ledger S0.H3c): every bundle is
at `o` (F3's corrected hypothesis, record 7295017810). -/
theorem bundleRaysApart_point (hT : Typed S (Location.single o τ) T) :
    BundleRaysApart (Location.single o τ) (point o t) T := by
  intro k d p p' b ℓ u u' _ hr _ _ _
  rw [site_eq_pointUnion hT hr]
  exact .inr ⟨τ, rfl, ite_eq_left rfl⟩

/-- **`BundleRaysReached` holds at one case-typed site** (support; ledger S0.H3c), likewise. -/
theorem bundleRaysReached_point (hT : Typed S (Location.single o τ) T) :
    BundleRaysReached (Location.single o τ) (point o t) T := by
  intro k k' d p b ℓ u _ _ _ hr _
  rw [site_eq_pointUnion hT hr]
  exact .inl ⟨τ, rfl, ite_eq_left rfl⟩

/-- **A skeleton whose links all join two keys on two vertices is a forest** (support; ledger
S0.H3c): a walk that does not go back crosses that one edge at most once. -/
theorem skeletonForest_of_link {L : Location S} {M T : RawConstellation signature}
    {K₀ K₁ : SkelKey} (hne : K₀.vertex ≠ K₁.vertex)
    (h : ∀ K K', SkelLink L M T K K' → (K = K₀ ∧ K' = K₁) ∨ (K = K₁ ∧ K' = K₀)) :
    SkeletonForest L M T := by
  intro V ds hw
  match ds, hw with
  | [d], hw =>
      obtain ⟨hl, h1, h2⟩ := hw
      rcases h _ _ hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at h1
        rw [e2] at h2
        exact hne (h1.trans h2.symm)
      · rw [e1] at h1
        rw [e2] at h2
        exact hne (h2.trans h1.symm)
  | d :: d' :: ds, hw =>
      obtain ⟨hl, -, hv, hback, hrest⟩ := hw
      have hl' : SkelLink L M T d'.1 d'.2 := by
        cases ds with
        | nil => exact hrest.1
        | cons _ _ => exact hrest.1
      obtain ⟨d₁, d₂⟩ := d
      obtain ⟨d₁', d₂'⟩ := d'
      rcases h _ _ hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h _ _ hl' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩ <;>
        simp only at e1 e2 e1' e2' hv hback <;> subst e1 e2 e1' e2'
      · exact hne hv
      · exact hback rfl
      · exact hback rfl
      · exact hne hv.symm

/-- **The skeleton's links join the point's ray to the consumers' one key** (support; ledger
S0.H3c): H3_c (ii) at the point's ray puts all the consumers' rays in one key. -/
theorem skelLink_point_cases (hU : PairUniverseCore (Location.single o τ) (point o t) T)
    (hm : NoMinusRayAt o T) {j₀ q₀ : Nat} {g₀ : Term signature}
    (h₀ : T.rayRef j₀ q₀ = some (LocalisedStellar.siteRay true o g₀)) {K₀ : SkelKey}
    (hK₀ : SkelOf (Location.single o τ) (point o t) T (2 * j₀ + 1) q₀ K₀) {K K' : SkelKey}
    (h : SkelLink (Location.single o τ) (point o t) T K K') :
    (K = .ray 0 0 ∧ K' = K₀) ∨ (K = K₀ ∧ K' = .ray 0 0) := by
  have hT := hU.test.1
  obtain ⟨-, Γ₀, hg₀⟩ := siteRay_of_typed_single hT h₀
  have hp₀ := partnerC_point_guard (τ := τ) (plainTerm_of_point hU.member.1) hg₀.plainTerm h₀
  obtain ⟨k, p, j, q, hk, hj, hpc⟩ := h
  rcases partnerC_pointUnion hT hm hpc with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact .inl ⟨skelOf_zero hk, hU.h3c.skeleton 0 0 0 0 j q (2 * j₀ + 1) q₀ _ K' K₀ hk hk hpc hp₀
      hj hK₀⟩
  · exact .inr ⟨hU.h3c.skeleton 0 0 0 0 k p (2 * j₀ + 1) q₀ _ K K₀ skelOf_zero_zero
      skelOf_zero_zero hpc.symm hp₀ hk hK₀, skelOf_zero hj⟩

/-- **The link from the point's ray to a ray `r` of a star of the test** (support; ledger S0.psh).
-/
def pointLink {k : Nat} (r : IndexedRay (pairUnion (point o t) T) k)
    (hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t) r.value) :
    LinkEdge (pairUnion (point o t) T) (DualC (Location.single o τ)) where
  source := 0
  target := k
  left := ⟨1, fun _ => LocalisedStellar.siteRay false o t, rfl, ⟨0, Nat.one_pos⟩⟩
  right := r
  link := hlink

/-- **An index below `2` is `0` or `1`** (support; no ledger item). -/
theorem fin_two_eq_zero_or_one (v : Fin 2) : v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ := by
  obtain ⟨_ | _ | n, h⟩ := v
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd h (by omega)

/-- **The one-edge diagram of the point and a star of the test** (support; ledger S0.psh): the
point's star at vertex `0` and the test's at vertex `1`, joined by their link (`pointLink`). -/
def pointLinkDiagram {k : Nat} (r : IndexedRay (pairUnion (point o t) T) k)
    (hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t) r.value) :
    PairDiagram (Location.single o τ) (point o t) T where
  graph := ⟨2, 1, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  map :=
    { vertex := fun v => if v.val = 0 then 0 else k
      vertexDefined := fun v => by
        by_cases hv : v.val = 0
        · rw [ite_eq_left hv]
          exact occurs_pointUnion_zero
        · rw [ite_eq_right hv]
          unfold Occurs
          rw [r.found]
          rfl
      edge := fun _ => pointLink r hlink
      preservesSource := fun _ => rfl
      preservesTarget := fun _ => rfl }
  connected := ⟨by decide, fun u v => by
    rcases fin_two_eq_zero_or_one u with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one v with rfl | rfl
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

/-- **The one-edge diagram is correct when the guard unifies with `t`** (support; ledger S0.psh):
its one equation is `t` against the guard, each in its vertex's scope. -/
theorem pointLinkDiagram_correct {k : Nat} (r : IndexedRay (pairUnion (point o t) T) k)
    (hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t) r.value)
    {g : Term signature} (hr : r.value = LocalisedStellar.siteRay true o g) (ht : PlainTerm t)
    (hg : PlainTerm g) (hu : LocalisedStellar.Unifiable t g) :
    (pointLinkDiagram r hlink).Correct := by
  obtain ⟨α, β, hαβ⟩ := hu
  refine (pointLinkDiagram r hlink).correct_of_solves
    (ξ := fun v => if v.val = 0 then α else β) fun e => ?_
  exact ((pointLinkDiagram r hlink).edgeHolds_iff_payloads (e := e) rfl hr ht hg).mpr hαβ

/-- **The one-edge diagram is saturated** (support; ledger S0.psh): a linkable port is the point's
ray or a `+` ray at `o` of the consumer, which is its guard (`guard_unique`); both end the edge. -/
theorem pointLinkDiagram_saturated (hU : PairUniverseCore (Location.single o τ) (point o t) T)
    (hm : NoMinusRayAt o T) {j : Nat} (r : IndexedRay (pairUnion (point o t) T) (2 * j + 1))
    (hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t) r.value)
    {g : Term signature} (hr : r.value = LocalisedStellar.siteRay true o g) :
    (pointLinkDiagram r hlink).Saturated := by
  have hT := hU.test.1
  have ht := plainTerm_of_point hU.member.1
  have hrr : T.rayRef j r.index.val = some (LocalisedStellar.siteRay true o g) := by
    rw [← rayRef_pointUnion_odd (t := t), r.rayRef_eq, hr]
  obtain ⟨-, Γg, hg⟩ := siteRay_of_typed_single hT hrr
  have used0 : (pointLinkDiagram r hlink).PortUsed ⟨0, Nat.zero_lt_two⟩ 0 :=
    ⟨⟨0, Nat.one_pos⟩, false, rfl⟩
  have used1 : ∀ {pos g'}, T.rayRef j pos = some (LocalisedStellar.siteRay true o g') →
      (pointLinkDiagram r hlink).PortUsed ⟨1, Nat.one_lt_two⟩ pos := by
    intro pos g' hg'
    obtain ⟨-, Γ', hg'T⟩ := siteRay_of_typed_single hT hg'
    have e := guard_unique hU.h3c ht hg'T.plainTerm hg.plainTerm hg' hrr
    subst e
    exact ⟨⟨0, Nat.one_pos⟩, true, rfl⟩
  have hv0 : ∀ {v : Fin 2}, 0 = (if v.val = 0 then 0 else 2 * j + 1) →
      v = ⟨0, Nat.zero_lt_two⟩ := by
    intro v hv
    by_cases h0 : v.val = 0
    · exact Fin.ext h0
    · rw [ite_eq_right h0] at hv
      omega
  have hv1 : ∀ {v : Fin 2} {m : Nat}, m % 2 = 1 →
      m = (if v.val = 0 then 0 else 2 * j + 1) → v = ⟨1, Nat.one_lt_two⟩ ∧ m = 2 * j + 1 := by
    intro v m hm hv
    by_cases h0 : v.val = 0
    · rw [ite_eq_left h0] at hv
      exact absurd (hv ▸ hm) (by decide)
    · rw [ite_eq_right h0] at hv
      exact ⟨Fin.ext (show v.val = 1 by have := v.isLt; omega), hv⟩
  rintro ⟨v, pos⟩ ⟨out, d, hdv, hdp⟩
  have hpc : PartnerC (Location.single o τ) (pairUnion (point o t) T) d.source d.left.index.val
      d.target d.right.index.val := ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩
  rcases partnerC_pointUnion hT hm hpc with ⟨hs, hl, hto, g', hg'⟩ | ⟨ht0, hr0, hso, g', hg'⟩
  · cases out
    · change d.target = (if v.val = 0 then 0 else 2 * j + 1) at hdv
      change d.right.index.val = pos at hdp
      obtain ⟨rfl, he⟩ := hv1 hto hdv
      rw [show d.target / 2 = j by omega, hdp] at hg'
      exact used1 hg'
    · change d.source = (if v.val = 0 then 0 else 2 * j + 1) at hdv
      change d.left.index.val = pos at hdp
      rw [hs] at hdv
      obtain rfl := hv0 hdv
      rw [← hdp, hl]
      exact used0
  · cases out
    · change d.target = (if v.val = 0 then 0 else 2 * j + 1) at hdv
      change d.right.index.val = pos at hdp
      rw [ht0] at hdv
      obtain rfl := hv0 hdv
      rw [← hdp, hr0]
      exact used0
    · change d.source = (if v.val = 0 then 0 else 2 * j + 1) at hdv
      change d.left.index.val = pos at hdp
      obtain ⟨rfl, he⟩ := hv1 hso hdv
      rw [show d.source / 2 = j by omega, hdp] at hg'
      exact used1 hg'

/-- **An edge of a correct diagram joins the point to a consumer whose guard unifies with `t`**
(support; ledger S0.psh): its equation is the point's payload against the guard (F1's unscoped
reading, `LinkDiagram.solves_of_correct`). -/
theorem unifiable_of_edge (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (ht : PlainTerm t) {δ : PairDiagram (Location.single o τ) (point o t) T} (hδ : δ.Correct)
    (e : Fin δ.graph.edgeCount) :
    ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable t g := by
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ
  have hl : (pairUnion (point o t) T).rayRef (δ.map.vertex (δ.graph.source e))
      (δ.map.edge e).left.index.val = some (δ.map.edge e).left.value := δ.rayRef_endPort e false
  have hr : (pairUnion (point o t) T).rayRef (δ.map.vertex (δ.graph.target e))
      (δ.map.edge e).right.index.val = some (δ.map.edge e).right.value := δ.rayRef_endPort e true
  have hpc : PartnerC (Location.single o τ) (pairUnion (point o t) T)
      (δ.map.vertex (δ.graph.source e)) (δ.map.edge e).left.index.val
      (δ.map.vertex (δ.graph.target e)) (δ.map.edge e).right.index.val :=
    ⟨_, _, hl, hr, (δ.map.edge e).link⟩
  rcases partnerC_pointUnion hT hm hpc with ⟨hs, hp, hto, g, hg⟩ | ⟨ht0, hq, hso, g, hg⟩
  · rw [hs, hp, LocalisedStellar.rayRef_oneRay_union_zero] at hl
    have hr' : (pairUnion (point o t) T).rayRef (δ.map.vertex (δ.graph.target e))
        (δ.map.edge e).right.index.val = some (LocalisedStellar.siteRay true o g) := by
      rw [show δ.map.vertex (δ.graph.target e) = 2 * (δ.map.vertex (δ.graph.target e) / 2) + 1
        by omega, rayRef_pointUnion_odd]
      exact hg
    obtain ⟨-, _, hgT⟩ := siteRay_of_typed_single hT hg
    have heq := (δ.edgeHolds_iff_payloads (Option.some.inj hl).symm
      (Option.some.inj (hr.symm.trans hr')) ht hgT.plainTerm).mp (hξ e)
    exact ⟨_, _, g, hg, _, _, heq⟩
  · rw [ht0, hq, LocalisedStellar.rayRef_oneRay_union_zero] at hr
    have hl' : (pairUnion (point o t) T).rayRef (δ.map.vertex (δ.graph.source e))
        (δ.map.edge e).left.index.val = some (LocalisedStellar.siteRay true o g) := by
      rw [show δ.map.vertex (δ.graph.source e) = 2 * (δ.map.vertex (δ.graph.source e) / 2) + 1
        by omega, rayRef_pointUnion_odd]
      exact hg
    obtain ⟨-, _, hgT⟩ := siteRay_of_typed_single hT hg
    have heq := (δ.edgeHolds_iff_payloads (Option.some.inj (hl.symm.trans hl'))
      (Option.some.inj hr).symm hgT.plainTerm ht).mp (hξ e)
    exact ⟨_, _, g, hg, _, _, heq.symm⟩

/-- **A star whose skeleton vertex is no blank star's is the point's or a consumer's** (support;
ledger S0.H3c). -/
theorem star_cases_of_not_blank (hl : TestLists o T cs bl) {k : Nat}
    (hk : Occurs (pairUnion (point o t) T) k) {V : VertexLabel}
    (hV : VertexLabelOf (Location.single o τ) (point o t) T k V)
    (hnb : ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) : k = 0 ∨ ∃ j ∈ cs, k = 2 * j + 1 := by
  rcases occurs_pointUnion hk with rfl | ⟨hk1, hkT⟩
  · exact .inl rfl
  · refine .inr ⟨k / 2, ?_, by omega⟩
    by_cases hc : k / 2 ∈ cs
    · exact hc
    · exfalso
      have hnh : ¬ HoldsPlusAt T (k / 2) o := fun h => hc ((hl.consumers _).mpr h)
      have hb : k / 2 ∈ bl := (hl.blanks _).mpr ⟨hkT, hnh⟩
      have hk' : k = 2 * (k / 2) + 1 := by omega
      rw [hk'] at hV
      exact hnb ⟨k / 2, hb, vertexLabelOf_unique oneSplit_single hV
        (vertexLabelOf_of_not_holds hnh)⟩

/-- **The skeleton vertex of a star that is no blank star is joined to the point's** (support;
ledger S0.H3c): a consumer's guard is a partner of the point's ray. -/
theorem skelJoined_zero (hU : PairUniverseCore (Location.single o τ) (point o t) T)
    (hl : TestLists o T cs bl) {k : Nat}
    (hk : Occurs (pairUnion (point o t) T) k) {V : VertexLabel}
    (hV : VertexLabelOf (Location.single o τ) (point o t) T k V)
    (hnb : ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) :
    SkelJoined (Location.single o τ) (point o t) T V (.star 0) := by
  rcases star_cases_of_not_blank hl hk hV hnb with rfl | ⟨j, hj, rfl⟩
  · rw [vertexLabelOf_unique oneSplit_single hV vertexLabelOf_zero]
    exact .refl _
  · obtain ⟨q, g, hg⟩ := (hl.consumers j).mp hj
    obtain ⟨-, _, hgT⟩ := siteRay_of_typed_single hU.test.1 hg
    obtain ⟨K, hK, hKV⟩ := exists_skelOf_of_vertexLabelOf hV ((rayRef_pointUnion_odd j q).trans hg)
    exact .step ⟨K, .ray 0 0, ⟨_, _, _, _, hK, skelOf_zero_zero,
      (partnerC_point_guard (plainTerm_of_point hU.member.1) hgT.plainTerm hg).symm⟩, hKV,
      rfl⟩ (.refl _)

/-- **With no consumer, the point's part has one shadow class** (support; ledger S0.psh): the point
stands alone. -/
theorem shadowClassCountIn_point_isolated
    (hU : PairUniverseCore (Location.single o τ) (point o t) T) (hm : NoMinusRayAt o T)
    (hl : TestLists o T cs bl) (hno : cs = []) :
    ShadowClassCountIn (Location.single o τ) (point o t) T
      (fun V => ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) 1 := by
  have hT := hU.test.1
  have hno' : ∀ j, ¬ HoldsPlusAt T j o := fun j h => by
    have hm' := (hl.consumers j).mpr h
    rw [hno] at hm'
    cases hm'
  have hiso := isolated_point (t := t) hT hm hno'
  refine ⟨fun _ => LinkDiagram.single _ _ 0 occurs_pointUnion_zero,
    fun _ => ⟨single_correctSaturated_of_isolated _ vertexLabelOf_zero hiso,
      fun _ => ⟨_, vertexLabelOf_zero, fun ⟨j, _, he⟩ => by injection he with e; omega⟩⟩,
    fun i i' _ => Fin.ext (by have := i.isLt; have := i'.isLt; omega), fun δ hδ =>
      ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
  obtain ⟨V, hV, hnb⟩ := hδ.2 ⟨0, δ.connected.1⟩
  rcases star_cases_of_not_blank hl (δ.map.vertexDefined _) hV hnb with hk0 | ⟨j, hj, -⟩
  · exact shadowEquiv_of_isolated oneSplit_single hiso
      ⟨⟨0, δ.connected.1⟩, by rw [hk0]; exact vertexLabelOf_zero⟩
      ⟨⟨0, Nat.one_pos⟩, vertexLabelOf_zero⟩
  · rw [hno] at hj
    cases hj

/-- **With a consumer whose guard unifies with `t`, the point's part has one shadow class**
(support; ledger S0.psh): the one-edge diagram of the point and that consumer, correct and
saturated; the skeleton there is a forest with one edge (`skeletonForest_of_link`), F3's corrected
hypotheses hold at the one case-typed site, so every saturated diagram there has its shadow
(`shadowEquiv_of_saturated`). -/
theorem shadowClassCountIn_point_of_unifiable
    (hU : PairUniverseCore (Location.single o τ) (point o t) T) (hm : NoMinusRayAt o T)
    (hl : TestLists o T cs bl) {j₀ q₀ : Nat} {g₀ : Term signature} (h₀ : GuardAt T j₀ o q₀ g₀)
    (hu : LocalisedStellar.Unifiable t g₀) :
    ShadowClassCountIn (Location.single o τ) (point o t) T
      (fun V => ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) 1 := by
  have hT := hU.test.1
  have ht := plainTerm_of_point hU.member.1
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  obtain ⟨-, Γ₀, hg₀⟩ := siteRay_of_typed_single hT h₀
  have hX₀ : (pairUnion (point o t) T).rayRef (2 * j₀ + 1) q₀ =
      some (LocalisedStellar.siteRay true o g₀) := (rayRef_pointUnion_odd j₀ q₀).trans h₀
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hX₀
  have hlink : DualC (Location.single o τ) (LocalisedStellar.siteRay false o t) r.value := by
    rw [hrv]
    exact dualC_of_caseTyped (b := false) hct ht hg₀.plainTerm
  have hδ₀ : (pointLinkDiagram r hlink).CorrectSaturated :=
    ⟨pointLinkDiagram_correct r hlink hrv ht hg₀.plainTerm hu,
      pointLinkDiagram_saturated hU hm r hlink hrv⟩
  have hlab := labelled_of_testLists (τ := τ) (t := t) hl
  have hlies : (pointLinkDiagram r hlink).LiesIn (fun V => ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) := by
    intro v
    obtain ⟨V, hV⟩ := hlab _ ((pointLinkDiagram r hlink).map.vertexDefined v)
    refine ⟨V, hV, fun ⟨j, hj, he⟩ => ?_⟩
    subst he
    have hk := eq_of_vertexLabelOf_star hV
    have hb := (hl.blanks j).mp hj
    rcases fin_two_eq_zero_or_one v with rfl | rfl
    · change 0 = 2 * j + 1 at hk
      omega
    · change 2 * j₀ + 1 = 2 * j + 1 at hk
      have hjj : j = j₀ := by omega
      subst hjj
      exact hb.2 ⟨q₀, g₀, h₀⟩
  refine ⟨fun _ => pointLinkDiagram r hlink, fun _ => ⟨hδ₀, hlies⟩,
    fun i i' _ => Fin.ext (by have := i.isLt; have := i'.isLt; omega),
    fun δ hδ => ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
  obtain ⟨mδ⟩ := LinkDiagram.SkelMap.ofLabelled hlab δ
  obtain ⟨m₀⟩ := LinkDiagram.SkelMap.ofLabelled hlab (pointLinkDiagram r hlink)
  obtain ⟨K₀, hK₀, -⟩ := exists_skelOf_of_vertexLabelOf (m₀.vertexLabel ⟨1, Nat.one_lt_two⟩) hX₀
  have hne : (SkelKey.ray 0 0).vertex ≠ K₀.vertex := by
    intro he
    have hv := hK₀.vertexLabelOf
    rw [← he] at hv
    have h : 2 * j₀ + 1 = 0 := eq_of_vertexLabelOf_star (m := 0) hv
    omega
  have hF : SkeletonForest (Location.single o τ) (point o t) T :=
    skeletonForest_of_link hne fun _ _ h => skelLink_point_cases hU hm h₀ hK₀ h
  have h0 : m₀.vertex ⟨0, Nat.zero_lt_two⟩ = .star 0 :=
    vertexLabelOf_unique oneSplit_single (m₀.vertexLabel _) vertexLabelOf_zero
  obtain ⟨V, hV, hnb⟩ := hδ.2 ⟨0, δ.connected.1⟩
  have hVm : V = mδ.vertex ⟨0, δ.connected.1⟩ :=
    vertexLabelOf_unique oneSplit_single hV (mδ.vertexLabel _)
  refine shadowEquiv_of_saturated hU.h3c (keyRaysApart_of_h3c hU.h3c (bundleRaysApart_point hT))
    (keysReached_of_universe hU (bundleRaysReached_point hT)) hF mδ m₀ hδ.1.2 hδ₀.2
    ⟨⟨0, δ.connected.1⟩, ⟨0, Nat.zero_lt_two⟩, ?_⟩
  rw [← hVm, h0]
  exact skelJoined_zero hU hl (δ.map.vertexDefined _) hV hnb

/-- **With consumers none of whose guards unify with `t`, the point's part has no shadow class**
(support; ledger S0.psh): a saturated diagram there has an edge, which its correctness would
solve (`unifiable_of_edge`). -/
theorem shadowClassCountIn_point_zero
    (hU : PairUniverseCore (Location.single o τ) (point o t) T) (hm : NoMinusRayAt o T)
    (hl : TestLists o T cs bl) (hne : cs ≠ [])
    (hno : ∀ j q g, GuardAt T j o q g → ¬ LocalisedStellar.Unifiable t g) :
    ShadowClassCountIn (Location.single o τ) (point o t) T
      (fun V => ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) 0 := by
  have hT := hU.test.1
  have ht := plainTerm_of_point hU.member.1
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun δ hδ => ?_⟩
  exfalso
  obtain ⟨V, hV, hnb⟩ := hδ.2 ⟨0, δ.connected.1⟩
  have hpart : ∃ p, HasPartner (Location.single o τ) (pairUnion (point o t) T)
      (δ.map.vertex ⟨0, δ.connected.1⟩) p := by
    rcases star_cases_of_not_blank hl (δ.map.vertexDefined _) hV hnb with hk0 | ⟨j, hj, hkj⟩
    · obtain ⟨j₁, hj₁⟩ := List.exists_mem_of_ne_nil cs hne
      obtain ⟨q, g, hg⟩ := (hl.consumers j₁).mp hj₁
      obtain ⟨-, _, hgT⟩ := siteRay_of_typed_single hT hg
      exact ⟨0, 2 * j₁ + 1, q, by rw [hk0]; exact partnerC_point_guard ht hgT.plainTerm hg⟩
    · obtain ⟨q, g, hg⟩ := (hl.consumers j).mp hj
      obtain ⟨-, _, hgT⟩ := siteRay_of_typed_single hT hg
      exact ⟨q, 0, 0, by rw [hkj]; exact (partnerC_point_guard ht hgT.plainTerm hg).symm⟩
  obtain ⟨p, hp⟩ := hpart
  obtain ⟨e, -, -⟩ := hδ.1.2 ⟨⟨0, δ.connected.1⟩, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
  obtain ⟨j, q, g, hg, hu⟩ := unifiable_of_edge hT hm ht hδ.1.1 e
  exact hno j q g hg hu

/-- **Lemma B's count, for a test with listed consumers and blank stars** (support; ledger
G0.lemmaB; TFa record 7230024791 §1, "Why (Lemma B, checked)", as corrected): against `[−o(t)]`,
a test of the pair's universe with no `−` ray at `o` has [no consumer, or a guard unifying with
`t`] + `k` shadow classes, `k` its blank stars. The parts add (`ClassCount.add`, F3), with no
choice. -/
theorem shadowClassCount_of_testLists
    (hU : PairUniverseCore (Location.single o τ) (point o t) T) (hm : NoMinusRayAt o T)
    (hl : TestLists o T cs bl) :
    ((cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable t g) →
        ShadowClassCount (Location.single o τ) (point o t) T (1 + bl.length)) ∧
      ((cs ≠ [] ∧ ∀ j q g, GuardAt T j o q g → ¬ LocalisedStellar.Unifiable t g) →
        ShadowClassCount (Location.single o τ) (point o t) T bl.length) := by
  have hT := hU.test.1
  have hlab := labelled_of_testLists (τ := τ) (t := t) hl
  have hsplit : ∀ {n : Nat}, ShadowClassCountIn (Location.single o τ) (point o t) T
      (fun V => ¬ ∃ j ∈ bl, V = .star (2 * j + 1)) n →
        ShadowClassCount (Location.single o τ) (point o t) T (n + bl.length) := fun h₁ =>
    ClassCount.add (fun δ _ h h' => δ.liesIn_disjoint oneSplit_single (fun _ h1 h2 => h1 h2) h h')
      (fun _ _ _ _ ⟨i⟩ => ⟨i.liesIn_iff _, i.liesIn_iff _⟩)
      (fun δ _ => δ.liesIn_or oneSplit_single
        (fun _ _ adj _ ⟨j, hj, hW⟩ => not_skelAdj_blank hT hm ((hl.blanks j).mp hj).2 _
          (hW ▸ adj.symm))
        (fun _ _ adj ⟨j, hj, hV⟩ => absurd (hV ▸ adj) (not_skelAdj_blank hT hm
          ((hl.blanks j).mp hj).2 _))
        (fun k hk => by
          obtain ⟨V, hV⟩ := hlab k hk
          by_cases hb : ∃ j ∈ bl, V = .star (2 * j + 1)
          · exact ⟨V, hV, .inr hb⟩
          · exact ⟨V, hV, .inl hb⟩))
      h₁ (shadowClassCountIn_blanks hU hm hl)
  refine ⟨fun h => ?_, fun ⟨hne, hno⟩ => ?_⟩
  · rcases h with h | ⟨j, q, g, hg, hu⟩
    · exact hsplit (shadowClassCountIn_point_isolated hU hm hl h)
    · exact hsplit (shadowClassCountIn_point_of_unifiable hU hm hl hg hu)
  · have h := hsplit (shadowClassCountIn_point_zero hU hm hl hne hno)
    rwa [Nat.zero_add] at h

end Count

/-! ## Lemma B's normal form

A test with no `−` ray at the site is, up to pads and renaming, its consumers followed by its blank
stars. The proof lists the stars of the test (`presentationEquivalent_ofList`), splits the list
into consumers and blank stars (a permutation, R00's `ofList_perm`), and matches each star with
its normal form, by its erasure (`eraseStar_consumer`, `eraseStar_blank`). Whether a star holds a
`+` ray is decided classically, as R00's erasure decides plainness. -/

section NormalForm

/-- **The indices below `k` are distinct** (support; no ledger item), proved by hand: core's
`List.nodup_range` uses `Classical.choice`. -/
theorem range_nodup (k : Nat) : (List.range k).Nodup :=
  List.pairwise_iff_getElem.mpr fun i j _ _ hij => by
    rw [List.getElem_range, List.getElem_range]
    exact Nat.ne_of_lt hij

/-- **One witness for each member of a list, as a list** (support; no ledger item), without the
axiom of choice. -/
theorem exists_list_of_forall {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) →
      ∃ m : List β, m.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < m.length), R l[i] m[i]
  | [], _ => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: l, h => by
      obtain ⟨b, hb⟩ := h a List.mem_cons_self
      obtain ⟨m, hm, hR⟩ := exists_list_of_forall l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
      refine ⟨b :: m, by rw [List.length_cons, List.length_cons, hm], fun i hi hi' => ?_⟩
      cases i with
      | zero => exact hb
      | succ i =>
          exact hR i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

/-- **A filter that keeps nothing** (support; no ledger item), proved by hand: core's
`List.filter_eq_nil_iff` uses `Classical.choice`. -/
theorem filter_eq_nil_of {α : Type} {P : α → Bool} :
    ∀ {l : List α}, (∀ (q : Nat) (y : α), l[q]? = some y → P y = false) → l.filter P = []
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filter_cons, ite_eq_right (by rw [h 0 a rfl]; decide)]
      exact filter_eq_nil_of fun q y hy => h (q + 1) y (by rw [List.getElem?_cons_succ]; exact hy)

/-- **A filter that keeps one element** (support; no ledger item). -/
theorem filter_eq_singleton {α : Type} {P : α → Bool} :
    ∀ {l : List α} {p : Nat} {x : α}, l[p]? = some x → P x = true →
      (∀ q y, l[q]? = some y → P y = true → q = p) → l.filter P = [x]
  | [], _, _, h, _, _ => by cases h
  | a :: l, 0, x, h, hx, huniq => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have hnil : l.filter P = [] := filter_eq_nil_of fun q y hy => by
        cases hPy : P y
        · rfl
        · have := huniq (q + 1) y (by rw [List.getElem?_cons_succ]; exact hy) hPy
          omega
      rw [List.filter_cons, ite_eq_left hx, hnil]
  | a :: l, p + 1, x, h, hx, huniq => by
      rw [List.getElem?_cons_succ] at h
      have ha : P a = false := by
        cases hPa : P a
        · rfl
        · exact absurd (huniq 0 a rfl hPa) (by omega)
      rw [List.filter_cons, ite_eq_right (by rw [ha]; decide)]
      exact filter_eq_singleton h hx fun q y hy hPy => by
        have := huniq (q + 1) y (by rw [List.getElem?_cons_succ]; exact hy) hPy
        omega

/-- **A star with one ray that is not plain erases to that ray** (support; ledger S0.interface).
-/
theorem eraseStar_of_one {s : RawStar signature} {p : Fin s.1} (hp : ¬ PlainTerm (s.2 p))
    (hothers : ∀ i, ¬ PlainTerm (s.2 i) → i = p) :
    LocalisedStellar.eraseStar s = listStar [s.2 p] := by
  show listStar _ = _
  congr 1
  refine filter_eq_singleton (p := p.val) ?_ (by simp only [decide_eq_true_eq]; exact hp)
    fun q y hy hPy => ?_
  · rw [List.getElem?_ofFn, dite_eq_left p.isLt]
  · rw [List.getElem?_ofFn] at hy
    split at hy
    · rename_i hq
      obtain rfl := Option.some.inj hy
      exact congrArg Fin.val (hothers ⟨q, hq⟩ (by simp only [decide_eq_true_eq] at hPy; exact hPy))
    · cases hy

/-- **A star of pads erases to the blank star** (support; ledger S0.interface). -/
theorem eraseStar_of_plain {s : RawStar signature} (h : ∀ i, PlainTerm (s.2 i)) :
    LocalisedStellar.eraseStar s = listStar [] := by
  show listStar _ = _
  congr 1
  refine List.filter_eq_nil_iff.mpr fun y hy hPy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  simp only [decide_eq_true_eq] at hPy
  exact hPy (h i)

/-- **Stars with one erasure are `~E`** (support; ledger S0.interface). -/
theorem eStar_of_eraseStar_eq {s s' : RawStar signature}
    (h : LocalisedStellar.eraseStar s = LocalisedStellar.eraseStar s') :
    LocalisedStellar.EStar s s' :=
  LocalisedStellar.eStar_iff.mpr (by rw [h]; exact LocalisedStellar.eStar_iff.mp (.refl s'))

/-- **A finite constellation presents the list of its stars** (support; ledger S0.interface), in
the order of their indices. No choice. -/
theorem presentationEquivalent_ofList {Φ : RawConstellation signature} {N : Nat}
    (hN : Φ.SupportBelow N) :
    Φ.PresentationEquivalent (RawConstellation.ofList
      (((List.range N).filter fun k => (Φ k).isSome).map fun k => (Φ k).getD blankStar)) := by
  let enum := (List.range N).filter fun k => (Φ k).isSome
  have hmem : ∀ k, k ∈ enum ↔ (Φ k).isSome := fun k => by
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : enum.Nodup := (range_nodup N).sublist List.filter_sublist
  have hidx : ∀ k, (Φ k).isSome → enum.idxOf k < enum.length := fun k h =>
    List.idxOf_lt_length_of_mem ((hmem k).mpr h)
  have hlen : (enum.map fun k => (Φ k).getD blankStar).length = enum.length := List.length_map _
  have hfwd : ∀ o : Φ.Occurrence,
      (RawConstellation.ofList (enum.map fun k => (Φ k).getD blankStar)
        (enum.idxOf o.val)).isSome :=
    fun o => RawConstellation.ofList_isSome_iff.mpr (by rw [hlen]; exact hidx _ o.property)
  have hbwd : ∀ o : (RawConstellation.ofList (enum.map fun k => (Φ k).getD blankStar)).Occurrence,
      o.val < enum.length := fun o => by
    rw [← hlen]
    exact RawConstellation.ofList_isSome_iff.mp o.property
  refine ⟨RawConstellation.PresentationEquiv.ofOccurrences
    { forward := fun o => ⟨enum.idxOf o.val, hfwd o⟩
      backward := fun o => ⟨enum[o.val]'(hbwd o), (hmem _).mp (List.getElem_mem _)⟩
      leftInv := fun o => Subtype.ext (List.getElem_idxOf (hidx o.val o.property))
      rightInv := fun o => Subtype.ext (hnd.idxOf_getElem _ (hbwd o)) }
    fun o => ?_⟩
  rw [RawConstellation.ofList_starAt]
  show Φ.starAt o = (enum.map fun k => (Φ k).getD blankStar)[enum.idxOf o.val]'_
  rw [List.getElem_map]
  have he : enum[enum.idxOf o.val]'(hidx _ o.property) = o.val :=
    List.getElem_idxOf (hidx o.val o.property)
  rw [he]
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp o.property
  rw [starAt_of_eq_some hs, hs, Option.getD_some]

/-- **Two lists of stars that are `~E` position by position are `~E`** (support; ledger
S0.interface). -/
theorem erasedEquivalent_ofList {L L' : List (RawStar signature)} (hlen : L.length = L'.length)
    (h : ∀ i (hi : i < L.length) (hi' : i < L'.length), LocalisedStellar.EStar L[i] L'[i]) :
    LocalisedStellar.ErasedEquivalent (RawConstellation.ofList L) (RawConstellation.ofList L') := by
  have hf : ∀ o : (RawConstellation.ofList L).Occurrence,
      (RawConstellation.ofList L' o.val).isSome :=
    fun o => RawConstellation.ofList_isSome_iff.mpr
      (by rw [← hlen]; exact RawConstellation.ofList_isSome_iff.mp o.property)
  have hb : ∀ o : (RawConstellation.ofList L').Occurrence,
      (RawConstellation.ofList L o.val).isSome :=
    fun o => RawConstellation.ofList_isSome_iff.mpr
      (by rw [hlen]; exact RawConstellation.ofList_isSome_iff.mp o.property)
  refine LocalisedStellar.erasedEquivalent_iff_stars.mpr
    ⟨⟨fun o => ⟨o.val, hf o⟩, fun o => ⟨o.val, hb o⟩, fun _ => rfl, fun _ => rfl⟩, fun o => ?_⟩
  rw [RawConstellation.ofList_starAt, RawConstellation.ofList_starAt]
  exact h _ _ _

/-- **A one-ray star with a site ray erases to itself** (support; ledger S0.interface). -/
theorem eraseStar_unaryStar {x : Term signature} (hx : ¬ PlainTerm x) :
    LocalisedStellar.eraseStar (unaryStar x) = listStar [x] :=
  eraseStar_of_one (s := unaryStar x) (p := ⟨0, Nat.one_pos⟩) hx
    fun i _ => Fin.ext (by have h : i.val < 1 := i.isLt; show i.val = 0; omega)

/-- **The blank star erases to itself** (support; ledger S0.interface). -/
theorem eraseStar_blankStar : LocalisedStellar.eraseStar blankStar = listStar [] :=
  eraseStar_of_plain fun i => i.elim0

end NormalForm

section NormalFormTest

variable {τ : CaseSort S.Base} {o : StableSite} {T : RawConstellation signature}

/-- **A consumer of a test with no `−` ray at `o` erases to its guard's one-ray consumer**
(support; ledger S0.interface), given at most one `+` ray at `o` in each star. -/
theorem eraseStar_consumer (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (hone : ∀ j q q' g g', T.rayRef j q = some (LocalisedStellar.siteRay true o g) →
      T.rayRef j q' = some (LocalisedStellar.siteRay true o g') → q = q')
    {j q : Nat} {g : Term signature} {s : RawStar signature} (hs : T j = some s)
    (hg : GuardAt T j o q g) :
    LocalisedStellar.eraseStar s = listStar [LocalisedStellar.siteRay true o g] := by
  have hq : q < s.1 := by
    have := LocalisedStellar.rayRef_of_some hs q
    rw [hg] at this
    split at this
    · assumption
    · cases this
  have hsq : s.2 ⟨q, hq⟩ = LocalisedStellar.siteRay true o g := by
    have := LocalisedStellar.rayRef_of_some hs q
    rw [hg, dite_eq_left hq] at this
    exact (Option.some.inj this).symm
  rw [← hsq]
  refine eraseStar_of_one (by rw [hsq]; exact LocalisedStellar.siteRay_not_plain) fun i hi => ?_
  have hri : T.rayRef j i.val = some (s.2 i) := by
    rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left i.isLt]
  rcases plain_or_plus hT hm hri with hp | ⟨g', hg', -⟩
  · exact absurd hp hi
  · rw [hg'] at hri
    exact Fin.ext (hone _ _ _ _ _ hri hg)

/-- **A star of such a test with no `+` ray at `o` erases to the blank star** (support; ledger
S0.interface): its rays are pads. -/
theorem eraseStar_blank (hT : Typed S (Location.single o τ) T) (hm : NoMinusRayAt o T) {j : Nat}
    {s : RawStar signature} (hs : T j = some s) (hj : ¬ HoldsPlusAt T j o) :
    LocalisedStellar.eraseStar s = listStar [] := by
  refine eraseStar_of_plain fun i => ?_
  have hri : T.rayRef j i.val = some (s.2 i) := by
    rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left i.isLt]
  rcases plain_or_plus hT hm hri with hp | ⟨g', hg', -⟩
  · exact hp
  · rw [hg'] at hri
    exact (hj ⟨_, _, hri⟩).elim

open Classical in
/-- **The normal form of a test with no `−` ray at the site** (support; ledger G0.lemmaB; TFa
record 7230024791 §1): a test typed at `{o : τ}`, finite, with no `−` ray at `o`, well-shaped
splits and at most one `+` ray at `o` in each star, is `~E` to `G ⊎ k` blank stars, `G` its
consumers' guards, in `T_τ` and pairwise non-unifiable (H3_c (i)), and `k` its blank stars. `G`
is empty iff the test has no consumer, and a term unifies with a guard of `G` iff it unifies
with a consumer's guard. Whether a star holds a `+` ray is decided classically. -/
theorem exists_normalForm (hT : UniverseOne (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (hs : SplitsWellShaped (Location.single o τ) T)
    (hone : ∀ j q q' g g', T.rayRef j q = some (LocalisedStellar.siteRay true o g) →
      T.rayRef j q' = some (LocalisedStellar.siteRay true o g') → q = q') :
    ∃ (cs bl : List Nat) (G : GuardFamily S), TestLists o T cs bl ∧
      WellSortedFamily S τ G ∧ DisjointFamily S G ∧
      LocalisedStellar.ErasedEquivalent T ((familyConsumers o G).disjointUnion (blanks bl.length)) ∧
      (G = [] ↔ cs = []) ∧
      ∀ u, (∃ g ∈ G, LocalisedStellar.Unifiable u g.2) ↔
        ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable u g := by
  obtain ⟨hTy, N, hN⟩ := hT
  let enum := (List.range N).filter fun k => (T k).isSome
  let isC : Nat → Bool := fun j => decide (HoldsPlusAt T j o)
  let cs := enum.filter isC
  let bl := enum.filter fun j => !isC j
  let st : Nat → RawStar signature := fun k => (T k).getD blankStar
  have hmem : ∀ k, k ∈ enum ↔ Occurs T k := fun k => by
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hocc : ∀ {j}, HoldsPlusAt T j o → Occurs T j := fun ⟨_, _, h⟩ =>
    RawConstellation.isSome_of_rayRef h
  have hl : TestLists o T cs bl :=
    { consumers := fun j => by
        rw [List.mem_filter, hmem]
        exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hocc h, decide_eq_true h⟩⟩
      blanks := fun j => by
        rw [List.mem_filter, hmem, Bool.not_eq_true', decide_eq_false_iff_not]
      nodup := ((range_nodup N).sublist List.filter_sublist).sublist List.filter_sublist }
  have hcsnd : cs.Nodup :=
    ((range_nodup N).sublist List.filter_sublist).sublist List.filter_sublist
  have hguard : ∀ j ∈ cs, ∃ g : SortCtx S × Term signature,
      ∃ q, GuardAt T j o q g.2 ∧ InT S g.1 τ g.2 := by
    intro j hj
    obtain ⟨q, g, hg⟩ := (hl.consumers j).mp hj
    obtain ⟨-, Γ, hΓ⟩ := siteRay_of_typed_single hTy hg
    exact ⟨(Γ, g), q, hg, hΓ⟩
  obtain ⟨G, hGlen, hGR⟩ := exists_list_of_forall cs hguard
  have hstar : ∀ {j} {s : RawStar signature}, T j = some s → st j = s := fun hs => by
    show (T _).getD blankStar = _
    rw [hs, Option.getD_some]
  have hsome : ∀ {j}, Occurs T j → ∃ s, T j = some s := fun h => Option.isSome_iff_exists.mp h
  refine ⟨cs, bl, G, hl, ?_, ?_, ?_, ?_, fun u => ⟨?_, ?_⟩⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨-, -, hin⟩ := hGR i (hGlen ▸ hi) hi
    exact hin
  · refine List.pairwise_iff_getElem.mpr fun i i' hi hi' hlt => ?_
    obtain ⟨q, hq, -⟩ := hGR i (hGlen ▸ hi) hi
    obtain ⟨q', hq', -⟩ := hGR i' (hGlen ▸ hi') hi'
    have hne : cs[i]'(hGlen ▸ hi) ≠ cs[i']'(hGlen ▸ hi') := fun he => by
      have h₁ := hcsnd.idxOf_getElem i (hGlen ▸ hi)
      have h₂ := hcsnd.idxOf_getElem i' (hGlen ▸ hi')
      rw [he] at h₁
      omega
    have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
    exact hs.disjoint _ _ o ⟨hct, ⟨_, _, hq⟩, _, Ne.symm hne, ⟨_, _, hq'⟩⟩
      ⟨hct, ⟨_, _, hq'⟩, _, hne, ⟨_, _, hq⟩⟩ hne _ _ _ _ hq hq'
  · have hperm : (enum.map st).Perm (cs.map st ++ bl.map st) := by
      rw [← List.map_append]
      exact ((List.filter_append_perm isC enum).map st).symm
    have e₁ : LocalisedStellar.ErasedEquivalent T (RawConstellation.ofList (enum.map st)) :=
      LocalisedStellar.ErasedEquivalent.of_equivalent (presentationEquivalent_ofList hN)
    have e₂ : LocalisedStellar.ErasedEquivalent (RawConstellation.ofList (enum.map st))
        ((RawConstellation.ofList (cs.map st)).disjointUnion
          (RawConstellation.ofList (bl.map st))) := by
      obtain ⟨e⟩ := RawConstellation.ofList_perm hperm
      exact LocalisedStellar.ErasedEquivalent.of_equivalent
        ⟨e.trans (RawConstellation.ofListAppend _ _)⟩
    have e₃ : LocalisedStellar.ErasedEquivalent (RawConstellation.ofList (cs.map st))
        (familyConsumers o G) := by
      refine erasedEquivalent_ofList (by simp only [List.length_map, hGlen]) fun i hi hi' => ?_
      have hi₁ : i < cs.length := by simpa using hi
      have hi₂ : i < G.length := hGlen ▸ hi₁
      obtain ⟨q, hq, -⟩ := hGR i hi₁ hi₂
      obtain ⟨s, hs⟩ := hsome (hocc ⟨_, _, hq⟩)
      have h₁ : (cs.map st)[i] = s := by rw [List.getElem_map]; exact hstar hs
      have h₂ : ((G.map Prod.snd).map fun g =>
          unaryStar (LocalisedStellar.siteRay true o g))[i]'(by simpa using hi₂) =
          unaryStar (LocalisedStellar.siteRay true o (G[i]'hi₂).2) := by
        rw [List.getElem_map, List.getElem_map]
      change LocalisedStellar.EStar _ (((G.map Prod.snd).map fun g =>
          unaryStar (LocalisedStellar.siteRay true o g))[i]'(by simpa using hi₂))
      rw [h₁, h₂]
      exact eStar_of_eraseStar_eq ((eraseStar_consumer hTy hm hone hs hq).trans
        (eraseStar_unaryStar LocalisedStellar.siteRay_not_plain).symm)
    have e₄ : LocalisedStellar.ErasedEquivalent (RawConstellation.ofList (bl.map st))
        (blanks bl.length) := by
      refine erasedEquivalent_ofList (by simp only [List.length_map, List.length_replicate])
        fun i hi hi' => ?_
      have hi₁ : i < bl.length := by simpa using hi
      have hb := (hl.blanks _).mp (List.getElem_mem hi₁)
      obtain ⟨s, hs⟩ := hsome hb.1
      have h₁ : (bl.map st)[i] = s := by rw [List.getElem_map]; exact hstar hs
      change LocalisedStellar.EStar _ ((List.replicate bl.length blankStar)[i]'hi')
      rw [h₁, List.getElem_replicate]
      exact eStar_of_eraseStar_eq ((eraseStar_blank hTy hm hs hb.2).trans eraseStar_blankStar.symm)
    exact e₁.trans (e₂.trans (LocalisedStellar.erasedEquivalent_disjointUnion e₃ e₄))
  · constructor
    · intro h
      rw [h] at hGlen
      exact List.eq_nil_of_length_eq_zero hGlen.symm
    · intro h
      rw [h] at hGlen
      exact List.eq_nil_of_length_eq_zero hGlen
  · rintro ⟨g, hg, hu⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨q, hq, -⟩ := hGR i (hGlen ▸ hi) hi
    exact ⟨_, q, _, hq, hu⟩
  · rintro ⟨j, q, g, hg, hu⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl.consumers j).mpr ⟨_, _, hg⟩)
    obtain ⟨q', hq', -⟩ := hGR i hi (hGlen ▸ hi)
    have hqq := hone _ _ _ _ _ hg hq'
    subst hqq
    have he : some (LocalisedStellar.siteRay true o g) =
        some (LocalisedStellar.siteRay true o (G[i]'(hGlen ▸ hi)).2) :=
      (show T.rayRef _ _ = _ from hg).symm.trans hq'
    obtain ⟨-, -, he⟩ := LocalisedStellar.siteRay_inj (Option.some.inj he)
    exact ⟨_, List.getElem_mem (hGlen ▸ hi), he ▸ hu⟩

end NormalFormTest

/-! ## Shadow equivalence is an equivalence, so a count of one is unique -/

section Equivalence

variable {L : Location S} {M T : RawConstellation signature}

/-- **The inverse of a shadow isomorphism** (support; ledger S0.psh). -/
def ShadowIso.symm {δ ε : PairDiagram L M T} (i : ShadowIso L M T δ ε) : ShadowIso L M T ε δ where
  vertex := i.vertex.symm
  edge := i.edge.symm
  vertexLabel w lab := by
    have h := i.vertexLabel (i.vertex.backward w) lab
    rw [i.vertex.rightInv] at h
    exact h.symm
  edgeEnds e := by
    obtain ⟨c, hc⟩ := i.edgeEnds (i.edge.backward e)
    refine ⟨c, fun b => ?_⟩
    obtain ⟨h1, h2⟩ := hc (b ^^ c)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, i.edge.rightInv] at h1 h2
    exact ⟨by show i.vertex.backward _ = _; rw [← h1, i.vertex.leftInv]; rfl,
      fun lab => (h2 lab).symm⟩

/-- **The composite of two shadow isomorphisms** (support; ledger S0.psh). -/
def ShadowIso.trans {δ γ ε : PairDiagram L M T} (i : ShadowIso L M T δ γ)
    (i' : ShadowIso L M T γ ε) : ShadowIso L M T δ ε where
  vertex := i.vertex.trans i'.vertex
  edge := i.edge.trans i'.edge
  vertexLabel v lab := (i.vertexLabel v lab).trans (i'.vertexLabel _ lab)
  edgeEnds e := by
    obtain ⟨c₁, hc₁⟩ := i.edgeEnds e
    obtain ⟨c₂, hc₂⟩ := i'.edgeEnds (i.edge.forward e)
    refine ⟨c₁ ^^ c₂, fun b => ?_⟩
    obtain ⟨v₁, e₁⟩ := hc₁ b
    obtain ⟨v₂, e₂⟩ := hc₂ (b ^^ c₁)
    rw [Bool.xor_assoc] at v₂ e₂
    refine ⟨?_, fun lab => (e₁ lab).trans (e₂ lab)⟩
    show i'.vertex.forward (i.vertex.forward _) = _
    rw [v₁, v₂]
    rfl

/-- **Shadow equivalence is symmetric** (support; ledger S0.psh). -/
theorem ShadowEquiv.symm {δ ε : PairDiagram L M T} (h : ShadowEquiv L M T δ ε) :
    ShadowEquiv L M T ε δ :=
  let ⟨i⟩ := h
  ⟨i.symm⟩

/-- **Shadow equivalence is transitive** (support; ledger S0.psh). -/
theorem ShadowEquiv.trans {δ γ ε : PairDiagram L M T} (h : ShadowEquiv L M T δ γ)
    (h' : ShadowEquiv L M T γ ε) : ShadowEquiv L M T δ ε :=
  let ⟨i⟩ := h
  let ⟨i'⟩ := h'
  ⟨i.trans i'⟩

/-- **A count of one class is the only count** (support; ledger S0.psh), for a symmetric and
transitive relation: two classes would both be related to the one. -/
theorem ClassCount.eq_one {α : Type} {P : α → Prop} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c) {n : Nat}
    (h₁ : ClassCount P r 1) (h : ClassCount P r n) : n = 1 := by
  obtain ⟨rep₁, hP₁, -, hcov₁⟩ := h₁
  obtain ⟨rep, hP, hdist, hcov⟩ := h
  rcases Nat.lt_or_ge n 1 with hn | hn
  · obtain ⟨i, -⟩ := hcov _ (hP₁ ⟨0, Nat.one_pos⟩)
    exact absurd i.isLt (by omega)
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · omega
    · obtain ⟨i₀, h₀⟩ := hcov₁ _ (hP ⟨0, by omega⟩)
      obtain ⟨i₁, h₁⟩ := hcov₁ _ (hP ⟨1, by omega⟩)
      have hi : i₀ = i₁ := Fin.ext (by have := i₀.isLt; have := i₁.isLt; omega)
      subst hi
      have := hdist ⟨0, by omega⟩ ⟨1, by omega⟩ (htrans _ _ _ h₀ (hsymm _ _ h₁))
      exact (Nat.zero_ne_one (congrArg Fin.val this)).elim

/-- **A pair with one shadow class has no other count** (support; ledger S0.psh). -/
theorem shadowClassCount_eq_one {n : Nat} (h₁ : ShadowClassCount L M T 1)
    (h : ShadowClassCount L M T n) : n = 1 :=
  ClassCount.eq_one (r := ShadowEquiv L M T) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h')
    h₁ h

/-- **The pole, from a count** (support; ledger S0.psh): a pair of the universe passes exactly when
its count is one. -/
theorem pSh_iff_of_count {n : Nat} (hU : PairUniverseCore L M T) (h : ShadowClassCount L M T n) :
    PSh L M T ↔ n = 1 :=
  ⟨fun hp => shadowClassCount_eq_one hp.2 h, fun hn => by
    subst hn
    exact ⟨⟨hU, 1, h⟩, h⟩⟩

end Equivalence

/-! ## Lemma B -/

/-- **IC1, Lemma B, proved** (generated; ledger G0.lemmaB, given S0.*; TFa record 7230024791 §1, as
corrected on 30 November 2026 after the review of #474): `lemmaB`. The normal form
(`exists_normalForm`) gives `G` and `k`, the test's `+` rays being one per star by H3_c (iii)
(`guard_unique_of_universe`) and its guards disjoint by H3_c (i); the count is
`shadowClassCount_of_testLists`, on the test itself. Which branch holds, whether `G` is empty or `t`
unifies with a guard, is decided classically. -/
theorem lemmaB_holds : lemmaB := by
  intro S τ o Γ t _ T hT hm hU
  obtain ⟨cs, bl, G, hl, hws, hdisj, hE, hG0, hGu⟩ :=
    exists_normalForm hT.1 hm hU.h3c.splitsTest (guard_unique_of_universe hU)
  obtain ⟨c₁, c₀⟩ := shadowClassCount_of_testLists hU hm hl
  refine ⟨G, bl.length, hws, hdisj, hE, ?_⟩
  by_cases hc : G = [] ∨ ∃ g ∈ G, LocalisedStellar.Unifiable t g.2
  · refine .inl ⟨hc, c₁ ?_⟩
    rcases hc with h | h
    · exact .inl (hG0.mp h)
    · exact .inr ((hGu t).mp h)
  · exact .inr ⟨hc, c₀ ⟨fun h => hc (.inl (hG0.mpr h)),
      fun j q g hg hu => hc (.inr ((hGu t).mpr ⟨j, q, g, hg, hu⟩))⟩⟩

end TranscendentalSyntax.MLL.CaseTyped
