import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.InternalCompleteness

/-!
# R_c⁺ with N: internal completeness over any signature with a value of each sort, and at N

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's "base at N, by instance" targets of
internal completeness, IC2, IC3 and IC6, as the review of #506 orders them
(issuecomment-7339544419: "generalized grounding/IC"). The base proves them at the generated types
only, in `CaseTyped.CoPoints` and `CaseTyped.InternalCompleteness`; those proofs read the
generated types in one way only, a value of each type (`genValue`) and so their inhabitedness. This
module restates them over any sort signature with a value of each sort, as the brief asks ("If a
base proof must be generalised over the signature to serve N, add the general version in a naturals
module … and keep the base statement unchanged").

**What it proves.** For every sort signature `S` and every value function `d` (`IsValue S s (d s)`
for every sort `s`):
- *IC2, G2′, the co-points* (`copoints_at`, the statement `copointsAt S`): the co-points of a
  type are `∅` and the nonempty exhaustive disjoint families of consumers, up to pads, each `≃_c`
  to `∅` or to `ε`; with its parts `coPoints_of_shape_at`, `shape_of_coPoints_at` and
  `equivC_familyConsumers_discard_at` (η-ref, through `starRefinement_consumers_at` and
  `newSplit_consumers_at`);
- *IC3, the members of a type* (`typeMembers_at`, `typeMembersAt S`), through
  `psh_point_coPoint_at`;
- *IC6, member iff exhaustive* (`memberIffExhaustive_at`, `memberIffExhaustiveAt S`).

And at N, with `d` the value `caseValue` gives each type of `M_c^N` (`z` at `N`, `natValue`):
`copointsNat_holds`, `typeMembersNat_holds` and `memberIffExhaustiveNat_holds`.

**Where finiteness entered the base, and where it does not.** None of the three base proofs reads
the finiteness of a sort. They read a closed value of each sort: to pick a closed instance of a
term (`exists_value_of_inT`, a closed instance of a guard or of a point's payload), to find a closed
point that a co-point's consumers must meet, and for the inhabitedness of `τ` (Z2, and `ε` as a
test). At N these are `natValue`'s values, `z` at `N`. So IK's claim that IC1–IC6 hold at N with
the same proofs (IK report §1.0, ll. 133–161, "No step uses the size of V_A or V_B") is checked
here for IC2, IC3 and IC6 as the base states them.

**Source contract.** IK report §1.0, l. 137 (the co-points at every type of `M_c^N`), l. 138
(`Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}`), and §1.1, ll. 146–161 (A1, member iff exhaustive, "No step uses
the size of V_A or V_B"); IF report ll. 79–83 and §1.2, ll. 149–154 (at N); VIK report l. 23, l. 36
and l. 106 (η-ref at infinite sorts, "Step 4 grounds ψ(π) using Z2 only"); TFa record 7230024791
§§1, 3, the base's sources. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/IF-final-report.md, reports/VIK-final-report.md).

**What is not claimed.** IC5 at N (`teruiClosedPoints`, Terui's form) and the other targets of
item 1 (D1-a, composition): see `CaseTyped.Naturals.Instances` and the porter's report for what
blocks them. Nothing about the base's statements, which are unchanged.

**Choices made here.** *The value function is a parameter*, `d` with `hd`, rather than a sort
oracle: the proofs read values only, and at N it is `caseValue` with `z`, without choice.

**Choice.** `memberIffExhaustive_at` and `memberIffExhaustiveNat_holds` use `Classical.choice`, as
the base's IC6 does (`Classical.byContradiction` in (⇒), and the base's lemmas through F2's
erasure); `copoints_at`, `typeMembers_at`, their N instances, and the restated lemmas that mention
`~E` (`LocalisedStellar.ErasedEquivalent`) or read verdicts through it, `coPoints_of_shape_at`,
`shape_of_coPoints_at`, `psh_point_coPoint_at` and `equivC_familyConsumers_discard_at`, use it
through `~E`. `exists_value_of_inT_at`, `starRefinement_consumers_at`, `newSplit_consumers_at`,
`natValue` and `isValue_natValue` use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `copoints_at`, `typeMembers_at` and
`memberIffExhaustive_at` (G3.IC, given S0.*), and `copointsNat_holds`, `typeMembersNat_holds` and
`memberIffExhaustiveNat_holds` (G3.IC, given S0.* and S3.N). Support, proved: the restated lemmas
(S0.*), and `natValue` with `isValue_natValue` (S3.N, S0.pres).

**Imports.** `CaseTyped.Naturals.Constructors` (`isValue_zeroTerm`), and through it the naturals'
targets; `CaseTyped.InternalCompleteness`, and through it `CaseTyped.CoPoints` (the families of
consumers, Lemma B's normal form, `consumerStars`, `starRayAt_discard`, `eraseStar_discardStar`),
`CaseTyped.Roles` (`arrowSequentTests_holds`, `psh_point_discardStar`),
`CaseTyped.RelationalInvariance` (η-ref: `StarRefinement`, `NewSplit`, `equivC_replaceStar`) and
`CaseTyped.ErasureInvariance` (`psh_iff_of_erasedEquivalent`, `equivC_of_erasedEquivalent`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

section At

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **Every term of a sort has a closed instance it unifies with** (support; ledger S0.pres), given
a value of each sort: the base's `exists_value_of_inT`, over any signature. -/
theorem exists_value_of_inT_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S}
    {τ : CaseSort S.Base} {g : Term signature} (hg : InT S Γ τ g) :
    ∃ v, IsValue S τ v ∧ LocalisedStellar.Unifiable v g := by
  let θ : Nat → Term signature := fun x =>
    match Γ x with
    | some s => d s
    | none => .var x
  refine ⟨Term.subst θ g, InTWith.subst hg fun x s hx => ?_, ⟨fun x => .var x, θ, Term.subst_var _⟩⟩
  show IsValue S s (match Γ x with | some s => d s | none => .var x)
  rw [hx.1]
  exact hd s

variable {τ : CaseSort S.Base} {o : StableSite} {T : RawConstellation signature}

/-- **G2′, (⇐), over any signature** (support; ledger G0.copoints): the base's `coPoints_of_shape`,
whose proof reads no signature. -/
theorem coPoints_of_shape_at (hT : TestUniverse (Location.single o τ) T)
    (h : LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
      ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
        DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
        LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) :
    coPoints τ o T := by
  refine (coPoints_iff_testsOf_basis T).mpr ⟨hT, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have ht := isValue_iff_inT_none.mp hv
  have hpv := typed_point (o := o) ht
  rcases h with hE | ⟨G, -, hws, hdisj, hexh, hE⟩
  · exact (psh_iff_of_erasedEquivalent hpv hT.1.1 hpv typed_empty
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr (psh_point_empty ht)
  · obtain ⟨g, hg, hgv⟩ := hexh v hv
    exact (psh_iff_of_erasedEquivalent hpv hT.1.1 hpv (typed_familyConsumers hws)
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr
      (psh_point_familyConsumers ht hws hdisj hg (unifiable_of_instanceSet hgv))

/-- **G2′, (⇒), over any signature with a value of each sort** (support; ledger G0.copoints): the
base's `shape_of_coPoints`, the generated types' values replaced by `d`. -/
theorem shape_of_coPoints_at (hd : ∀ s, IsValue S s (d s)) (hc : coPoints τ o T) :
    TestUniverse (Location.single o τ) T ∧
      (LocalisedStellar.ErasedEquivalent T (emptyConstellation signature) ∨
        ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧
          DisjointFamily S G ∧ ExhaustiveFamily S τ G ∧
          LocalisedStellar.ErasedEquivalent T (familyConsumers o G)) := by
  obtain ⟨hT, hpass⟩ := (coPoints_iff_testsOf_basis T).mp hc
  have hpt : ∀ v, IsValue S τ v → PSh (Location.single o τ) (point o v) T :=
    fun v hv => hpass _ ⟨v, hv, rfl⟩
  have hv₀ := hd τ
  have hm : NoMinusRayAt o T := fun hmin =>
    ((negativeTestRejection_holds S τ o T hT hmin).2 (fun _ => none) (d τ)
      (isValue_iff_inT_none.mp hv₀)).2 (hpt _ hv₀)
  have hU₀ := (hpt _ hv₀).1.core
  obtain ⟨cs, bl, G, hl, hws, hdisj, hE, hG0, hGu⟩ :=
    exists_normalForm hT.1 hm hU₀.h3c.splitsTest (guard_unique_of_universe hU₀)
  have hbl : bl.length = 0 := by
    by_cases hcs : cs = []
    · have h := (pSh_iff_of_count hU₀
        ((shadowClassCount_of_testLists hU₀ hm hl).1 (.inl hcs))).mp (hpt _ hv₀)
      omega
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil cs hcs
      obtain ⟨q, g, hg⟩ := (hl.consumers j).mp hj
      obtain ⟨-, Γ, hgΓ⟩ := siteRay_of_typed_single hT.1.1 hg
      obtain ⟨v₁, hv₁, hu⟩ := exists_value_of_inT_at hd hgΓ
      have hU₁ := (hpt v₁ hv₁).1.core
      have h := (pSh_iff_of_count hU₁ ((shadowClassCount_of_testLists hU₁ hm hl).1
        (.inr ⟨j, q, g, hg, hu⟩))).mp (hpt v₁ hv₁)
      omega
  have hall : ∀ v, IsValue S τ v →
      cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable v g := by
    intro v hv
    have hUv := (hpt v hv).1.core
    by_cases hc : cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable v g
    · exact hc
    · exfalso
      have h := (pSh_iff_of_count hUv ((shadowClassCount_of_testLists hUv hm hl).2
        ⟨fun h => hc (.inl h), fun j q g hg hu => hc (.inr ⟨j, q, g, hg, hu⟩)⟩)).mp (hpt v hv)
      omega
  have hblnil : bl = [] := List.eq_nil_of_length_eq_zero hbl
  rw [hblnil] at hE
  have hE' := hE.trans (erasedEquivalent_disjointUnion_blanks_zero _)
  refine ⟨hT, ?_⟩
  by_cases hcs : cs = []
  · left
    rw [hG0.mpr hcs, familyConsumers_nil] at hE'
    exact hE'
  · right
    refine ⟨G, fun h => hcs (hG0.mp h), hws, hdisj, fun v hv => ?_, hE'⟩
    rcases hall v hv with h | h
    · exact (hcs h).elim
    · obtain ⟨g, hg, hu⟩ := (hGu v).mpr h
      exact ⟨g, hg, instanceSet_of_unifiable hd (hws g hg) hv hu⟩

variable {G : GuardFamily S}

/-- **The consumers of an exhaustive family refine `ε`, over any signature with a value of each
sort** (support; ledger S0.psh; H report ll. 340–355, η-ref; VIK report l. 106): the base's
`starRefinement_consumers`, the generated types' inhabitedness replaced by `d`'s. -/
theorem starRefinement_consumers_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hexh : ExhaustiveFamily S τ G) :
    StarRefinement (Location.single o τ) (unaryStar (LocalisedStellar.siteRay true o X))
      (consumerStars o G) where
  nonempty := fun h => hne (List.eq_nil_of_length_eq_zero (by
    rw [← List.length_map (f := fun g : SortCtx S × Term signature =>
      unaryStar (LocalisedStellar.siteRay true o g.2))]
    exact congrArg List.length h))
  shape σ' hσ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    refine ⟨rfl, fun p r r' hr hr' => ?_⟩
    rw [(starRayAt_discard hr).2, starRayAt_unaryStar hr']
    exact .inr ⟨true, o, X, g.2, ⟨τ, rfl, ite_eq_left rfl⟩, plainTerm_X, (hws g hg).plainTerm,
      rfl, rfl⟩
  typed σ' hσ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    exact ⟨g.1, fun _ => .inl ⟨true, o, g.2, rfl, rfl, .inl ⟨τ, ite_eq_left rfl, hws g hg⟩⟩⟩
  forth ζ hζ := by
    obtain ⟨Γ, hΓ, hcl, -⟩ := hζ
    have hX : InT S Γ τ X := by
      rcases payload_of_rayTyped (hΓ ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue S τ (ζ 0) := hcl 0 τ (InTWith.inv_var hX).1
    obtain ⟨g, hg, θ, hθ, hθg⟩ := hexh _ hv
    let ζ' : Nat → Term signature := fun x =>
      match g.1 x with
      | some _ => θ x
      | none => branchTerm .left
    have hζ'g : Term.subst ζ' g.2 = ζ 0 := by
      rw [← hθg]
      refine Term.subst_congr_hasVar ζ' θ fun x hx => ?_
      obtain ⟨s, hs, -⟩ := InTWith.exists_of_hasVar (hws g hg) hx
      show (match g.1 x with | some _ => θ x | none => branchTerm .left) = θ x
      rw [hs]
    refine ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, ζ', ⟨g.1, fun _ => .inl ⟨true, o, g.2, rfl, rfl,
      .inl ⟨τ, ite_eq_left rfl, hws g hg⟩⟩, fun x s hx => ?_, fun x hx => ?_⟩,
      fun p r r' hr hr' => ?_⟩
    · show IsValue S s (match g.1 x with | some _ => θ x | none => branchTerm .left)
      rw [hx]
      exact hθ x s hx
    · show Term.Ground (match g.1 x with | some _ => θ x | none => branchTerm .left) ∧
        R00Payload S g.1 (match g.1 x with | some _ => θ x | none => branchTerm .left)
      rw [hx]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
        fun y hy => absurd hy ((Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _)) y),
        noGenCtor_branchTerm _⟩
    · obtain ⟨-, rfl⟩ := starRayAt_discard hr
      rw [starRayAt_unaryStar hr', LocalisedStellar.subst_underlying_siteRay _ _ _
        (hws g hg).plainTerm, LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X, hζ'g]
      rfl
  back σ' hσ' ζ' hζ' := by
    obtain ⟨g, hg, rfl⟩ := mem_consumerStars hσ'
    obtain ⟨Γ', hΓ', hcl', -⟩ := hζ'
    have hgΓ : InT S Γ' τ g.2 := by
      rcases payload_of_rayTyped (hΓ' ⟨0, Nat.one_pos⟩) with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
      · have : τ' = τ := Option.some.inj (hτ'.symm.trans (ite_eq_left rfl))
        subst this
        exact hin
      · exact absurd ((show (Location.single o τ).sortAt o = some τ from ite_eq_left rfl).symm.trans
          hn) (fun h => by cases h)
    have hv : IsValue S τ (Term.subst ζ' g.2) :=
      InTWith.subst hgΓ fun x s hx => hcl' x s hx.1
    let Γ : SortCtx S := fun x => if x = 0 then some τ else none
    let ζ : Nat → Term signature := fun x => if x = 0 then Term.subst ζ' g.2 else branchTerm .left
    refine ⟨ζ, ⟨Γ, fun _ => .inl ⟨true, o, X, rfl, rfl, .inl ⟨τ, ite_eq_left rfl,
      InTWith.var ⟨ite_eq_left rfl, ⟨d τ, hd τ⟩⟩⟩⟩, fun x s hx => ?_, fun x hx => ?_⟩,
      fun p r r' hr hr' => ?_⟩
    · by_cases h0 : x = 0
      · subst h0
        have : s = τ := Option.some.inj (hx.symm.trans (ite_eq_left rfl))
        subst this
        exact hv
      · have : Γ x = none := ite_eq_right h0
        rw [this] at hx
        cases hx
    · have h0 : x ≠ 0 := fun h0 => by
        subst h0
        cases hx
      show Term.Ground (if x = 0 then _ else _) ∧ R00Payload S Γ (if x = 0 then _ else _)
      rw [ite_eq_right h0]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
        fun y hy => absurd hy ((Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _)) y),
        noGenCtor_branchTerm _⟩
    · obtain ⟨-, rfl⟩ := starRayAt_discard hr
      rw [starRayAt_unaryStar hr', LocalisedStellar.subst_underlying_siteRay _ _ _
        (hws g hg).plainTerm, LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X]
      rfl

/-- **They make a new split, with disjoint guards** (support; ledger S0.H3c; VH's repair 1): the
base's `newSplit_consumers`, over any signature. -/
theorem newSplit_consumers_at (hdisj : DisjointFamily S G) :
    NewSplit (Location.single o τ) (discardStar o) 0
      (unaryStar (LocalisedStellar.siteRay true o X)) (consumerStars o G) o 0 where
  caseTyped := ⟨τ, rfl, ite_eq_left rfl⟩
  guard := ⟨X, rfl⟩
  onlyGuard _ _ _ _ h := (starRayAt_discard h).1
  keys := .inr fun _ _ _ _ _ _ hp hq => (starRayAt_discard hp).1.trans (starRayAt_discard hq).1.symm
  disjoint i j σi σj πi πj hij hi hj hπi hπj := by
    unfold consumerStars at hi hj
    rw [List.getElem?_map] at hi hj
    obtain ⟨gi, hgi, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨gj, hgj, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (starRayAt_unaryStar hπi)
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj (starRayAt_unaryStar hπj)
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hgi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hgj
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact List.pairwise_iff_getElem.mp hdisj i j hi' hj' hlt
    · exact fun hu => List.pairwise_iff_getElem.mp hdisj j i hj' hi' (by omega) hu.symm

/-- **An exhaustive disjoint family of consumers is `≃_c` to `ε`, over any signature with a value of
each sort** (support; ledger G1.eqc; TFa record 7230024791 §1; VIK report l. 106): the base's
`equivC_familyConsumers_discard`, by F2's η-ref. -/
theorem equivC_familyConsumers_discard_at (hd : ∀ s, IsValue S s (d s)) (hne : G ≠ [])
    (hws : WellSortedFamily S τ G) (hdisj : DisjointFamily S G)
    (hexh : ExhaustiveFamily S τ G) :
    EquivC (Location.single o τ) (familyConsumers o G) (discardStar o) := by
  have hε : Typed S (Location.single o τ) (discardStar o) := typed_discardStar ⟨d τ, hd τ⟩
  have hR := starRefinement_consumers_at (o := o) hd hne hws hexh
  have h₁ : EquivC (Location.single o τ) (discardStar o)
      (replaceStar (discardStar o) 0 (consumerStars o G)) :=
    equivC_replaceStar rfl hε hR fun _ => ⟨o, 0, newSplit_consumers_at hdisj⟩
  have hrep : replaceStar (discardStar o) 0 (consumerStars o G) =
      (emptyConstellation signature).disjointUnion (familyConsumers o G) := by
    unfold replaceStar
    rw [eraseStar_discardStar, familyConsumers_eq]
    rfl
  have h₂ : EquivC (Location.single o τ) (replaceStar (discardStar o) 0 (consumerStars o G))
      (familyConsumers o G) := by
    refine equivC_of_erasedEquivalent (typed_replaceStar hε hR) (typed_familyConsumers hws) ?_
    rw [hrep]
    exact LocalisedStellar.ErasedEquivalent.of_equivalent
      ⟨RawConstellation.disjointUnion_empty_left _⟩
  exact (h₁.trans h₂).symm

variable (S) in
/-- **IC2, G2′, over any signature with a value of each sort** (generated; ledger G3.IC, given
S0.*; TFa record 7230024791 §1; IK report l. 137): `copointsAt S`. -/
theorem copoints_at (hd : ∀ s, IsValue S s (d s)) : copointsAt S := by
  intro τ o T
  refine ⟨⟨shape_of_coPoints_at hd, fun ⟨hT, h⟩ => coPoints_of_shape_at hT h⟩, fun hc => ?_⟩
  obtain ⟨hT, hE | ⟨G, hne, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints_at hd hc
  · exact .inl (equivC_of_erasedEquivalent hT.1.1 typed_empty hE)
  · exact .inr ((equivC_of_erasedEquivalent hT.1.1 (typed_familyConsumers hws) hE).trans
      (equivC_familyConsumers_discard_at hd hne hws hdisj hexh))

/-- **A point of `T_τ` passes every co-point, over any signature with a value of each sort**
(support; ledger G0.members): the base's `psh_point_coPoint`. -/
theorem psh_point_coPoint_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S} {t : Term signature}
    (ht : InT S Γ τ t) (hT : coPoints τ o T) : PSh (Location.single o τ) (point o t) T := by
  obtain ⟨hTU, hE | ⟨G, -, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints_at hd hT
  · exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht) typed_empty
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr (psh_point_empty ht)
  · obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT_at hd ht
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
    obtain ⟨g, hg, θ, -, hθ⟩ := hexh v hv
    exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht)
      (typed_familyConsumers hws) (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr
      (psh_point_familyConsumers ht hws hdisj hg ⟨β, θ, hαβ.symm.trans hθ.symm⟩)

variable (S) in
/-- **IC3, the members of a type, over any signature with a value of each sort** (generated; ledger
G3.IC, given S0.*; TFa record 7230024791 §3; IK report l. 138): `typeMembersAt S`, the base's
`typeMembers_holds`. -/
theorem typeMembers_at (hd : ∀ s, IsValue S s (d s)) : typeMembersAt S := by
  intro τ o Φ
  have hbasis : ∀ Ψ, basisPoints S τ o Ψ → ∃ Γ t, InT S Γ τ t ∧ Ψ = point o t :=
    fun _ ⟨v, hv, h⟩ => ⟨_, v, isValue_iff_inT_none.mp hv, h⟩
  constructor
  · intro hΦ
    exact ⟨hΦ.1, point_of_membersOf_testsOf_points ⟨d τ, hd τ⟩ hbasis hΦ⟩
  · rintro ⟨hU, Γ, t, ht, hE⟩
    refine ⟨hU, fun T hT => ?_⟩
    exact (psh_iff_of_erasedEquivalent hU.1 hT.1.1.1 (typed_point ht) hT.1.1.1 hE
      (LocalisedStellar.ErasedEquivalent.refl _)).mpr
      (psh_point_coPoint_at hd ht ((coPoints_iff_testsOf_basis T).mpr hT))

variable (S) in
/-- **IC6, member iff exhaustive, over any signature with a value of each sort** (generated; ledger
G3.IC, given S0.*; TFa record 7230024791 §1; IK report §1.1, ll. 146–161): `memberIffExhaustiveAt
S`, the base's `memberIffExhaustive_holds`, its tests read through IC2 and IC3 over `S`. -/
theorem memberIffExhaustive_at (hd : ∀ s, IsValue S s (d s)) : memberIffExhaustiveAt S := by
  intro κ a b A B ha hb f hf
  have hio := rootSite_zero_ne_one
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hshape := arrowShape_of_rcShaped ha hb hf.toRcShaped
  have hfT : Typed S (arrowLocation κ a b) f := hf.typed
  have hfU : UniverseOne (arrowLocation κ a b) f := ⟨hf.typed, hf.support⟩
  obtain ⟨k₀, hk₀⟩ := exists_occurs_of_rcShaped hf.toRcShaped
  have hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      PlainTerm π := fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  have ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      PlainTerm t := fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  have htests := arrowSequentTests_holds S κ a b A B (fun b => ⟨d (.base b), hd _⟩) ha hb
  constructor
  · -- (⇒): an uncovered closed value against `∅`.
    intro hmem v hv
    apply Classical.byContradiction
    intro hnot
    have hT := (htests ((point (rootSite 0) v).disjointUnion
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)))).mpr
      ⟨_, _, caseType_of_basisPoints ⟨v, hv, rfl⟩,
        coPoints_of_shape_at testUniverse_empty (.inl (LocalisedStellar.ErasedEquivalent.refl _)),
        rfl⟩
    have hP := hmem.2 _ hT
    rw [disjointUnion_empty_empty, ← familyConsumers_nil (S := S) (rootSite 1)] at hP
    refine not_shadowClassCount_one_arrowPair hio hcti hshape
      (isValue_iff_inT_none.mp hv).plainTerm hπ hk₀ (fun k p π hp hu => hnot ?_) hP.2
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
    obtain ⟨Γ, hΓ⟩ := hfT k s hs
    have hpl : p < s.1 := by
      have h := LocalisedStellar.rayRef_of_some hs p
      rw [hp] at h
      split at h
      · assumption
      · cases h
    have hsp : s.2 ⟨p, hpl⟩ = LocalisedStellar.siteRay true (rootSite 0) π := by
      have h := LocalisedStellar.rayRef_of_some hs p
      rw [hp, dite_eq_left hpl] at h
      exact (Option.some.inj h).symm
    have hπA : InT S Γ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hsp ▸ hΓ ⟨p, hpl⟩)
    exact ⟨k, s, Γ, ⟨p, hpl⟩, π, hs, hΓ, hsp, instanceSet_of_unifiable hd hπA hv hu⟩
  · -- (⇐): every test is passed.
    intro hexh
    refine ⟨hfU, fun T hT => ?_⟩
    obtain ⟨P, Q, hP, hQ, rfl⟩ := (htests T).mp hT
    obtain ⟨hPU, Γ, x, hx, hPE⟩ := (typeMembers_at S hd A (rootSite 0) P).mp hP
    obtain ⟨hQT, hQ'⟩ := (copoints_at S hd B (rootSite 1) Q).1.mp hQ
    obtain ⟨G, hGws, hGdisj, hGexh, hQE⟩ : ∃ G : GuardFamily S,
        WellSortedFamily S B G ∧ DisjointFamily S G ∧
          (G = [] ∨ ExhaustiveFamily S B G) ∧
          LocalisedStellar.ErasedEquivalent Q (familyConsumers (rootSite 1) G) := by
      rcases hQ' with hE | ⟨G, -, hws, hdisj, hexh, hE⟩
      · refine ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, Or.inl rfl, ?_⟩⟩
        rw [familyConsumers_nil]
        exact hE
      · exact ⟨G, hws, hdisj, .inr hexh, hE⟩
    have hGplain : ∀ g ∈ G, PlainTerm g.2 := fun g hg => (hGws g hg).plainTerm
    have hTE : LocalisedStellar.ErasedEquivalent
        (P.disjointUnion (Q.disjointUnion (emptyConstellation signature)))
        (pointConsumers (rootSite 0) (rootSite 1) x G) :=
      LocalisedStellar.erasedEquivalent_disjointUnion hPE
        ((LocalisedStellar.ErasedEquivalent.of_equivalent
          ⟨RawConstellation.disjointUnion_empty_right Q⟩).trans hQE)
    have hTty : Typed S (arrowLocation κ a b)
        (P.disjointUnion (Q.disjointUnion (emptyConstellation signature))) :=
      typed_pairUnion (hPU.1.arrow_input ha hb)
        (typed_pairUnion (hQT.1.1.arrow_output ha hb) typed_empty)
    have hT'ty : Typed S (arrowLocation κ a b)
        (pointConsumers (rootSite 0) (rootSite 1) x G) :=
      typed_pairUnion ((typed_point hx).arrow_input ha hb)
        ((typed_familyConsumers hGws).arrow_output ha hb)
    refine (psh_iff_of_erasedEquivalent hfT hTty hfT hT'ty
      (LocalisedStellar.ErasedEquivalent.refl f) hTE).mpr ?_
    refine pSh_arrowPair hio hcti hcto hshape hfU hf.splits
      ⟨hT'ty, _, supportBelow_pointConsumers⟩ hGdisj hGplain hx.plainTerm hπ ht hk₀ ?_
    obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT_at hd hx
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
    obtain ⟨k, s, Γs, p, π, hs, hΓs, hsp, θ, hθ, hθπ⟩ := hexh v hv
    have h₀ : f.rayRef k p.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
      rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left p.isLt, hsp]
    obtain ⟨p₁, t, h₁⟩ := hshape.output k (by unfold Occurs; rw [hs]; rfl)
    have hp₁ : p₁ < s.1 := by
      have h := LocalisedStellar.rayRef_of_some hs p₁
      rw [h₁] at h
      split at h
      · assumption
      · cases h
    have hsp₁ : s.2 ⟨p₁, hp₁⟩ = LocalisedStellar.siteRay false (rootSite 1) t := by
      have h := LocalisedStellar.rayRef_of_some hs p₁
      rw [h₁, dite_eq_left hp₁] at h
      exact (Option.some.inj h).symm
    have htB : InT S Γs B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hsp₁ ▸ hΓs ⟨p₁, hp₁⟩)
    have hw : IsValue S B (Term.subst θ t) :=
      InTWith.subst htB fun y s' hy => hθ y s' hy.1
    refine exists_correctSaturated_arrowPair hio hcti hcto hshape hx.plainTerm hGplain h₀ h₁
      (hπ _ _ _ h₀) (ht _ _ _ h₁) (α := β) (β := θ) (hαβ.symm.trans hθπ.symm) ?_
    rcases hGexh with hG0 | hGexh
    · exact .inl hG0
    · obtain ⟨g, hg, γ, -, hγ⟩ := hGexh _ hw
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hg
      exact .inr ⟨c, hc, γ, hγ.symm⟩

end At

/-! ## At N -/

/-- **A value of each type of `M_c^N`** (support; ledger S3.N): `caseValue` with `z` at `N`. -/
def natValue : CaseSort natSignature.Base → Term signature :=
  caseValue fun _ => zeroTerm

/-- (support; ledger S0.pres) -/
theorem isValue_natValue (s : CaseSort natSignature.Base) : IsValue natSignature s (natValue s) :=
  isValue_caseValue (fun b => by cases b; exact isValue_zeroTerm) s

/-- **`copointsNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report l. 137; IF
report ll. 82–83, ll. 152–154; VIK report l. 106): `copoints_at` with N's values. -/
theorem copointsNat_holds : copointsNat := copoints_at natSignature isValue_natValue

/-- **`typeMembersNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report l. 138;
IF report ll. 79–80, l. 149): `typeMembers_at` with N's values. -/
theorem typeMembersNat_holds : typeMembersNat := typeMembers_at natSignature isValue_natValue

/-- **`memberIffExhaustiveNat`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IK report
§1.1, ll. 146–161): `memberIffExhaustive_at` with N's values. -/
theorem memberIffExhaustiveNat_holds : memberIffExhaustiveNat :=
  memberIffExhaustive_at natSignature isValue_natValue

end TranscendentalSyntax.MLL.CaseTyped.Naturals
