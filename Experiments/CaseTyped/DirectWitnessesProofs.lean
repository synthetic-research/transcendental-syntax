import Experiments.CaseTyped.DirectWitnesses
import Experiments.CaseTyped.ArrowQuotientDistributiveProofs

/-!
# R_c⁺: a direct two-star representative of the distribution, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three targets of
`CaseTyped.DirectWitnesses` at the quotient owner, over any sort signature `S` with the raw
signature of terms fixed: the review of #559's item 6 (6178183346), its first focused experiment.

**What it proves.**
- *The direct arrow*: its stars (`DirectWitnesses.distArrow_apply`,
  `DirectWitnesses.distArrow_toNat`) and rays (`DirectWitnesses.rayRef_distArrow`); it has the arrow
  shape
  (`DirectWitnesses.arrowShape_distArrow`), is typed star by star under `x : A`, `y : B` or
  `y : C` (`DirectWitnesses.distStar_rayTyped`, `DirectWitnesses.typed_distArrow`), and its guards
  `inl(pair(x, y))` and `inr(pair(x, y))` do not unify, so it is R_c-shaped
  (`DirectWitnesses.rcShaped_distArrow`); its relation is #559's `distRel`
  (`DirectWitnesses.arrowRel_distArrow`), total, so it is a member by IC6
  (`DirectWitnesses.distArrow_member`), with no determinacy; determinacy apart, each output's
  variables being its guard's (`DirectWitnesses.determinate_distArrow`); so it is a representative
  (`DirectWitnesses.caseArrow_distArrow`, `DirectWitnesses.distArrow_at`). Together the target
  `DirectWitnesses.directArrow_holds`.
- *Its class*: every actual construction of #559's canonical arrow is `≃_c` to it, both relations
  being `distRel`, by D1-b (`DirectWitnesses.equivC_distributionExecution`); and #559's class `dist`
  is its class, at every proof of the statements that `dist` reads, the relation of a class being
  injective (`DirectWitnesses.dist_eq_directDist`). Together `DirectWitnesses.directClass_holds`.
  Only equalities through the relations: "showing its relation equals the canonical class is not
  by itself a proof of HMGU-free execution of the canonical construction".
- *Its inverse laws through every actual cut*: #559's `undist_comp_of_rel` and `comp_undist_of_rel`
  at the direct arrow, Lemma A at the fixed typing being the owner's `arrowQuotientLemmaA_at`, which
  takes no `HMGU`. `DirectWitnesses.directInverseLaws_holds`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for typing (Z2 asks
inhabited sorts) and IC6; a sort oracle `O`, for D1-b (`arrowQuotientSeparation_at`); a code of the
sorts `K`, for Lemma A (`arrowQuotientLemmaA_at`) and #559's lemmas on the canonical arrow; and the
statements that `dist` reads, where the statement mentions it. No theorem takes `HMGU`.

**Source contract.** `CaseTyped.DirectWitnesses`', whose targets these prove: the review of #559
(6178183346), item 6, and the files and lines it cites. The direct arrow's lemmas mirror #559's for
its inverse (`CaseTyped.ArrowQuotientDistributiveProofs`: `undistArrow_apply`, l. 219, to
`undist_at`, l. 413), the guard and the output exchanged; the comparison with `dist` reads #559's
`rel_dist` (l. 664) and `distributionExecution_caseArrow` (l. 581); the laws #559's
`undist_comp_of_rel` (l. 754) and `comp_undist_of_rel` (l. 780), as they stand.

**What is not claimed.** What `CaseTyped.DirectWitnesses` does not state: no execution of the
canonical construction with no `HMGU`, no owner's composition or `arrowQuotientExecutionsAt` with no
`HMGU`, no general unifier, no category beyond the owner's, and nothing about dependent or higher
types, identity types or univalence; no closure of C3 or B1.5.

**Choices made here.**
- *The direct arrow's lemmas are written for its two stars*, indexed by the side `c`, as #559's
  inverse's are: the general split is `Naturals.cellSplit`'s, out of the base's reach.
- *The typing context of the `c`-th star is #555's `projArrowCtx A (side c B C)`*, `x : A` and
  `y : B` or `y : C`, as #559's inverse's.
- *The class is compared through the relations*, which D1-b makes injective
  (`ArrowQuotientHom.rel_injective`), so that the equation holds at every proof of the statements
  that `dist` reads.

**Choice.** By the axiom probe, no `Classical.choice` in the direct arrow's shape, typing,
R_c-shape, relation and determinacy (`DirectWitnesses.distArrow_apply`,
`DirectWitnesses.distArrow_toNat`,
`DirectWitnesses.rayRef_distArrow`, `DirectWitnesses.arrowShape_distArrow`,
`DirectWitnesses.distStar_rayTyped`, `DirectWitnesses.typed_distArrow`,
`DirectWitnesses.rcShaped_distArrow`, `DirectWitnesses.arrowRel_distArrow`,
`DirectWitnesses.determinate_distArrow`). IC6 (`arrowSequent_iff_exhaustiveAt_at`, so the
membership and what rests on it), D1-b, the mention of `CompositeExecution`,
`DistributionExecution` and `dist`, and #559's lemmas bring it into the others.

**Ledger** (plan §4). Scope: base. Generated here: `DirectWitnesses.directArrow_holds`,
`DirectWitnesses.caseArrow_distArrow` and `DirectWitnesses.distArrow_at` (G1.comp, given S0.*);
`DirectWitnesses.directClass_holds`, `DirectWitnesses.equivC_distributionExecution` and
`DirectWitnesses.dist_eq_directDist` (G1.comp, given S0.*, S1.syntax and S1.wire);
`DirectWitnesses.directInverseLaws_holds` (G1.comp, given S0.* and S1.wire). Support, proved:
`DirectWitnesses.distArrow_apply`, `DirectWitnesses.distArrow_toNat`,
`DirectWitnesses.rayRef_distArrow`, `DirectWitnesses.arrowShape_distArrow`,
`DirectWitnesses.rcShaped_distArrow`, `DirectWitnesses.arrowRel_distArrow`,
`DirectWitnesses.distArrow_member` and `DirectWitnesses.determinate_distArrow` (S0.sequent);
`DirectWitnesses.distStar_rayTyped` and `DirectWitnesses.typed_distArrow` (S0.universe). The three
targets of `CaseTyped.DirectWitnesses` are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.DirectWitnesses`, for the statements; and
`CaseTyped.ArrowQuotientDistributiveProofs`, for #559's lemmas (`distRel_total`, `rel_dist`,
`distributionExecution_caseArrow`, `undist_comp_of_rel`, `comp_undist_of_rel`), and through it
#555's (`isValue_of_rel`, `projArrowCtx`, `closedSorted_projArrowCtx`, `side`,
`inTWith_injTerm_iff`) and the owner's (`arrowQuotientLemmaA_at`, `arrowQuotientSeparation_at`,
`ArrowQuotientHom.rel_injective`), the one-star typing (`twoRayStar_rayTyped`), the shape converse
(`rcShaped_of_arrowShape`), IC6 (`arrowSequent_iff_exhaustiveAt_at`), `exhaustiveAt_iff_arrowRel`
and the term lemmas. No module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt side)

namespace DirectWitnesses

/-! ## The direct arrow

Its two stars, the `c`-th `[+(0)(inj_c(pair(x, y))), −(1)(pair(x, inj_c y))]`; its shape, its
typing and its relation; its membership by IC6, with no determinacy; its determinacy apart. -/

section Arrow

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The direct arrow has two stars** (support; ledger S0.sequent): the `c`-th at the index
`c.toNat`. No choice. -/
theorem distArrow_apply {k : Nat} {s : RawStar signature} (h : distArrow k = some s) :
    ∃ c : Bool, k = c.toNat ∧ s = distStar c := by
  match k, h with
  | 0, h => exact ⟨false, rfl, (Option.some.inj h).symm⟩
  | 1, h => exact ⟨true, rfl, (Option.some.inj h).symm⟩
  | k + 2, h => simp [distArrow, RawConstellation.ofList] at h

/-- **The `c`-th star of the direct arrow is at the index `c.toNat`** (support; ledger S0.sequent).
No choice. -/
theorem distArrow_toNat (c : Bool) : distArrow c.toNat = some (distStar c) := by
  cases c <;> rfl

/-- **The rays of the direct arrow** (support; ledger S0.sequent): the `c`-th star has
`+(0)(inj_c(pair(x, y)))` at `0` and `−(1)(pair(x, inj_c y))` at `1`, and no other ray. No
choice. -/
theorem rayRef_distArrow {k p : Nat} {r : Term signature}
    (h : distArrow.rayRef k p = some r) :
    ∃ c : Bool, k = c.toNat ∧
      ((p = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 0) (injTerm c (pairTerm X (.var 1)))) ∨
        (p = 1 ∧
          r = LocalisedStellar.siteRay false (rootSite 1) (pairTerm X (injTerm c (.var 1))))) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨c, rfl, rfl⟩ := distArrow_apply hs
  rw [LocalisedStellar.rayRef_of_some hs] at h
  refine ⟨c, rfl, ?_⟩
  match p, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | n + 2, h =>
      rw [dite_eq_right (show ¬ n + 2 < (distStar c).1 from
        Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
      cases h

/-- **The direct arrow has the arrow shape** (support; ledger S0.sequent; B19): each star holds one
`+` ray at the input and one `−` ray at the output, and nothing else. No choice. -/
theorem arrowShape_distArrow : ArrowShape (rootSite 0) (rootSite 1) distArrow where
  sign h := by
    obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_distArrow h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, rfl⟩ := distArrow_apply hs
    exact ⟨0, injTerm c (pairTerm X (.var 1)), by rw [LocalisedStellar.rayRef_of_some hs]; rfl⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, rfl⟩ := distArrow_apply hs
    exact ⟨1, pairTerm X (injTerm c (.var 1)), by rw [LocalisedStellar.rayRef_of_some hs]; rfl⟩
  uniq h h' := by
    obtain ⟨c, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_distArrow h <;>
      obtain ⟨c', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_distArrow h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The `c`-th star of the direct arrow is typed at `⊢ ((A × B) + (A × C))^⊥, A × (B + C)`, over
a signature with a closed value of each sort** (support; ledger S0.universe): under #555's
`projArrowCtx A (side c B C)`, `x : A` and `y` of the summand, its guard `inj_c(pair(x, y))` is in
`T_{(A × B) + (A × C)}` and its output `pair(x, inj_c y)` in `T_{A × (B + C)}`, the variables' sorts
being inhabited (Z2). No choice. -/
theorem distStar_rayTyped (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) (c : Bool) :
    ∀ j, RayTyped S (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
        (.prod A (.sum B C))) 0 1)
      (ArrowQuotientUniversal.projArrowCtx A (side c B C)) ((distStar c).2 j) := by
  cases c
  · exact twoRayStar_rayTyped rfl rfl
      (.inl (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.var ⟨rfl, ⟨d B, hd B⟩⟩)))
      (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.inl (.var ⟨rfl, ⟨d B, hd B⟩⟩)))
  · exact twoRayStar_rayTyped rfl rfl
      (.inr (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.var ⟨rfl, ⟨d C, hd C⟩⟩)))
      (.pair (.var ⟨rfl, ⟨d A, hd A⟩⟩) (.inr (.var ⟨rfl, ⟨d C, hd C⟩⟩)))

/-- **The direct arrow is typed** (support; ledger S0.universe): each star under its own context
(`DirectWitnesses.distStar_rayTyped`). No choice. -/
theorem typed_distArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    Typed S (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
      (.prod A (.sum B C))) 0 1) distArrow := by
  intro k s hs
  obtain ⟨c, -, rfl⟩ := distArrow_apply hs
  exact ⟨_, distStar_rayTyped hd A B C c⟩

/-- **The direct arrow is R_c-shaped, over a signature with a closed value of each sort** (support;
ledger S0.sequent; B19): arrow-shaped, typed, with two stars below `2`, and its guards
`inl(pair(x, y))` and `inr(pair(x, y))` do not unify, `inl` and `inr` clashing under every
substitution (`injTerm_inj`); so the shape converse `rcShaped_of_arrowShape` applies. No
choice. -/
theorem rcShaped_distArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    RcShaped (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
      (arrowPlacement 0 1) distArrow := by
  refine rcShaped_of_arrowShape rfl rfl arrowShape_distArrow (typed_distArrow hd A B C)
    ⟨2, fun k hk => ?_⟩ ⟨0, rfl⟩ fun {k k' p p' π π'} hne h h' => ?_
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, rfl, -⟩ := distArrow_apply hs
    cases c <;> decide
  · obtain ⟨c, rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_distArrow h
    · obtain ⟨c', rfl, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_distArrow h'
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        rintro ⟨α, β, e⟩
        rw [subst_injTerm, subst_injTerm] at e
        exact hne (congrArg Bool.toNat (injTerm_inj e).1)
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The relation of the direct arrow is #559's `distRel`, over a signature with a closed value of
each sort** (support; ledger S0.sequent): it relates `inl(pair(u, v))` to `pair(u, inl v)` and
`inr(pair(u, w))` to `pair(u, inr w)`, for closed values, and nothing else. A pair of its relation
is a star's guard and output under a closed substitution, a value of `(A × B) + (A × C)` on the
left (`isValue_of_rel`), so the substitution's two values are of `A` and of the summand; conversely
the `c`-th star relates them under #555's `closedSorted_projArrowCtx`. An equality of relations. No
choice. -/
theorem arrowRel_distArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base)
    (x y : Term signature) :
    arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) distArrow x y ↔
      ArrowQuotientDistributive.distRel S A B C x y := by
  constructor
  · intro h
    have hv := (ArrowQuotientUniversal.isValue_of_rel h).1
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, rfl, rfl⟩ := h
    obtain ⟨c, rfl, rfl⟩ := distArrow_apply hs
    have hπ : π = injTerm c (pairTerm X (.var 1)) := by
      match p, hp with
      | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
      | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
      | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [distStar, listStar])
    have ht : t = pairTerm X (injTerm c (.var 1)) := by
      match q, hq with
      | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
      | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
      | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [distStar, listStar])
    subst hπ ht
    simp only [subst_pairTerm, subst_injTerm] at hv ⊢
    have hv' := (ArrowQuotientUniversal.inTWith_injTerm_iff c).mp hv
    cases c
    · obtain ⟨ha, hb⟩ := InTWith.prod_pairTerm_inv hv'
      exact .inl ⟨_, _, ha, hb, rfl, rfl⟩
    · obtain ⟨ha, hb⟩ := InTWith.prod_pairTerm_inv hv'
      exact .inr ⟨_, _, ha, hb, rfl, rfl⟩
  · have key : ∀ (c : Bool) (u v : Term signature), IsValue S A u → IsValue S (side c B C) v →
        arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) distArrow
          (injTerm c (pairTerm u v)) (pairTerm u (injTerm c v)) := fun c u v hu hv =>
      ⟨c.toNat, distStar c, _, distArrow_toNat c, distStar_rayTyped hd A B C c,
        ⟨0, by simp [distStar, listStar]⟩, ⟨1, by simp [distStar, listStar]⟩, _, _, rfl, rfl,
        _, ArrowQuotientUniversal.closedSorted_projArrowCtx hu hv,
        by rw [subst_injTerm, subst_pairTerm]; rfl, by rw [subst_pairTerm, subst_injTerm]; rfl⟩
    rintro (⟨u, v, hu, hv, rfl, rfl⟩ | ⟨u, w, hu, hw, rfl, rfl⟩)
    · exact key false u v hu hv
    · exact key true u w hu hw

/-- **Membership: the direct arrow is a member of `⊢ ((A × B) + (A × C))^⊥, A × (B + C)`, over a
signature with a closed value of each sort** (support; ledger S0.sequent): R_c-shaped
(`DirectWitnesses.rcShaped_distArrow`) and exhaustive, its relation being total
(`exhaustiveAt_iff_arrowRel`, #559's `distRel_total`), so a member by IC6 over any signature
(`arrowSequent_iff_exhaustiveAt_at`). Determinacy is neither asked nor used. -/
theorem distArrow_member (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    arrowSequent (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1
      distArrow :=
  (arrowSequent_iff_exhaustiveAt_at hd rfl rfl (rcShaped_distArrow hd A B C)).mpr
    ((exhaustiveAt_iff_arrowRel arrowShape_distArrow).mpr fun _ hx =>
      let ⟨y, hy⟩ := ArrowQuotientDistributive.distRel_total hx
      ⟨y, (arrowRel_distArrow hd A B C _ y).mpr hy⟩)

/-- **Determinacy: the direct arrow is determinate** (support; ledger S0.sequent; B19), at every
location: the variables of each star's output `pair(x, inj_c y)` are those of its guard
`inj_c(pair(x, y))`, `x` and `y`. No choice. -/
theorem determinate_distArrow {L : Location S} :
    Determinate L (arrowPlacement 0 1) distArrow := by
  intro k s hs Γ _ x τ j _ hx
  obtain ⟨c, -, rfl⟩ := distArrow_apply hs
  have hg : (injTerm c (pairTerm X (.var 1))).HasVar x := by
    match j, hx with
    | ⟨0, _⟩, hx =>
        obtain ⟨_, hx⟩ := hx
        exact hx
    | ⟨1, _⟩, hx =>
        obtain ⟨_, hx⟩ := hx
        exact hasVar_injTerm.mpr (hasVar_pairTerm.mpr ((hasVar_pairTerm.mp hx).imp id
          hasVar_injTerm.mp))
    | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [distStar, listStar])
  exact ⟨⟨0, by simp [distStar, listStar]⟩, rootSite 0, _, inputSite_arrow_iff.mpr rfl, rfl, hg⟩

/-- **The direct arrow is a case-defined arrow, over a signature with a closed value of each sort**
(generated; ledger G1.comp, given S0.*; the review of #559, 6178183346, item 6): R_c-shaped and a
member (`DirectWitnesses.rcShaped_distArrow`, `DirectWitnesses.distArrow_member`), determinate
(`DirectWitnesses.determinate_distArrow`). -/
theorem caseArrow_distArrow (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    CaseArrow (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1
      distArrow :=
  ⟨⟨rcShaped_distArrow hd A B C, determinate_distArrow⟩, distArrow_member hd A B C⟩

/-- **The direct arrow is a representative at every three sorts, over a signature with a closed
value of each sort** (generated; ledger G1.comp, given S0.*): `DistAt S`, by
`DirectWitnesses.caseArrow_distArrow`. -/
theorem distArrow_at (hd : ∀ s, IsValue S s (d s)) : DistAt S :=
  caseArrow_distArrow hd

end Arrow

/-- **`DirectWitnesses.directArrow`, proved** (generated; ledger G1.comp, given S0.*): R_c-shaped
and a member (`DirectWitnesses.rcShaped_distArrow`, `DirectWitnesses.distArrow_member`),
determinate apart (`DirectWitnesses.determinate_distArrow`), so a representative
(`DirectWitnesses.distArrow_at`), with the relation `distRel`
(`DirectWitnesses.arrowRel_distArrow`). -/
theorem directArrow_holds : directArrow :=
  fun _ _ hd => ⟨fun A B C => ⟨rcShaped_distArrow hd A B C, distArrow_member hd A B C⟩,
    fun _ _ _ => determinate_distArrow, distArrow_at hd,
    fun A B C x y => arrowRel_distArrow hd A B C x y⟩

/-! ## Its class: the canonical class, through the relations

Both readings of #559's canonical arrow have the relation `distRel`: every actual construction
(`distributionExecution_caseArrow`), and the class `dist` (`rel_dist`). D1-b, at the fixed typing,
makes a representative's `≃_c`-class, and a class, determined by its relation. Only equalities of
classes and `≃_c`: no execution of the canonical construction with no `HMGU`. -/

section Class

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **Every actual construction of the canonical arrow is `≃_c` to the direct arrow, over a
signature with a sort oracle, a code of its sorts and a closed value of each sort** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #559, 6178183346, item 6): both are
representatives with the relation `distRel` (#559's `distributionExecution_caseArrow`,
`DirectWitnesses.arrowRel_distArrow`), so `≃_c` by D1-b (`arrowQuotientSeparation_at`). `≃_c`, not
an execution: the construction is supplied, and its existence takes `HMGU`. -/
theorem equivC_distributionExecution (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) {F : RawConstellation signature}
    (hF : ArrowQuotientDistributive.DistributionExecution F) :
    EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
      (.prod A (.sum B C))) 0 1) F distArrow :=
  have h := ArrowQuotientDistributive.distributionExecution_caseArrow O K hd A B C hF
  (arrowQuotientSeparation_at O _ _ ⟨F, h.1⟩ ⟨distArrow, caseArrow_distArrow hd A B C⟩).mpr
    fun x y => (h.2 x y).trans (arrowRel_distArrow hd A B C x y).symm

/-- **The canonical class is the direct arrow's, over a signature with a sort oracle, a code of its
sorts and a closed value of each sort** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; the review of #559, 6178183346, item 6: "showing its relation equals the canonical class is
not by itself a proof of HMGU-free execution of the canonical construction"): at every proof of the
statements that `dist` reads, the relation of `dist` is `distRel` (#559's `rel_dist`), which is the
direct arrow's (`DirectWitnesses.arrowRel_distArrow`); the relation of a class is injective
(`ArrowQuotientHom.rel_injective`, D1-b). An equality of classes, through the relations. -/
theorem dist_eq_directDist (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hu : DistAt S) (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientDistributive.dist hj hk hkc hπ hpc hpk hex hA hc A B C = directDist hu A B C := by
  have hs := arrowQuotientSeparation_at O
  refine ArrowQuotientHom.rel_injective hs (funext fun x => funext fun y => propext ?_)
  exact (ArrowQuotientDistributive.rel_dist O K hd hs hj hk hkc hπ hpc hpk hex hA hc A B C x
    y).trans (arrowRel_distArrow hd A B C x y).symm

end Class

/-- **`DirectWitnesses.directClass`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): on representatives (`DirectWitnesses.equivC_distributionExecution`) and on the classes
(`DirectWitnesses.dist_eq_directDist`). -/
theorem directClass_holds : directClass :=
  fun _ O K _ hd => ⟨fun A B C _ hF => equivC_distributionExecution O K hd A B C hF,
    fun hu hj hk hkc hπ hpc hpk hex hA hc A B C =>
      dist_eq_directDist O K hd hu hj hk hkc hπ hpc hpk hex hA hc A B C⟩

/-- **`DirectWitnesses.directInverseLaws`, proved** (generated; ledger G1.comp, given S0.* and
S1.wire): the direct arrow is case-defined with the relation `distRel`
(`DirectWitnesses.caseArrow_distArrow`, `DirectWitnesses.arrowRel_distArrow`), so #559's
`undist_comp_of_rel` and `comp_undist_of_rel` apply to every execution of either cut, Lemma A at
the fixed typing being `arrowQuotientLemmaA_at`. No `HMGU`: the executions are supplied. -/
theorem directInverseLaws_holds : directInverseLaws :=
  fun _ O K _ hd A B C _ =>
    ⟨fun hE => ArrowQuotientDistributive.undist_comp_of_rel O hd (arrowQuotientLemmaA_at O K hd)
        (caseArrow_distArrow hd A B C) (arrowRel_distArrow hd A B C) hE,
      fun hE => ArrowQuotientDistributive.comp_undist_of_rel O hd (arrowQuotientLemmaA_at O K hd)
        (caseArrow_distArrow hd A B C) (arrowRel_distArrow hd A B C) hE⟩

end DirectWitnesses

end TranscendentalSyntax.MLL.CaseTyped
