import Experiments.CaseTyped.DeterminacyCriterion
import Experiments.CaseTyped.Realisation

/-!
# R_c⁺: the members of `⊢ A^⊥, B` (J1, DT's D1-a)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is J1 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Junction"): DT's D1-a, the classification of every member of the
arrows' sequent `⊢ A^⊥, B` between generated types, which the review of #492 lists as open ("D1-a
(all members up to appropriate presentation)"), with its two corollaries; and D1-a, with the K3
analogue for every member, over any sort signature with a value of each sort.

**What it proves.**
- *Over any sort signature with a value of each sort* (the review of #509, issuecomment-7342955052,
  item 6 (ii): "Approve generalizing the base proofs in place"): the two test families, their
  verdicts, DT's steps and D1-a read the generated types only through a value of each type
  (`genValue`) and its inhabitedness (`sortInhabited_gen`), so they are stated over any signature
  `S` with a value function `d`, `hd : ∀ s, IsValue S s (d s)`: the families `pointEmptyTestsAt`
  and `pointDiscardTestsAt`, `placedTestsC_of_pointEmptyTests_at`,
  `placedTestsC_of_pointDiscardTests_at`, `pSh_pointEmpty_of_arrowSequent_at`,
  `pSh_pointDiscard_of_arrowSequent_at`, the steps (`hasPlusInput_of_pSh_at`, …,
  `not_unifiable_inputs_of_h3c_at`), `rcShaped_of_pointTests_at`, `rcShaped_of_arrowSequent_at`,
  `arrowMembersRcShaped_at` (the statement `CaseTyped.Naturals.Targets` names
  `arrowMembersRcShapedAt S`) and `arrowSequent_iff_rcShaped_exhaustiveAt_at`. Steps 4 and 6 read
  `d` through `exists_value_of_inT_at`, the other steps no value. The statements at the generated
  types, the target's proof among them, are their instances with `genValue`, unchanged; and
  `pointEmptyTests` and `pointDiscardTests` are the general families at the generated types, by
  definition.
- *D1-a* (`arrowMembersRcShaped_holds`, the target `arrowMembersRcShaped`): every member of
  `⊢ A^⊥, B` is R_c-shaped at the arrows' placement (`rcShaped_of_arrowSequent`) and exhaustive at
  its input, on the nose. `RcShaped` admits pads inside the arrow stars, and a member has no other
  pad: no blank star, no star of pads, no bystander star.
- *DT's (⇒), step by step* (DT report ll. 175–184; VDT report ll. 117–126), against two tests of
  the sequent only, `[−i(c)] ⊎ ∅` and `[−i(c)] ⊎ ε` with `c` closed
  (`pSh_pointEmpty_of_arrowSequent`, `pSh_pointDiscard_of_arrowSequent`), read as IC6's
  `pointConsumers`:
  1. `f` has a `+i` ray (`hasPlusInput_of_pSh`). Otherwise, against `ε`, `f` needs a `−o` ray, or
     the point and `ε` are two isolated stars of a pair with no link; then it has no `+o` ray
     (H3_c (ii)); and against `∅` the pair has no link, and two stars, the point and one of `f`.
  2. `f` has no `−i` ray (`not_minusInput_of_pSh`): a `+i` ray would have two partners under two
     skeleton keys, the point's ray and the `−i` ray (H3_c (ii), `not_h3c_of_internalLink`).
  3. Each star has at most one `+i` ray (`input_unique_of_pSh`): H3_c (iii) at the point's ray.
  4. `f` has a `−o` ray (`hasMinusOutput_of_pSh`): otherwise `ε` is isolated, its own class,
     beside the correct saturated diagram `P–h` of the point and a holder `h` of the input, against
     a closed instance of `h`'s guard (`exists_correctSaturated_pointHolder`,
     `not_shadowClassCount_one_of_isolated`). And no `+o` ray (`not_plusOutput_of_pSh`, H3_c (ii)).
  5. Each star has exactly one `−o` ray: at most one (`output_unique_of_pSh`, H3_c (iii) at `ε`'s
     ray), and one in every star (`output_of_occurs_of_h3c`), since with two stars or more every
     star is an alternative of the input's split, whose even profiles (H3_c (i)) carry a `−o` ray
     from one star to every other: DT's "one per alternative".
  6. Every star holds a `+i` ray (`input_of_occurs_of_pSh`): a star without one is isolated
     against `[−i(c)] ⊎ ∅`, its own class beside `P–h`.
  7. `f` is exhaustive: DT's uncovered closed value against `∅`, which is IC6 on R_c-shaped arrows
     (`arrowSequent_iff_exhaustiveAt`), once the shape is known; read from the point/empty tests
     alone, it is `exhaustiveAt_of_pointEmptyTests`.

  The guards of two stars do not unify (`not_unifiable_inputs_of_h3c`, H3_c (i)), and
  `rcShaped_of_arrowShape` turns the shape of a single-leaf arrow (`ArrowShape`) into `RcShaped`.
- *The members are exactly the exhaustive R_c-shaped arrows*
  (`arrowSequent_iff_rcShaped_exhaustiveAt`), with IC6 on R_c-shaped arrows: DT's D1-a, an iff.
- *The criterion with two test families* (`arrowSequent_iff_pointTests`; the review of #494,
  item 1): a constellation is a member of `⊢ A^⊥, B` iff it passes the point/empty test
  `[−i(c)] ⊎ ∅` (`pointEmptyTests`) and the point/discard test `[−i(c)] ⊎ ε`
  (`pointDiscardTests`) at every closed input `c`. Both families are tests of the sequent
  (`placedTestsC_of_pointEmptyTests`, `placedTestsC_of_pointDiscardTests`). Sufficiency is against
  the full placed-test family: the shape from DT's steps, which read only these verdicts
  (`rcShaped_of_pointTests`, which `rcShaped_of_arrowSequent` now instantiates), coverage from the
  uncovered-point obstruction against `[−i(c)] ⊎ ∅` (`exhaustiveAt_of_pointEmptyTests`), and then
  every placed test by IC6 on R_c-shaped arrows.
- *The member classes* (`memberClasses_correspond`; DT's Corollary D1-c for members; the review of
  #495): the `≃_c`-classes of the members of `⊢ A^⊥, B` correspond to the total maps
  `V_A → Real⁺(B)`, given by their graphs: D1-a with `CaseTyped.Realisation`'s clauses for total
  maps (`candidateClasses_correspond`, `realPlusPartialMap_arrowRel`) and D1-b. It classifies every
  member class, by realisable values; K3, below, the deterministic ones, by functions.
- *The K3 analogue for every member*: a member of `⊢ A^⊥, B` is `≃_c` to an arrow of `M_c^gen`
  iff its relation is functional (`equivC_caseArrow_iff_functional_of_arrowSequent`), iff, with
  principal unifiers, it satisfies the copy law (`equivC_caseArrow_iff_copyLaw_of_arrowSequent`):
  #492's forms, with D1-a for their shape hypotheses. And for every constellation
  (`equivC_caseArrow_iff_arrowSequent_functional`, `equivC_caseArrow_iff_arrowSequent_copyLaw`):
  the sequent's tests are interface tests at the arrows' location
  (`testUniverse_of_placedTestsC`), so `≃_c` to a member makes a member (`arrowSequent_of_equivC`),
  and `M_c^gen(A, B)` is, up to `≃_c`, the set of members satisfying the copy law. Each is the
  instance at the generated types of its form over a sort signature (the review of #518, item 5
  (ii), "Other modules only when needed"; `CaseTyped.Composition`'s composition of the functional
  members reads `arrowSequent_of_equivC_at`): `testUniverse_of_placedTestsC_at` reads no datum of
  the signature, `arrowSequent_of_equivC_at` a value of each sort, and the four K3 statements
  (`equivC_caseArrow_iff_functional_of_arrowSequent_at`,
  `equivC_caseArrow_iff_copyLaw_of_arrowSequent_at`,
  `equivC_caseArrow_iff_arrowSequent_functional_at`, `equivC_caseArrow_iff_arrowSequent_copyLaw_at`)
  the data of #492's forms over a signature: a sort oracle, a value of each sort and an exact
  singleton-sort classifier, with principal unifiers and a code of the sorts for the copy law.

**Source contract.**
- DT's final report: §0, ll. 41–45 (D1: "every member of ⊢ A^⊥, B is, up to pads, an exhaustive
  R_c-shaped split, and conversely", l. 42; "No member has a bystander star, a blank star, two
  rays at one site, or both signs at a site", l. 44); §1.4, ll. 168–191 (the theorem, l. 173; the
  proof of (⇒), ll. 175–184, steps 1–7; (⇐), l. 186); §1.5, ll. 221–223 (Corollary D1-c: "Member
  classes correspond to total maps V_A → Real⁺(B)"); §1.10, ll. 330–331 (the K3 analogue).
- VDT's final report: l. 19 (claim 2, confirmed); claim 2, ll. 113–135 ((⇒) re-derived,
  ll. 117–126; the search for counterexamples, from l. 130; l. 135, the two families as computed
  evidence: "Every constellation surviving the 2|V_A| necessity tests also passed all of S_fin").
- The review of #494, item 1: "Extract an explicitly named finite two-family testing criterion
  (point/empty and point/discard for all closed inputs) … prove sufficiency against the full
  placed-test family … without claiming test minimality". The review of #495: "state a short
  memberClasses_correspond theorem combining #494's D1-a with #495's total-map clauses, then
  explicitly distinguish it from the deterministic hom-set classification (K3)".
- The DT/GC record 7236434619 §1 ("Members (D1-a) [checked in outline]"; "So M_c^gen(A, B) =
  {members satisfying the copy law} / ≃_c"); the VDT record 7238091634 §1; the VTa record
  7230621504 §1 (the sequent's tests, points ⊙ co-points, B18).
- The review of #492: D1-a open, and the K3 analogue "correct precisely on R_c-shaped members".

**What is not claimed.**
- Anything beyond the arrows' placement (DT §3): `⅋`-codomains and `⅋`-domains, non-located
  constellations; sort signatures with an empty sort (the general forms ask a value of every
  sort). D1-a at N, `CaseTyped.Naturals.Targets`' `arrowMembersRcShapedNat`, is
  `arrowMembersRcShaped_at`'s statement at N; its proof, by that instance, is P3's second wave's,
  in `CaseTyped.Naturals.Members` (`arrowMembersRcShapedNat_holds`), which imports this module. The
  criterion with two test families and the member classes stay at the generated types: the member
  classes read the ground realisation, which enumerates the values of a type.
- An equivalence on the quotient of the members by `≃_c`, or a category: `memberClasses_correspond`
  states the correspondence of classes by its three clauses, and total relations with realisable
  fibres need not be closed under relational composition (the review of #495).
- DT's "Beyond R_c shape" (DT report ll. 335–342) and `P`; the `×` form and the literal laws
  (D-5); composition.
- The minimality of the two test families: that no smaller family of tests decides membership is
  not stated.

**Choices made here.**
- *No presentation.* The target holds on the nose, so no normal form "after removing pads" is
  defined: DT's removal of pads is `RcShaped`'s admission of pads in its stars.
- *The tests.* `ε` is read as IC6's `pointConsumers` with the one guard `X` under the empty sort
  context; the context does not change the constellation. Steps 4 and 6 take a closed instance of a
  holder's guard (`exists_value_of_inT_at`), so that `P–h` is correct; the other steps any closed
  value (`d A`, `genValue` at the generated types). The two families are named in that normal form,
  and the criterion is stated for every constellation: the members' universe follows from one
  passed test.
- *The families over a signature are new definitions of support* (`pointEmptyTestsAt`,
  `pointDiscardTestsAt`): `pointEmptyTests` and `pointDiscardTests` are unchanged, and are those at
  the generated types by definition, so the statements at the generated types keep their types.
  Their parameter is a value of each sort, `d` with `hd`, as IC6's general form takes, not a sort
  oracle: the proofs read values only.
- *Step 5's "one per alternative"* is proved by the even split, H3_c (i), which DT's "ε's ray has
  one partner port" leaves implicit; `ε`'s port gives the "at most one" half.

**Choice.** `rcShaped_of_arrowSequent`, D1-a's shape half, `rcShaped_of_pointTests`, every step,
the two families and their lemmas, and the general forms of all of these (the `…_at` forms and the
families `pointEmptyTestsAt`, `pointDiscardTestsAt`), use no `Classical.choice`: whether a ray is a
site ray of a given sign and site is decided by R00's recogniser `siteRayParts`
(`siteRay_or_not`), over a star's finitely many rays (`starSiteRay_or_not`) and a finite support
(`hasSiteRay_or_not`, with `exists_lt_or_not`); and `omega` closes no goal but `False`.
`arrowMembersRcShaped_at`, `arrowMembersRcShaped_holds`,
`arrowSequent_iff_rcShaped_exhaustiveAt_at` and `arrowSequent_iff_rcShaped_exhaustiveAt` use it
through IC6 on R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt_at`,
`arrowSequent_iff_exhaustiveAt`), `exhaustiveAt_of_pointEmptyTests` by contradiction, and
`arrowSequent_iff_pointTests` through both; `memberClasses_correspond` through IC6, D1-b and the
realisation; the four K3 corollaries and their general forms through #492's
`equivC_caseArrow_iff_member_at`. `testUniverse_of_placedTestsC`, `arrowSequent_of_equivC` and
their general forms use none.

**Ledger** (plan §4). Scope: base. Generated here: `arrowMembersRcShaped_at`,
`arrowMembersRcShaped_holds`, `rcShaped_of_arrowSequent_at`, `rcShaped_of_arrowSequent`,
`arrowSequent_iff_rcShaped_exhaustiveAt_at`, `arrowSequent_iff_rcShaped_exhaustiveAt`,
`rcShaped_of_pointTests_at`, `rcShaped_of_pointTests`, `arrowSequent_iff_pointTests` and
`memberClasses_correspond` (G1.rel, given S0.*);
`equivC_caseArrow_iff_functional_of_arrowSequent` and
`equivC_caseArrow_iff_arrowSequent_functional`, with their general forms `…_at` (G1.D4, given S0.*);
`equivC_caseArrow_iff_copyLaw_of_arrowSequent` and `equivC_caseArrow_iff_arrowSequent_copyLaw`, with
their general forms `…_at` (G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU). Support, proved: the
steps and the helpers, each under the S-id its docstring names, with their general forms and the
general families, and `exists_lt_or_not` under none. Supplied here: nothing. The target
`arrowMembersRcShaped` (G1.rel) is proved here.

**Imports.** `CaseTyped.DeterminacyCriterion`, for IC6 on R_c-shaped arrows and #492's K3
analogue; through it `CaseTyped.InternalCompleteness` (IC6's `pointConsumers` and its lemmas,
`not_shadowClassCount_one_of_noLink`, `not_shadowClassCount_one_arrowPair`, `noLink_of_sign`,
`hasPartner_of_linkable`, `exists_occurs_of_rcShaped`, and IC6 on R_c-shaped arrows over any
signature, `arrowSequent_iff_exhaustiveAt_at`), `CaseTyped.Roles`
(`arrowSequentTests_holds`, `caseType_of_basisPoints`, `discardStar_coPoints`,
`not_h3c_of_internalLink`, `formulaLocation_literal`), `CaseTyped.CoPoints`
(`coPoints_iff_testsOf_basis`, `psh_point_empty`, `exists_value_of_inT_at`, `genValue`,
`instanceSet_of_unifiable`), `CaseTyped.TreeComponents` (`PartnerC.exists_siteRay`, `rayPort_ext`),
`CaseTyped.Grounding` (`LinkDiagram.correct_of_solves`, `LinkDiagram.edgeHolds_iff_payloads`),
`CaseTyped.RelationalInvariance` (`rayRef_eq_rayAt`, `exists_of_starRayAt`, `starRayAt_val`) and
`CaseTyped.ArrowPlacement` (`ArrowShape`, the shape converse `rcShaped_of_arrowShape`, which #495
moved there from `CaseTyped.FreshNormalisation`, the placement and location lemmas); R00's
recogniser `LocalisedStellar.siteRayParts`. `CaseTyped.Realisation`, for #495's clauses for total
maps (`candidateClasses_correspond`, `realPlusPartialMap_arrowRel`, `RealPlusPartialMap`), with
D1-b (`equivC_iff_arrowRel`) through `CaseTyped.ArrowRelations`. `CaseTyped.Realisation` imports
neither this module nor `CaseTyped.DeterminacyCriterion`, so there is no cycle; and nothing here
below the K3 corollaries uses the copy law, so the shape classification stays logically below
them (the review of #494, item 2). `CaseTyped.Composition` imports this one, for D1-a's shape in
the composition of the members with functional relations (`composite_functionalMembers`); no
foundation module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Partners in a pair, by the signs at a site -/

section Partners

variable {S : SortSignature} {L : Location S}

/-- **A site ray whose opposite is absent has no partner** (support; ledger S0.duality): a partner
under `D_c` of `±ℓ(t)` is a ray `∓ℓ(u)`. -/
theorem not_partnerC_of_not_hasSiteRay {X : RawConstellation signature} {n p : Nat} {c : Bool}
    {ℓ : StableSite} {t : Term signature}
    (h : X.rayRef n p = some (LocalisedStellar.siteRay c ℓ t))
    (hno : ¬ LocalisedStellar.HasSiteRay X (!c) ℓ) (m q : Nat) : ¬ PartnerC L X n p m q := by
  rintro ⟨x, y, hx, hy, hd⟩
  rw [h] at hx
  obtain ⟨u, rfl, -⟩ := hd.of_siteRay (Option.some.inj hx).symm
  exact hno ⟨m, q, u, hy⟩

/-- **A plain ray has no partner** (support; ledger S0.duality): a pad is no site ray. -/
theorem not_partnerC_of_plain {X : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : X.rayRef n p = some x) (hx : PlainTerm x) (m q : Nat) : ¬ PartnerC L X n p m q := by
  rintro ⟨x', y, hx', -, b, ℓ, t, u, rfl, -⟩
  rw [h] at hx'
  obtain rfl := Option.some.inj hx'
  exact LocalisedStellar.siteRay_not_plain hx

/-- **The site rays of `M ⊎ T` are the member's or the test's** (support; ledger S0.pres). -/
theorem hasSiteRay_pairUnion {M T : RawConstellation signature} {c : Bool} {ℓ : StableSite}
    (h : LocalisedStellar.HasSiteRay (pairUnion M T) c ℓ) :
    LocalisedStellar.HasSiteRay M c ℓ ∨ LocalisedStellar.HasSiteRay T c ℓ := by
  obtain ⟨n, p, t, h⟩ := h
  rw [rayRef_pairUnion] at h
  split at h
  · exact .inl ⟨_, _, _, h⟩
  · exact .inr ⟨_, _, _, h⟩

end Partners

/-! ## The site rays of an arrow against a point and consumers -/

section ArrowTest

variable {S : SortSignature} {L : Location S} {i o : StableSite} {f : RawConstellation signature}
  {x : Term signature} {G : GuardFamily S}

/-- **The site rays of `[−i(x)] ⊎ G`** (support; ledger S0.pres): the point's `−i` ray, and a `+o`
ray when there is a consumer. -/
theorem hasSiteRay_pointConsumers {c : Bool} {ℓ : StableSite}
    (h : LocalisedStellar.HasSiteRay (pointConsumers i o x G) c ℓ) :
    (c = false ∧ ℓ = i) ∨ (c = true ∧ ℓ = o ∧ G ≠ []) := by
  obtain ⟨m, p, t, h⟩ := h
  rcases rayRef_pointConsumers h with ⟨-, -, he⟩ | ⟨-, -, hj, he⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr ⟨rfl, rfl, fun hG => by subst hG; exact absurd hj (Nat.not_lt_zero _)⟩

/-- **A sign and site absent from an arrow and from its test are absent from the pair** (support;
ledger S0.pres). -/
theorem not_hasSiteRay_arrowPair {c : Bool} {ℓ : StableSite}
    (hf : ¬ LocalisedStellar.HasSiteRay f c ℓ) (hpt : ¬ (c = false ∧ ℓ = i))
    (hcons : ¬ (c = true ∧ ℓ = o ∧ G ≠ [])) :
    ¬ LocalisedStellar.HasSiteRay (pairUnion f (pointConsumers i o x G)) c ℓ := fun h =>
  (hasSiteRay_pairUnion h).elim hf fun h => (hasSiteRay_pointConsumers h).elim hpt hcons

/-- **The point is no alternative of the test** (support; ledger S0.H3c): it holds no `+` ray. -/
theorem not_isAlternative_pointConsumers_point (d : StableSite) :
    ¬ IsAlternative L (pointConsumers i o x G) 0 d := fun h => by
  have := (holdsPlusAt_pointConsumers.mp h.2.1).2.1
  omega

/-- **A lone consumer is no alternative of the test** (support; ledger S0.H3c): no other star of
the test holds a `+` ray. -/
theorem not_isAlternative_pointConsumers_consumer (hG : G.length = 1) (d : StableSite) :
    ¬ IsAlternative L (pointConsumers i o x G) 1 d := by
  rintro ⟨-, -, k', hk', hplus⟩
  obtain ⟨-, hodd, hlt⟩ := holdsPlusAt_pointConsumers.mp hplus
  rw [hG] at hlt
  exact hk' (by omega)

/-- **A lone consumer, star `3` of the pair, is no alternative** (support; ledger S0.H3c). -/
theorem not_altIn_arrowPair_consumer (hG : G.length = 1) (d : StableSite) :
    ¬ AltIn L f (pointConsumers i o x G) 3 d := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · omega
  · exact not_isAlternative_pointConsumers_consumer hG d h

/-- **The point is star `1` of the pair** (support; ledger S0.pres). -/
theorem occurs_arrowPair_point : Occurs (pairUnion f (pointConsumers i o x G)) 1 :=
  RawConstellation.isSome_of_rayRef (rayRef_arrowPair_point (f := f) (i := i) (o := o) (x := x)
    (G := G))

/-- **The first consumer is star `3` of the pair** (support; ledger S0.pres). -/
theorem occurs_arrowPair_consumer (hG : 0 < G.length) :
    Occurs (pairUnion f (pointConsumers i o x G)) 3 :=
  RawConstellation.isSome_of_rayRef (rayRef_arrowPair_consumer (f := f) (i := i) (x := x) hG)

/-- **The site rays of `f ⊎ ([−i(x)] ⊎ G)`, by sign and site** (support; ledger S0.pres): `f`'s at
the even stars, the point's `−i` ray at `(1, 0)`, and the consumers' `+o` rays at `(4j + 3, 0)`. -/
theorem rayRef_arrowPair_siteRay {n p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion f (pointConsumers i o x G)).rayRef n p =
      some (LocalisedStellar.siteRay c ℓ t)) :
    (n % 2 = 0 ∧ f.rayRef (n / 2) p = some (LocalisedStellar.siteRay c ℓ t)) ∨
      (n = 1 ∧ p = 0 ∧ c = false ∧ ℓ = i) ∨
      (∃ j, n = 4 * j + 3 ∧ p = 0 ∧ j < G.length ∧ c = true ∧ ℓ = o) := by
  rcases rayRef_arrowPair h with ⟨hn, h'⟩ | ⟨rfl, rfl, he⟩ | ⟨j, rfl, rfl, hj, he⟩
  · exact .inl ⟨hn, h'⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr ⟨j, rfl, rfl, hj, rfl, rfl⟩)

/-- **No link when the site rays at `i` are all `−` and those at `o` all `+`** (support; ledger
S0.duality): a link of `D_c` joins two site rays of opposite signs at one site. -/
theorem noLink_of_split_signs (hio : i ≠ o) {X : RawConstellation signature}
    (h : ∀ n p c ℓ t, X.rayRef n p = some (LocalisedStellar.siteRay c ℓ t) →
      (c = false ∧ ℓ = i) ∨ (c = true ∧ ℓ = o)) :
    LinkEdge X (DualC L) → False := by
  intro d
  obtain ⟨c, ℓ, t, u, hx, hy, -⟩ := d.link
  have h₁ := h _ _ _ _ _ (d.left.rayRef_eq.trans (congrArg some hx))
  have h₂ := h _ _ _ _ _ (d.right.rayRef_eq.trans (congrArg some hy))
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, h'⟩ | ⟨h, h'⟩
  · cases h
  · exact hio h'
  · exact hio h'.symm
  · cases h

end ArrowTest

/-! ## Two diagrams: an isolated star, and the point with a holder of the input -/

section Diagrams

variable {S : SortSignature} {L : Location S}

/-- **An isolated star beside a correct saturated diagram that misses it leaves no count of one**
(support; ledger S0.psh): the star's one-star diagram is correct and saturated, its rays having no
partner, and it carries the star's own label (no alternative), which no vertex of the other
diagram carries; so the two lie in two shadow classes. -/
theorem not_shadowClassCount_one_of_isolated {M T : RawConstellation signature} {j : Nat}
    (hj : Occurs (pairUnion M T) j) (hiso : ∀ p m q, ¬ PartnerC L (pairUnion M T) j p m q)
    (hnalt : ∀ d, ¬ AltIn L M T j d) (δ : PairDiagram L M T) (hδ : δ.CorrectSaturated)
    (hδj : ∀ v, δ.map.vertex v ≠ j) : ¬ ShadowClassCount L M T 1 := by
  rintro ⟨rep, -, -, hcov⟩
  have hsat : (LinkDiagram.single (pairUnion M T) (DualC L) j hj).CorrectSaturated := by
    refine ⟨LinkDiagram.single_correct j hj, LinkDiagram.single_saturated hj fun d => ⟨?_, ?_⟩⟩
    · intro e
      refine hiso d.left.index.val d.target d.right.index.val ⟨_, _, ?_, d.right.rayRef_eq, d.link⟩
      rw [← e]
      exact d.left.rayRef_eq
    · intro e
      refine hiso d.right.index.val d.source d.left.index.val
        ⟨_, _, ?_, d.left.rayRef_eq, d.link.symm⟩
      rw [← e]
      exact d.right.rayRef_eq
  obtain ⟨i₁, e₁⟩ := hcov _ hsat
  obtain ⟨i₂, e₂⟩ := hcov _ hδ
  have hi : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
  subst hi
  obtain ⟨iso⟩ := e₁.trans e₂.symm
  have hlab : VertexLabelOf L M T j (.star j) := .inr ⟨fun ⟨d, hd⟩ => hnalt d hd, rfl⟩
  rcases (iso.vertexLabel ⟨0, Nat.one_pos⟩ (.star j)).mp hlab with ⟨d, -, he⟩ | ⟨-, he⟩
  · cases he
  · injection he with he
    exact hδj _ he.symm

variable {i o : StableSite} {f : RawConstellation signature} {x : Term signature}
  {G : GuardFamily S}

/-- **The point against a holder of the input** (support; ledger S0.psh; DT report l. 182, "P–h"):
in `f ⊎ ([−i(x)] ⊎ G)`, the one link between the point's ray and an input ray `+i(π)` of the star
`k` of `f` is a correct diagram when `x` and `π` unify, and a saturated one when no other ray of
that star has a partner. Its two vertices are the point, star `1`, and the holder, star `2k`. -/
theorem exists_correctSaturated_pointHolder (hcti : L.IsCaseTyped i) (hx : PlainTerm x)
    {k p : Nat} {π : Term signature} (hp : f.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) {α β : Nat → Term signature} (hαβ : Term.subst α x = Term.subst β π)
    (hother : ∀ q, q ≠ p → ∀ m r,
      ¬ PartnerC L (pairUnion f (pointConsumers i o x G)) (2 * k) q m r) :
    ∃ δ : PairDiagram L f (pointConsumers i o x G), δ.CorrectSaturated ∧
      ∀ w, δ.map.vertex w = 1 ∨ δ.map.vertex w = 2 * k := by
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_arrowPair_point (f := f) (i := i) (o := o) (x := x) (G := G))
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even f (pointConsumers i o x G) k p).trans hp)
  have hlink : DualC L r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, i, x, π, rfl, rfl, hx, hπ, .inl hcti⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hlink
  refine ⟨δ, ⟨?_, ?_⟩, fun w => ?_⟩
  · refine δ.correct_of_solves (ξ := fun v => if v.val = 0 then α else β) fun e => ?_
    exact (δ.edgeHolds_iff_payloads (e := e) hr₁v hr₂v hx hπ).mpr hαβ
  · rintro ⟨w, pos⟩ hl
    obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hl
    rcases fin_two_eq_zero_or_one w with rfl | rfl
    · change PartnerC L _ 1 pos j q at hP
      obtain ⟨b, ℓ, t, ht, -⟩ := hP.exists_siteRay
      rcases rayRef_arrowPair_siteRay ht with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨c, h, -⟩
      · exfalso
        omega
      · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
      · exfalso
        omega
    · change PartnerC L _ (2 * k) pos j q at hP
      match Nat.decEq pos p with
      | isFalse hq => exact absurd hP (hother pos hq j q)
      | isTrue hq =>
        subst hq
        exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl hr₂i⟩
  · rcases fin_two_eq_zero_or_one w with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

end Diagrams

/-! ## A constellation typed at the arrows' location -/

section Typed

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {f : RawConstellation signature}

/-- **The site rays of a constellation typed at `{i : A, o : B}` are at `i` or at `o`** (support;
ledger S0.universe): a typed site ray sits at a site of the location. -/
theorem site_of_typed_arrow (hfT : Typed S (arrowLocation κ a b) f) {k p : Nat} {c : Bool}
    {ℓ : StableSite} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay c ℓ t)) :
    ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  obtain ⟨Γ, hΓ⟩ := hfT.rayTyped h
  rcases hΓ with ⟨c', ℓ', t', he, hℓ, -⟩ | hpad
  · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact arrowLocation_sites.mp hℓ
  · exact absurd hpad.1 LocalisedStellar.siteRay_not_plain

/-- **An input payload is in `T_A`** (support; ledger S0.universe), under the context that types its
star. -/
theorem inT_input_of_typed_arrow {A : CaseSort S.Base} (ha : κ a = some A)
    (hfT : Typed S (arrowLocation κ a b) f) {k p : Nat} {c : Bool} {π : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay c (rootSite 0) π)) :
    ∃ Γ, InT S Γ A π := by
  obtain ⟨Γ, hΓ⟩ := hfT.rayTyped h
  exact ⟨Γ, inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) hΓ⟩

end Typed

/-! ## Deciding a signed site

Whether a ray is a site ray of a given sign and site is decided by R00's recogniser
`siteRayParts`; a star has finitely many rays, and a constellation with finite support finitely many
stars. So whether a star, or a constellation with finite support, has such a ray is decided, and
DT's steps that find a ray need no choice. -/

section Decide

/-- **A bounded search decides an existential** (support; no ledger item), each instance being
decided. -/
theorem exists_lt_or_not {P : Nat → Prop} (hP : ∀ n, P n ∨ ¬ P n) :
    ∀ N, (∃ n, n < N ∧ P n) ∨ ¬ ∃ n, n < N ∧ P n
  | 0 => .inr fun ⟨n, hn, _⟩ => absurd hn (Nat.not_lt_zero n)
  | N + 1 => by
    rcases exists_lt_or_not hP N with ⟨n, hn, h⟩ | hno
    · exact .inl ⟨n, Nat.lt_succ_of_lt hn, h⟩
    · rcases hP N with h | hN
      · exact .inl ⟨N, Nat.lt_succ_self N, h⟩
      · refine .inr fun ⟨n, hn, h⟩ => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
        · exact hno ⟨n, hlt, h⟩
        · exact hN h

/-- **Whether a ray is a site ray of a given sign and site is decided** (support; ledger
S0.duality), by R00's recogniser `siteRayParts`. -/
theorem siteRay_or_not (b : Bool) (ℓ : StableSite) (x : Term signature) :
    (∃ t, x = LocalisedStellar.siteRay b ℓ t) ∨ ¬ ∃ t, x = LocalisedStellar.siteRay b ℓ t := by
  match h : LocalisedStellar.siteRayParts x with
  | none =>
    refine .inr fun ⟨t, ht⟩ => ?_
    rw [ht, LocalisedStellar.siteRayParts_siteRay] at h
    cases h
  | some (b', c, u) =>
    match Bool.decEq b' b, Nat.decEq c ℓ.colour with
    | isTrue hb, isTrue hc =>
      subst hb
      exact .inl ⟨u, LocalisedStellar.eq_siteRay_of_parts h hc⟩
    | isFalse hb, _ =>
      refine .inr fun ⟨t, ht⟩ => ?_
      rw [ht, LocalisedStellar.siteRayParts_siteRay] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact hb h.1.symm
    | _, isFalse hc =>
      refine .inr fun ⟨t, ht⟩ => ?_
      rw [ht, LocalisedStellar.siteRayParts_siteRay] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact hc h.2.1.symm

/-- **Whether a star holds a site ray of a given sign and site is decided** (support; ledger
S0.duality): it has finitely many rays. -/
theorem starSiteRay_or_not (Φ : RawConstellation signature) (k : Nat) (b : Bool)
    (ℓ : StableSite) :
    (∃ p t, Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) ∨
      ¬ ∃ p t, Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) := by
  have hP : ∀ p, (∃ t, Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) ∨
      ¬ ∃ t, Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) := by
    intro p
    cases Φ.rayRef k p with
    | none => exact .inr fun ⟨t, ht⟩ => by cases ht
    | some x =>
      rcases siteRay_or_not b ℓ x with ⟨t, rfl⟩ | hno
      · exact .inl ⟨t, rfl⟩
      · exact .inr fun ⟨t, ht⟩ => hno ⟨t, Option.some.inj ht⟩
  cases hk : Φ k with
  | none =>
    refine .inr fun ⟨p, t, h⟩ => ?_
    have hs := RawConstellation.isSome_of_rayRef h
    rw [hk] at hs
    cases hs
  | some s =>
    rcases exists_lt_or_not hP s.1 with ⟨p, -, t, h⟩ | hno
    · exact .inl ⟨p, t, h⟩
    · refine .inr fun ⟨p, t, h⟩ => hno ⟨p, ?_, t, h⟩
      have hr := LocalisedStellar.rayRef_of_some hk p
      rw [h] at hr
      split at hr
      · assumption
      · cases hr

/-- **Whether a constellation with finite support has a site ray of a given sign and site is
decided** (support; ledger S0.duality). -/
theorem hasSiteRay_or_not {Φ : RawConstellation signature} {N : Nat} (hN : Φ.SupportBelow N)
    (b : Bool) (ℓ : StableSite) :
    LocalisedStellar.HasSiteRay Φ b ℓ ∨ ¬ LocalisedStellar.HasSiteRay Φ b ℓ := by
  rcases exists_lt_or_not (fun k => starSiteRay_or_not Φ k b ℓ) N with ⟨k, -, p, t, h⟩ | hno
  · exact .inl ⟨k, p, t, h⟩
  · exact .inr fun ⟨k, p, t, h⟩ => hno ⟨k, hN k (RawConstellation.isSome_of_rayRef h), p, t, h⟩

end Decide

/-! ## The two test families: `[−i(c)] ⊎ ∅` and `[−i(c)] ⊎ ε`

The tests that DT's steps read (DT report l. 175: "It uses only [−i(c)]⊎∅ and [−i(c)]⊎ε with c
closed"), named as two families after the review of #494 (item 1), and shown to be tests of the
sequent. -/

/-- **`ε ⊎ ∅` is `ε`** (support; ledger S1.syntax): `ε` has one star, at `0`, which the union keeps
there, and the empty constellation adds none. -/
theorem discardStar_disjointUnion_empty (o : StableSite) :
    (discardStar o).disjointUnion (emptyConstellation signature) = discardStar o := by
  funext k
  show (if k % 2 = 0 then discardStar o (k / 2) else none) = discardStar o k
  match k with
  | 0 => rfl
  | k + 1 =>
    show _ = (none : Option (RawStar signature))
    split
    · obtain ⟨n, hn⟩ : ∃ n, (k + 1) / 2 = n + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
      rw [hn]
      rfl
    · rfl

/-- **The point/empty tests `[−i(c)] ⊎ ∅`** (support; ledger S0.sequent; DT report l. 175; the
review of #494, item 1): for each closed value `c` of `A`, the point `[−i(c)]` at the input with
the co-point `∅` at the output, in IC6's normal form `pointConsumers`, with no consumer. They are
tests of `⊢ A^⊥, B` (`placedTestsC_of_pointEmptyTests`). -/
def pointEmptyTests (A : CaseSort genSignature.Base) : PreBehaviour signature := fun T =>
  ∃ c, IsValue genSignature A c ∧
    T = pointConsumers (rootSite 0) (rootSite 1) c ([] : GuardFamily genSignature)

/-- **The point/discard tests `[−i(c)] ⊎ ε`** (support; ledger S0.sequent; DT report l. 175; the
review of #494, item 1): for each closed value `c` of `A`, the point `[−i(c)]` at the input with
the co-point `ε = [+o(X)]` at the output, in IC6's normal form `pointConsumers`, `ε`'s one guard `X`
under the empty sort context, which does not change the constellation. They are tests of
`⊢ A^⊥, B` (`placedTestsC_of_pointDiscardTests`). -/
def pointDiscardTests (A : CaseSort genSignature.Base) : PreBehaviour signature := fun T =>
  ∃ c, IsValue genSignature A c ∧
    T = pointConsumers (rootSite 0) (rootSite 1) c [((fun _ => none : SortCtx genSignature), X)]

/-- **The point/empty tests over a sort signature** (support; ledger S0.sequent; DT report l. 175;
the review of #494, item 1; the review of #509, item 6 (ii)): for each closed value `c` of `A`, the
point `[−i(c)]` at the input with the co-point `∅` at the output, in IC6's normal form
`pointConsumers`, with no consumer. `pointEmptyTests` is this family at the generated types, by
definition. They are tests of `⊢ A^⊥, B` at a signature with a value of each sort
(`placedTestsC_of_pointEmptyTests_at`). -/
def pointEmptyTestsAt (S : SortSignature) (A : CaseSort S.Base) : PreBehaviour signature :=
  fun T => ∃ c, IsValue S A c ∧ T = pointConsumers (rootSite 0) (rootSite 1) c ([] : GuardFamily S)

/-- **The point/discard tests over a sort signature** (support; ledger S0.sequent; DT report l. 175;
the review of #494, item 1; the review of #509, item 6 (ii)): for each closed value `c` of `A`, the
point `[−i(c)]` at the input with the co-point `ε = [+o(X)]` at the output, in IC6's normal form
`pointConsumers`, `ε`'s one guard `X` under the empty sort context. `pointDiscardTests` is this
family at the generated types, by definition. They are tests of `⊢ A^⊥, B` at a signature with a
value of each sort (`placedTestsC_of_pointDiscardTests_at`). -/
def pointDiscardTestsAt (S : SortSignature) (A : CaseSort S.Base) : PreBehaviour signature :=
  fun T => ∃ c, IsValue S A c ∧
    T = pointConsumers (rootSite 0) (rootSite 1) c [((fun _ => none : SortCtx S), X)]

section Verdicts

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The point/empty tests are tests of `⊢ A^⊥, B`, over any sort signature with a value `d s` of
each sort** (support; ledger S0.sequent; DT report l. 175): a point of `A` with the co-point `∅` is
a test of the sequent (`arrowSequentTests_holds`, its bases inhabited by `d`), read as IC6's
`pointConsumers` with no consumer. That `∅` is a co-point is read off the basis
(`coPoints_iff_testsOf_basis`, `psh_point_empty`), with no choice. `placedTestsC_of_pointEmptyTests`
is its instance at the generated types. -/
theorem placedTestsC_of_pointEmptyTests_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) {T : RawConstellation signature} (hT : pointEmptyTestsAt S A T) :
    placedTestsC κ (arrowPlacement a b) T := by
  obtain ⟨v, hv, rfl⟩ := hT
  have htests := arrowSequentTests_holds S κ a b A B (fun b => ⟨d (.base b), hd _⟩) ha hb
  have hQ : coPoints B (rootSite 1) (emptyConstellation signature) :=
    (coPoints_iff_testsOf_basis _).mpr ⟨testUniverse_empty, fun _ ⟨w, hw, hM⟩ => by
      rw [hM]
      exact psh_point_empty (isValue_iff_inT_none.mp hw)⟩
  have hT := (htests ((point (rootSite 0) v).disjointUnion
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)))).mpr
      ⟨_, _, caseType_of_basisPoints ⟨v, hv, rfl⟩, hQ, rfl⟩
  rw [disjointUnion_empty_empty, ← familyConsumers_nil (S := S) (rootSite 1)] at hT
  exact hT

/-- **The point/discard tests are tests of `⊢ A^⊥, B`, over any sort signature with a value `d s`
of each sort** (support; ledger S0.sequent; DT report l. 175): a point of `A` with the co-point `ε`
(`discardStar_coPoints`, at the sort `B`, inhabited by `d B`) is a test of the sequent, read as
IC6's `pointConsumers` with one consumer, `ε`'s guard `X`. `placedTestsC_of_pointDiscardTests` is
its instance at the generated types. -/
theorem placedTestsC_of_pointDiscardTests_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) {T : RawConstellation signature} (hT : pointDiscardTestsAt S A T) :
    placedTestsC κ (arrowPlacement a b) T := by
  obtain ⟨v, hv, rfl⟩ := hT
  have htests := arrowSequentTests_holds S κ a b A B (fun b => ⟨d (.base b), hd _⟩) ha hb
  have hT := (htests ((point (rootSite 0) v).disjointUnion
      ((discardStar (rootSite 1)).disjointUnion (emptyConstellation signature)))).mpr
      ⟨_, _, caseType_of_basisPoints ⟨v, hv, rfl⟩, discardStar_coPoints ⟨d B, hd B⟩, rfl⟩
  rw [discardStar_disjointUnion_empty] at hT
  exact hT

/-- **A member passes `[−i(c)] ⊎ ∅`, over any sort signature with a value of each sort** (support;
ledger S0.sequent; DT report l. 175), for every closed value `c` of `A`: the point/empty tests are
tests of the sequent (`placedTestsC_of_pointEmptyTests_at`). No choice. -/
theorem pSh_pointEmpty_of_arrowSequent_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) {v : Term signature} (hv : IsValue S A v) :
    PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)) :=
  hmem.2 _ (placedTestsC_of_pointEmptyTests_at hd ha hb ⟨v, hv, rfl⟩)

/-- **A member passes `[−i(c)] ⊎ ε`, over any sort signature with a value of each sort** (support;
ledger S0.sequent; DT report l. 175), for every closed value `c` of `A`: the point/discard tests
are tests of the sequent (`placedTestsC_of_pointDiscardTests_at`), `ε`'s guard `X` under any sort
context, which does not change the constellation. -/
theorem pSh_pointDiscard_of_arrowSequent_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) {v : Term signature} (hv : IsValue S A v)
    (Γ : SortCtx S) :
    PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v [(Γ, X)]) :=
  hmem.2 _ (placedTestsC_of_pointDiscardTests_at hd ha hb ⟨v, hv, rfl⟩)

end Verdicts

/-! ### The two families' verdicts at the generated types

The base's statements, unchanged: the instances of the general forms above with the generated
types' values, `genValue`. -/

section VerdictsGen

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **The point/empty tests are tests of `⊢ A^⊥, B`** (support; ledger S0.sequent; DT report
l. 175): a point of `A` with the co-point `∅` is a test of the sequent (`arrowSequentTests_holds`),
read as IC6's `pointConsumers` with no consumer; `placedTestsC_of_pointEmptyTests_at` at the
generated types. No choice. -/
theorem placedTestsC_of_pointEmptyTests (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hT : pointEmptyTests A T) :
    placedTestsC κ (arrowPlacement a b) T :=
  placedTestsC_of_pointEmptyTests_at isValue_genValue ha hb hT

/-- **The point/discard tests are tests of `⊢ A^⊥, B`** (support; ledger S0.sequent; DT report
l. 175): a point of `A` with the co-point `ε` (`discardStar_coPoints`) is a test of the sequent,
read as IC6's `pointConsumers` with one consumer, `ε`'s guard `X`;
`placedTestsC_of_pointDiscardTests_at` at the generated types. -/
theorem placedTestsC_of_pointDiscardTests (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hT : pointDiscardTests A T) :
    placedTestsC κ (arrowPlacement a b) T :=
  placedTestsC_of_pointDiscardTests_at isValue_genValue ha hb hT

/-- **A member passes `[−i(c)] ⊎ ∅`** (support; ledger S0.sequent; DT report l. 175), for every
closed value `c` of `A`: `pSh_pointEmpty_of_arrowSequent_at` at the generated types. No choice. -/
theorem pSh_pointEmpty_of_arrowSequent (ha : κ a = some A) (hb : κ b = some B)
    (hmem : arrowSequent κ a b f) {v : Term signature} (hv : IsValue genSignature A v) :
    PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily genSignature)) :=
  pSh_pointEmpty_of_arrowSequent_at isValue_genValue ha hb hmem hv

/-- **A member passes `[−i(c)] ⊎ ε`** (support; ledger S0.sequent; DT report l. 175), for every
closed value `c` of `A`, `ε`'s guard `X` under any sort context, which does not change the
constellation: `pSh_pointDiscard_of_arrowSequent_at` at the generated types. -/
theorem pSh_pointDiscard_of_arrowSequent (ha : κ a = some A) (hb : κ b = some B)
    (hmem : arrowSequent κ a b f) {v : Term signature} (hv : IsValue genSignature A v)
    (Γ : SortCtx genSignature) :
    PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v [(Γ, X)]) :=
  pSh_pointDiscard_of_arrowSequent_at isValue_genValue ha hb hmem hv Γ

end VerdictsGen

/-! ## DT's steps, against `[−i(c)] ⊎ ∅` and `[−i(c)] ⊎ ε`

Over any sort signature: steps 4 and 6 take a closed instance of a holder's guard, through a value
`d s` of each sort (`exists_value_of_inT_at`); the other steps read no value. Their statements at
the generated types follow, as instances. -/

section Steps

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **Against `ε`, no `+o` ray beside a `−o` ray, over any sort signature** (support; ledger S0.H3c;
DT report l. 177 and step 4, l. 181; VDT report ll. 119 and 123): a `+o` ray of `f` and `ε`'s ray
would both be partners of a `−o` ray, under two skeleton keys (H3_c (ii),
`not_h3c_of_internalLink`). `not_plusOutput_of_pSh` is its instance at the generated types. -/
theorem not_plusOutput_of_pSh_at (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed S (arrowLocation κ a b) f) {v : Term signature}
    {G : GuardFamily S} (hG : G.length = 1) (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    (hmo : LocalisedStellar.HasSiteRay f false (rootSite 1)) :
    ¬ LocalisedStellar.HasSiteRay f true (rootSite 1) := by
  obtain ⟨-, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hG0 : 0 < G.length := by omega
  rintro ⟨k', p', u', hu'⟩
  obtain ⟨k, p, u, hu⟩ := hmo
  exact not_h3c_of_internalLink hcto true hu hu'
    ((LocalisedStellar.rayRef_oneRay_union_odd 0 0).trans (rayRef_familyConsumers_of_lt hG0))
    (plainTerm_of_typed_rayRef hfT hu) (plainTerm_of_typed_rayRef hfT hu')
    (hGp _ (List.getElem_mem hG0)) (not_isAlternative_pointConsumers_consumer hG)
    hε.1.core.h3c

/-- **DT's step 1, over any sort signature: `f` has a `+i` ray** (support; ledger S0.psh; DT report
ll. 176–178; VDT report ll. 118–120). Otherwise the point is isolated. Against `ε`, `f` then needs
a `−o` ray, or `ε` is isolated too (no link at all, two classes); and then no `+o` ray (H3_c).
Against `∅` every site ray is then a `−` ray, so there is no link, and the point and a star of `f`
give two classes. `hasPlusInput_of_pSh` is its instance at the generated types. -/
theorem hasPlusInput_of_pSh_at (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed S (arrowLocation κ a b) f) {N : Nat} (hN : f.SupportBelow N)
    {v : Term signature} {G : GuardFamily S} (hG : G.length = 1)
    (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)))
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G)) :
    LocalisedStellar.HasSiteRay f true (rootSite 0) := by
  have hio := rootSite_zero_ne_one
  have hG0 : 0 < G.length := by omega
  refine (hasSiteRay_or_not hN true (rootSite 0)).resolve_right fun hno => ?_
  -- Against `ε`, `f` has a `−o` ray.
  have hmo : LocalisedStellar.HasSiteRay f false (rootSite 1) := by
    refine (hasSiteRay_or_not hN false (rootSite 1)).resolve_right fun hno' => ?_
    refine not_shadowClassCount_one_of_noLink (noLink_of_split_signs hio fun n p c ℓ t h => ?_)
      occurs_arrowPair_point (occurs_arrowPair_consumer hG0) (fun lab h₁ h₃ => ?_) hε.2
    · rcases rayRef_arrowPair_siteRay h with ⟨-, h⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, -, -, rfl, rfl⟩
      · rcases site_of_typed_arrow hfT h with rfl | rfl <;> cases c
        · exact .inl ⟨rfl, rfl⟩
        · exact absurd ⟨_, _, _, h⟩ hno
        · exact absurd ⟨_, _, _, h⟩ hno'
        · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · rw [vertexLabelOf_iff_of_noAlt not_altIn_arrowPair_point lab] at h₁
      rw [vertexLabelOf_iff_of_noAlt (not_altIn_arrowPair_consumer hG) lab, h₁] at h₃
      injection h₃ with h₃
      omega
  -- So no `+o` ray, by H3_c against `ε`.
  have hpo := not_plusOutput_of_pSh_at ha hb hfT hG hGp hε hmo
  -- Against `∅`, every site ray of the pair is a `−` ray: no link, and two stars.
  obtain ⟨k, p, u, hu⟩ := hmo
  refine not_shadowClassCount_one_of_noLink (noLink_of_sign false fun n q c ℓ t h => ?_)
    occurs_arrowPair_point (occurs_pairUnion_even (RawConstellation.isSome_of_rayRef hu))
    (fun lab h₁ h₂ => ?_) hemp.2
  · rcases rayRef_arrowPair_siteRay h with ⟨-, h⟩ | ⟨-, -, rfl, -⟩ | ⟨j, -, -, hj, -⟩
    · cases c
      · rfl
      · rcases site_of_typed_arrow hfT h with rfl | rfl
        · exact absurd ⟨_, _, _, h⟩ hno
        · exact absurd ⟨_, _, _, h⟩ hpo
    · rfl
    · exact absurd hj (Nat.not_lt_zero _)
  · rw [vertexLabelOf_iff_of_noAlt not_altIn_arrowPair_point lab] at h₁
    subst h₁
    rcases h₂ with ⟨d, -, he⟩ | ⟨-, he⟩
    · cases he
    · injection he with he
      omega

/-- **DT's step 2, over any sort signature: `f` has no `−i` ray** (support; ledger S0.H3c; DT report
l. 179; VDT report l. 121): beside a `+i` ray, a `−i` ray of `f` and the point's ray would both be
partners of it, under two skeleton keys (H3_c (ii), `not_h3c_of_internalLink`).
`not_minusInput_of_pSh` is its instance at the generated types. -/
theorem not_minusInput_of_pSh_at (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed S (arrowLocation κ a b) f) {v : Term signature}
    (hv : IsValue S A v)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0)) :
    ¬ LocalisedStellar.HasSiteRay f false (rootSite 0) := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  rintro ⟨k', p', u', hu'⟩
  obtain ⟨k, p, u, hu⟩ := hplus
  exact not_h3c_of_internalLink hcti false hu hu' LocalisedStellar.rayRef_oneRay_union_zero
    (plainTerm_of_typed_rayRef hfT hu) (plainTerm_of_typed_rayRef hfT hu')
    (isValue_iff_inT_none.mp hv).plainTerm not_isAlternative_pointConsumers_point hemp.1.core.h3c

/-- **DT's step 3, over any sort signature: each star has at most one `+i` ray** (support; ledger
S0.H3c; DT report l. 180; VDT report l. 122): the point's ray would meet two rays of one star
(H3_c (iii)). `input_unique_of_pSh` is its instance at the generated types. -/
theorem input_unique_of_pSh_at (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed S (arrowLocation κ a b) f) {v : Term signature}
    (hv : IsValue S A v)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)))
    {k p p' : Nat} {π π' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) : p = p' := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  have hvp := (isValue_iff_inT_none.mp hv).plainTerm
  exact hemp.1.core.h3c.oneRayPerStar 1 0 (2 * k) p p'
    (partnerC_arrowPair_input hcti hvp h (plainTerm_of_typed_rayRef hfT h)).symm
    (partnerC_arrowPair_input hcti hvp h' (plainTerm_of_typed_rayRef hfT h')).symm

/-- **Each star has at most one `−o` ray, over any sort signature** (support; ledger S0.H3c; DT
report l. 182, "one per alternative"; VDT report l. 124): `ε`'s ray would meet two rays of one star
(H3_c (iii)). `output_unique_of_pSh` is its instance at the generated types. -/
theorem output_unique_of_pSh_at (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed S (arrowLocation κ a b) f) {v : Term signature}
    {G : GuardFamily S} (hG0 : 0 < G.length) (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    {k p p' : Nat} {t t' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay false (rootSite 1) t')) : p = p' := by
  obtain ⟨-, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hg := hGp _ (List.getElem_mem hG0)
  exact hε.1.core.h3c.oneRayPerStar 3 0 (2 * k) p p'
    (partnerC_arrowPair_output hcto h (plainTerm_of_typed_rayRef hfT h) hG0 hg).symm
    (partnerC_arrowPair_output hcto h' (plainTerm_of_typed_rayRef hfT h') hG0 hg).symm

/-- **DT's step 4, over any sort signature with a value `d s` of each sort: `f` has a `−o` ray**
(support; ledger S0.psh; DT report l. 181; VDT report l. 123). Otherwise, for a closed instance `c`
of the guard of a holder `h` of the input (`exists_value_of_inT_at`), `ε` is isolated against
`[−i(c)] ⊎ ε`, its own class, beside the correct saturated diagram `P–h`
(`exists_correctSaturated_pointHolder`): two classes. `hasMinusOutput_of_pSh` is its instance at the
generated types. -/
theorem hasMinusOutput_of_pSh_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hfT : Typed S (arrowLocation κ a b) f) {N : Nat} (hN : f.SupportBelow N)
    {G : GuardFamily S} (hG : G.length = 1)
    (hε : ∀ v, IsValue S A v →
      PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0))
    (hmi : ¬ LocalisedStellar.HasSiteRay f false (rootSite 0))
    (huniq : ∀ {k p p' : Nat} {π π' : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → p = p') :
    LocalisedStellar.HasSiteRay f false (rootSite 1) := by
  have hio := rootSite_zero_ne_one
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  have hG0 : 0 < G.length := by omega
  refine (hasSiteRay_or_not hN false (rootSite 1)).resolve_right fun hno => ?_
  obtain ⟨k, p, π, hp⟩ := hplus
  obtain ⟨Γ, hπA⟩ := inT_input_of_typed_arrow ha hfT hp
  obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT_at hd hπA
  have hvp : PlainTerm v := (isValue_iff_inT_none.mp hv).plainTerm
  -- No `−o` ray in the pair: none in `f`, and the test's are `−i` and `+o`.
  have hnone : ¬ LocalisedStellar.HasSiteRay
      (pairUnion f (pointConsumers (rootSite 0) (rootSite 1) v G)) false (rootSite 1) :=
    not_hasSiteRay_arrowPair hno (fun ⟨_, h⟩ => hio h.symm) (fun ⟨h, _⟩ => by cases h)
  -- `P–h`: the holder's other rays have no partner.
  obtain ⟨δ, hδ, hδv⟩ := exists_correctSaturated_pointHolder (o := rootSite 1) (G := G) hcti hvp
    hp (plainTerm_of_typed_rayRef hfT hp) hαβ fun q hq m r hP => by
      obtain ⟨c, ℓ, t, ht, -⟩ := hP.exists_siteRay
      rw [rayRef_pairUnion_even] at ht
      rcases site_of_typed_arrow hfT ht with rfl | rfl <;> cases c
      · exact hmi ⟨_, _, _, ht⟩
      · exact hq (huniq ht hp)
      · exact hno ⟨_, _, _, ht⟩
      · exact not_partnerC_of_not_hasSiteRay ((rayRef_pairUnion_even f _ k q).trans ht) hnone m r
          hP
  -- `ε`, star `3`, is isolated: its `+o` ray has no `−o` partner.
  refine not_shadowClassCount_one_of_isolated (occurs_arrowPair_consumer hG0)
    (fun q m r hP => ?_) (not_altIn_arrowPair_consumer hG) δ hδ (fun w hw => ?_) (hε v hv).2
  · obtain ⟨c, ℓ, t, ht, -⟩ := hP.exists_siteRay
    rcases rayRef_arrowPair_siteRay ht with ⟨h, -⟩ | ⟨h, -⟩ | ⟨j, -, rfl, -, rfl, rfl⟩
    · omega
    · omega
    · exact not_partnerC_of_not_hasSiteRay ht hnone m r hP
  · rcases hδv w with h | h <;> rw [h] at hw <;> omega

/-- **DT's step 6, over any sort signature with a value `d s` of each sort: every star of `f` holds
a `+i` ray** (support; ledger S0.psh; DT report l. 183, "No other stars. They would be isolated";
VDT report l. 125). A star without one has no ray with a partner against `[−i(c)] ⊎ ∅`: no `±i`
ray, no `+o` ray, and its `−o` rays meet no `+o` ray. So it is isolated, its own class, beside `P–h`
for a holder `h` and a closed instance `c` of its guard (`exists_value_of_inT_at`): two classes.
`input_of_occurs_of_pSh` is its instance at the generated types. -/
theorem input_of_occurs_of_pSh_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hfT : Typed S (arrowLocation κ a b) f)
    (hemp : ∀ v, IsValue S A v → PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S)))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0))
    (hmi : ¬ LocalisedStellar.HasSiteRay f false (rootSite 0))
    (hpo : ¬ LocalisedStellar.HasSiteRay f true (rootSite 1))
    (huniq : ∀ {k p p' : Nat} {π π' : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → p = p')
    {k : Nat} (hk : Occurs f k) :
    ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  refine (starSiteRay_or_not f k true (rootSite 0)).resolve_right fun hno => ?_
  obtain ⟨k', p', π', hp'⟩ := hplus
  have hne : k' ≠ k := fun e => hno ⟨p', π', e ▸ hp'⟩
  obtain ⟨Γ, hπA⟩ := inT_input_of_typed_arrow ha hfT hp'
  obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT_at hd hπA
  have hvp : PlainTerm v := (isValue_iff_inT_none.mp hv).plainTerm
  -- No `+o` ray in the pair: none in `f`, and the test has no consumer.
  have hnone : ¬ LocalisedStellar.HasSiteRay (pairUnion f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S))) true
      (rootSite 1) :=
    not_hasSiteRay_arrowPair hpo (fun ⟨h, _⟩ => by cases h) (fun ⟨_, _, h⟩ => h rfl)
  have hout : ∀ {n q : Nat} {t : Term signature},
      f.rayRef n q = some (LocalisedStellar.siteRay false (rootSite 1) t) → ∀ m r,
        ¬ PartnerC (arrowLocation κ a b) (pairUnion f
          (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily S))) (2 * n) q
          m r :=
    fun h m r => not_partnerC_of_not_hasSiteRay ((rayRef_pairUnion_even f _ _ _).trans h) hnone
      m r
  -- `P–h'`: the holder's other rays have no partner.
  obtain ⟨δ, hδ, hδv⟩ := exists_correctSaturated_pointHolder (o := rootSite 1)
    (G := ([] : GuardFamily S)) hcti hvp hp' (plainTerm_of_typed_rayRef hfT hp') hαβ
    fun q hq m r hP => by
      obtain ⟨c, ℓ, t, ht, -⟩ := hP.exists_siteRay
      rw [rayRef_pairUnion_even] at ht
      rcases site_of_typed_arrow hfT ht with rfl | rfl <;> cases c
      · exact hmi ⟨_, _, _, ht⟩
      · exact hq (huniq ht hp')
      · exact hout ht m r hP
      · exact hpo ⟨_, _, _, ht⟩
  -- Star `2k` is isolated, and no alternative.
  refine not_shadowClassCount_one_of_isolated (occurs_pairUnion_even hk) (fun q m r hP => ?_)
    (fun d' hd' => ?_) δ hδ (fun w hw => ?_) (hemp v hv).2
  · obtain ⟨c, ℓ, t, ht, -⟩ := hP.exists_siteRay
    rw [rayRef_pairUnion_even] at ht
    rcases site_of_typed_arrow hfT ht with rfl | rfl <;> cases c
    · exact hmi ⟨_, _, _, ht⟩
    · exact hno ⟨_, _, ht⟩
    · exact hout ht m r hP
    · exact hpo ⟨_, _, _, ht⟩
  · rcases hd' with ⟨-, hd'⟩ | ⟨h, -⟩
    · rw [show 2 * k / 2 = k by omega] at hd'
      obtain ⟨-, ⟨q, t, hq⟩, -⟩ := hd'
      rcases site_of_typed_arrow hfT hq with rfl | rfl
      · exact hno ⟨q, t, hq⟩
      · exact hpo ⟨k, q, t, hq⟩
    · omega
  · rcases hδv w with h | h <;> rw [h] at hw <;> omega

/-- **DT's step 5, over any sort signature: every star of `f` holds a `−o` ray** (support; ledger
S0.H3c; DT report l. 182, "All −o rays lie in the holders, one per alternative"; VDT report
l. 124). Every star holds a `+i` ray, so with two stars or more each is an alternative of `f`'s
split at the input, and the even split (H3_c (i)) carries a `−o` ray of one star to one of every
other. `output_of_occurs_of_h3c` is its instance at the generated types. -/
theorem output_of_occurs_of_h3c_at (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hH : H3c (arrowLocation κ a b) f T)
    (hin : ∀ k, Occurs f k →
      ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hmo : LocalisedStellar.HasSiteRay f false (rootSite 1)) {k : Nat} (hk : Occurs f k) :
    ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  obtain ⟨k₀, p₀, t₀, h₀⟩ := hmo
  by_cases e : k₀ = k
  · subst e
    exact ⟨p₀, t₀, h₀⟩
  · have hk₀ : Occurs f k₀ := RawConstellation.isSome_of_rayRef h₀
    have halt : ∀ {m m' : Nat}, Occurs f m → Occurs f m' → m' ≠ m →
        IsAlternative (arrowLocation κ a b) f m (rootSite 0) := fun {m m'} hm hm' hne => by
      obtain ⟨p, π, hp⟩ := hin m hm
      obtain ⟨p', π', hp'⟩ := hin m' hm'
      exact ⟨hcti, ⟨p, π, hp⟩, m', hne, ⟨p', π', hp'⟩⟩
    obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hk₀
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨ev, hev⟩ := hH.splitsMember.even k₀ k (rootSite 0) s₀ s (halt hk₀ hk (Ne.symm e))
      (halt hk hk₀ e) hs₀ hs
    rw [rayRef_eq_rayAt hs₀] at h₀
    obtain ⟨j₀, hj₀, -⟩ := exists_of_starRayAt h₀
    obtain ⟨t, ht⟩ := (hev ⟨j₀, false, rootSite 1, t₀, hj₀⟩ false (rootSite 1)).mp ⟨t₀, hj₀⟩
    exact ⟨(ev.forward ⟨j₀, false, rootSite 1, t₀, hj₀⟩).1.val, t,
      by rw [rayRef_eq_rayAt hs, starRayAt_val, ht]⟩

/-- **The input guards of two stars do not unify, over any sort signature** (support; ledger
S0.H3c; DT report l. 173, "pairwise non-unifiable guards"): two stars holding a `+i` ray are
alternatives of `f`'s split at the input, whose guards H3_c (i) asks to be disjoint.
`not_unifiable_inputs_of_h3c` is its instance at the generated types. -/
theorem not_unifiable_inputs_of_h3c_at (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hH : H3c (arrowLocation κ a b) f T) {k k' p p' : Nat}
    {π π' : Term signature} (hne : k ≠ k')
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) :
    ¬ LocalisedStellar.Unifiable π π' := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  exact hH.splitsMember.disjoint k k' (rootSite 0) ⟨hcti, ⟨p, π, h⟩, k', Ne.symm hne, ⟨p', π', h'⟩⟩
    ⟨hcti, ⟨p', π', h'⟩, k, hne, ⟨p, π, h⟩⟩ hne p p' π π' h h'

end Steps

/-! ### DT's steps at the generated types

The base's statements, unchanged: the instances of the steps above at `genSignature`, steps 4 and
6 with its values, `genValue`. -/

section StepsGen

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **Against `ε`, no `+o` ray beside a `−o` ray** (support; ledger S0.H3c; DT report l. 177 and
step 4, l. 181; VDT report ll. 119 and 123): `not_plusOutput_of_pSh_at` at the generated types. -/
theorem not_plusOutput_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {v : Term signature}
    {G : GuardFamily genSignature} (hG : G.length = 1) (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    (hmo : LocalisedStellar.HasSiteRay f false (rootSite 1)) :
    ¬ LocalisedStellar.HasSiteRay f true (rootSite 1) :=
  not_plusOutput_of_pSh_at ha hb hfT hG hGp hε hmo

/-- **DT's step 1: `f` has a `+i` ray** (support; ledger S0.psh; DT report ll. 176–178; VDT report
ll. 118–120): `hasPlusInput_of_pSh_at` at the generated types. -/
theorem hasPlusInput_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {N : Nat} (hN : f.SupportBelow N)
    {v : Term signature} {G : GuardFamily genSignature} (hG : G.length = 1)
    (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily genSignature)))
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G)) :
    LocalisedStellar.HasSiteRay f true (rootSite 0) :=
  hasPlusInput_of_pSh_at ha hb hfT hN hG hGp hemp hε

/-- **DT's step 2: `f` has no `−i` ray** (support; ledger S0.H3c; DT report l. 179; VDT report
l. 121): `not_minusInput_of_pSh_at` at the generated types. -/
theorem not_minusInput_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {v : Term signature}
    (hv : IsValue genSignature A v)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily genSignature)))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0)) :
    ¬ LocalisedStellar.HasSiteRay f false (rootSite 0) :=
  not_minusInput_of_pSh_at ha hb hfT hv hemp hplus

/-- **DT's step 3: each star has at most one `+i` ray** (support; ledger S0.H3c; DT report l. 180;
VDT report l. 122): `input_unique_of_pSh_at` at the generated types. -/
theorem input_unique_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {v : Term signature}
    (hv : IsValue genSignature A v)
    (hemp : PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily genSignature)))
    {k p p' : Nat} {π π' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) : p = p' :=
  input_unique_of_pSh_at ha hb hfT hv hemp h h'

/-- **Each star has at most one `−o` ray** (support; ledger S0.H3c; DT report l. 182, "one per
alternative"; VDT report l. 124): `output_unique_of_pSh_at` at the generated types. -/
theorem output_unique_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {v : Term signature}
    {G : GuardFamily genSignature} (hG0 : 0 < G.length) (hGp : ∀ g ∈ G, PlainTerm g.2)
    (hε : PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    {k p p' : Nat} {t t' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay false (rootSite 1) t')) : p = p' :=
  output_unique_of_pSh_at ha hb hfT hG0 hGp hε h h'

/-- **DT's step 4: `f` has a `−o` ray** (support; ledger S0.psh; DT report l. 181; VDT report
l. 123): `hasMinusOutput_of_pSh_at` with the generated types' values, `genValue`. -/
theorem hasMinusOutput_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f) {N : Nat} (hN : f.SupportBelow N)
    {G : GuardFamily genSignature} (hG : G.length = 1)
    (hε : ∀ v, IsValue genSignature A v →
      PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) v G))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0))
    (hmi : ¬ LocalisedStellar.HasSiteRay f false (rootSite 0))
    (huniq : ∀ {k p p' : Nat} {π π' : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → p = p') :
    LocalisedStellar.HasSiteRay f false (rootSite 1) :=
  hasMinusOutput_of_pSh_at isValue_genValue ha hb hfT hN hG hε hplus hmi huniq

/-- **DT's step 6: every star of `f` holds a `+i` ray** (support; ledger S0.psh; DT report l. 183,
"No other stars. They would be isolated"; VDT report l. 125): `input_of_occurs_of_pSh_at` with the
generated types' values, `genValue`. -/
theorem input_of_occurs_of_pSh (ha : κ a = some A) (hb : κ b = some B)
    (hfT : Typed genSignature (arrowLocation κ a b) f)
    (hemp : ∀ v, IsValue genSignature A v → PSh (arrowLocation κ a b) f
      (pointConsumers (rootSite 0) (rootSite 1) v ([] : GuardFamily genSignature)))
    (hplus : LocalisedStellar.HasSiteRay f true (rootSite 0))
    (hmi : ¬ LocalisedStellar.HasSiteRay f false (rootSite 0))
    (hpo : ¬ LocalisedStellar.HasSiteRay f true (rootSite 1))
    (huniq : ∀ {k p p' : Nat} {π π' : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → p = p')
    {k : Nat} (hk : Occurs f k) :
    ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) :=
  input_of_occurs_of_pSh_at isValue_genValue ha hb hfT hemp hplus hmi hpo huniq hk

/-- **DT's step 5: every star of `f` holds a `−o` ray** (support; ledger S0.H3c; DT report l. 182,
"All −o rays lie in the holders, one per alternative"; VDT report l. 124):
`output_of_occurs_of_h3c_at` at the generated types. -/
theorem output_of_occurs_of_h3c (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hH : H3c (arrowLocation κ a b) f T)
    (hin : ∀ k, Occurs f k →
      ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hmo : LocalisedStellar.HasSiteRay f false (rootSite 1)) {k : Nat} (hk : Occurs f k) :
    ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) :=
  output_of_occurs_of_h3c_at ha hb hH hin hmo hk

/-- **The input guards of two stars do not unify** (support; ledger S0.H3c; DT report l. 173,
"pairwise non-unifiable guards"): `not_unifiable_inputs_of_h3c_at` at the generated types. -/
theorem not_unifiable_inputs_of_h3c (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hH : H3c (arrowLocation κ a b) f T) {k k' p p' : Nat}
    {π π' : Term signature} (hne : k ≠ k')
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) :
    ¬ LocalisedStellar.Unifiable π π' :=
  not_unifiable_inputs_of_h3c_at ha hb hH hne h h'

end StepsGen

/-! ## J1, D1-a: the members of `⊢ A^⊥, B` -/

section Members

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The verdicts of the two test families give the shape, over any sort signature with a value
`d s` of each sort** (generated; ledger G1.rel, given S0.*; DT report §1.4, ll. 175–183, steps 1–6;
VDT report claim 2, ll. 117–125; the review of #494, item 1): a constellation that passes every
point/empty test `[−i(c)] ⊎ ∅` and every point/discard test `[−i(c)] ⊎ ε` (`pointEmptyTestsAt`,
`pointDiscardTestsAt`) is R_c-shaped at the arrows' placement. One passed test, at the closed value
`d A`, puts it in the members' universe (`PSh`'s pair universe), and DT's steps, which read no other
verdict, give the shape of a single-leaf arrow (`ArrowShape`): a `+i` ray (step 1), no `−i` ray
(step 2), one `+i` ray per star (step 3), a `−o` ray and no `+o` ray (step 4), one `−o` ray per
star, in every star (step 5), and every star a holder (step 6). Its splits are well-shaped (H3_c
(i)), so the guards of two stars do not unify, and `rcShaped_of_arrowShape` gives the shape
`RcShaped`. No choice. `rcShaped_of_pointTests` is its instance at the generated types. -/
theorem rcShaped_of_pointTests_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B)
    (hempT : ∀ T, pointEmptyTestsAt S A T → PSh (arrowLocation κ a b) f T)
    (hdisT : ∀ T, pointDiscardTestsAt S A T → PSh (arrowLocation κ a b) f T) :
    RcShaped κ (arrowPlacement a b) f := by
  have hemp := fun v (hv : IsValue S A v) => hempT _ ⟨v, hv, rfl⟩
  have hε := fun v (hv : IsValue S A v) => hdisT _ ⟨v, hv, rfl⟩
  have hv₀ := hd A
  have hfU : UniverseOne (arrowLocation κ a b) f := (hemp _ hv₀).1.core.member
  have hfT := hfU.1
  obtain ⟨N, hN⟩ := hfU.2
  let G : GuardFamily S := [((fun _ => none : SortCtx S), X)]
  have hG : G.length = 1 := rfl
  have hGp : ∀ g ∈ G, PlainTerm g.2 := by
    intro g hg
    rw [List.mem_singleton] at hg
    rw [hg]
    exact plainTerm_X
  have huniq : ∀ {k p p' : Nat} {π π' : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → p = p' :=
    fun h h' => input_unique_of_pSh_at ha hb hfT hv₀ (hemp _ hv₀) h h'
  have hplus := hasPlusInput_of_pSh_at ha hb hfT hN hG hGp (hemp _ hv₀) (hε _ hv₀)
  have hmi := not_minusInput_of_pSh_at ha hb hfT hv₀ (hemp _ hv₀) hplus
  have hmo := hasMinusOutput_of_pSh_at hd ha hb hfT hN hG hε hplus hmi huniq
  have hpo := not_plusOutput_of_pSh_at ha hb hfT hG hGp (hε _ hv₀) hmo
  have hin := fun k (hk : Occurs f k) =>
    input_of_occurs_of_pSh_at hd ha hb hfT hemp hplus hmi hpo huniq hk
  have hH := (hemp _ hv₀).1.core.h3c
  have hshape : ArrowShape (rootSite 0) (rootSite 1) f :=
    { sign := fun {k p c ℓ u} h => by
        rcases site_of_typed_arrow hfT h with rfl | rfl <;> cases c
        · exact absurd ⟨_, _, _, h⟩ hmi
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd ⟨_, _, _, h⟩ hpo
      input := hin
      output := fun k hk => output_of_occurs_of_h3c_at ha hb hH hin hmo hk
      uniq := fun {k p p' c ℓ u u'} h h' => by
        rcases site_of_typed_arrow hfT h with rfl | rfl <;> cases c
        · exact absurd ⟨_, _, _, h⟩ hmi
        · exact huniq h h'
        · exact output_unique_of_pSh_at ha hb hfT (by omega) hGp (hε _ hv₀) h h'
        · exact absurd ⟨_, _, _, h⟩ hpo }
  obtain ⟨k₀, p₀, π₀, h₀⟩ := hplus
  exact rcShaped_of_arrowShape ha hb hshape hfT hfU.2 ⟨k₀, RawConstellation.isSome_of_rayRef h₀⟩
    fun hne h h' => not_unifiable_inputs_of_h3c_at ha hb hH hne h h'

/-- **Every member of `⊢ A^⊥, B` is R_c-shaped, over any sort signature with a value of each sort**
(generated; ledger G1.rel, given S0.*; DT report §1.4, ll. 175–183, steps 1–6; VDT report claim 2,
ll. 117–125): a member passes the two test families, which are tests of the sequent
(`placedTestsC_of_pointEmptyTests_at`, `placedTestsC_of_pointDiscardTests_at`), and their verdicts
give the shape (`rcShaped_of_pointTests_at`), by DT's steps. No choice. `rcShaped_of_arrowSequent`
is its instance at the generated types. -/
theorem rcShaped_of_arrowSequent_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) : RcShaped κ (arrowPlacement a b) f :=
  rcShaped_of_pointTests_at hd ha hb
    (fun _ hT => hmem.2 _ (placedTestsC_of_pointEmptyTests_at hd ha hb hT))
    fun _ hT => hmem.2 _ (placedTestsC_of_pointDiscardTests_at hd ha hb hT)

variable (S) in
/-- **J1, DT's D1-a, over any sort signature with a value `d s` of each sort** (generated; ledger
G1.rel, given S0.*; DT report §1.4, ll. 168–191; VDT report claim 2, ll. 113–135; DT/GC record
7236434619 §1; IK report §1.3, ll. 221–222: "D1-a uses closed points against ∅ and ε"):
`arrowMembersRcShaped` with `S` for `genSignature`, the statement `CaseTyped.Naturals.Targets`
names `arrowMembersRcShapedAt S`. Every member of `⊢ A^⊥, B` is R_c-shaped
(`rcShaped_of_arrowSequent_at`), so IC6 on R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt_at`)
makes it exhaustive: DT's step 7, an uncovered closed value against `∅`.
`arrowMembersRcShaped_holds` is its instance at the generated types. -/
theorem arrowMembersRcShaped_at (hd : ∀ s, IsValue S s (d s)) :
    ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base),
      κ a = some A → κ b = some B → ∀ f, arrowSequent κ a b f →
        RcShaped κ (arrowPlacement a b) f ∧
          ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f := by
  intro κ a b A B ha hb f hmem
  have hrc := rcShaped_of_arrowSequent_at hd ha hb hmem
  exact ⟨hrc, (arrowSequent_iff_exhaustiveAt_at hd ha hb hrc).mp hmem⟩

/-- **The members of `⊢ A^⊥, B` are exactly its exhaustive R_c-shaped arrows, over any sort
signature with a value of each sort** (generated; ledger G1.rel, given S0.*; DT report l. 173, D1-a
as an iff; DT report l. 42, "and conversely"): D1-a (`arrowMembersRcShaped_at`) with IC6 on
R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt_at`), at every `κ`, for every constellation, on
the nose. `arrowSequent_iff_rcShaped_exhaustiveAt` is its instance at the generated types. -/
theorem arrowSequent_iff_rcShaped_exhaustiveAt_at (hd : ∀ s, IsValue S s (d s))
    (ha : κ a = some A) (hb : κ b = some B) :
    arrowSequent κ a b f ↔ RcShaped κ (arrowPlacement a b) f ∧
      ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f :=
  ⟨arrowMembersRcShaped_at S hd κ a b A B ha hb f,
    fun h => (arrowSequent_iff_exhaustiveAt_at hd ha hb h.1).mpr h.2⟩

end Members

/-! ### D1-a at the generated types

The base's statements, unchanged, among them the target's proof `arrowMembersRcShaped_holds`: the
instances of the general forms above with the generated types' values, `genValue`. -/

section MembersGen

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **The verdicts of the two test families give the shape** (generated; ledger G1.rel, given S0.*;
DT report §1.4, ll. 175–183, steps 1–6; VDT report claim 2, ll. 117–125; the review of #494,
item 1): a constellation that passes every point/empty test `[−i(c)] ⊎ ∅` and every point/discard
test `[−i(c)] ⊎ ε` (`pointEmptyTests`, `pointDiscardTests`) is R_c-shaped at the arrows'
placement: `rcShaped_of_pointTests_at` with the generated types' values, `genValue`, the families
being `pointEmptyTestsAt` and `pointDiscardTestsAt` at the generated types. No choice. -/
theorem rcShaped_of_pointTests (ha : κ a = some A) (hb : κ b = some B)
    (hempT : ∀ T, pointEmptyTests A T → PSh (arrowLocation κ a b) f T)
    (hdisT : ∀ T, pointDiscardTests A T → PSh (arrowLocation κ a b) f T) :
    RcShaped κ (arrowPlacement a b) f :=
  rcShaped_of_pointTests_at isValue_genValue ha hb hempT hdisT

/-- **Every member of `⊢ A^⊥, B` is R_c-shaped** (generated; ledger G1.rel, given S0.*; DT report
§1.4, ll. 175–183, steps 1–6; VDT report claim 2, ll. 117–125): `rcShaped_of_arrowSequent_at` with
the generated types' values. No choice. -/
theorem rcShaped_of_arrowSequent (ha : κ a = some A) (hb : κ b = some B)
    (hmem : arrowSequent κ a b f) : RcShaped κ (arrowPlacement a b) f :=
  rcShaped_of_arrowSequent_at isValue_genValue ha hb hmem

/-- **J1, DT's D1-a, proved** (generated; ledger G1.rel, given S0.*; DT report §1.4, ll. 168–191;
VDT report claim 2, ll. 113–135; DT/GC record 7236434619 §1): `arrowMembersRcShaped`, which is
`arrowMembersRcShaped_at` at the generated types, with their values `genValue`. Every member of
`⊢ A^⊥, B` is R_c-shaped (`rcShaped_of_arrowSequent`), so IC6 on R_c-shaped arrows
(`arrowSequent_iff_exhaustiveAt`) makes it exhaustive: DT's step 7, an uncovered closed value
against `∅`. -/
theorem arrowMembersRcShaped_holds : arrowMembersRcShaped :=
  arrowMembersRcShaped_at genSignature isValue_genValue

/-- **The members of `⊢ A^⊥, B` are exactly its exhaustive R_c-shaped arrows** (generated; ledger
G1.rel, given S0.*; DT report l. 173, D1-a as an iff; DT report l. 42, "and conversely"): D1-a
(`arrowMembersRcShaped_holds`) with IC6 on R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`), at
generated types and every `κ`, for every constellation, on the nose:
`arrowSequent_iff_rcShaped_exhaustiveAt_at` with their values. -/
theorem arrowSequent_iff_rcShaped_exhaustiveAt (ha : κ a = some A) (hb : κ b = some B) :
    arrowSequent κ a b f ↔ RcShaped κ (arrowPlacement a b) f ∧
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f :=
  arrowSequent_iff_rcShaped_exhaustiveAt_at isValue_genValue ha hb

end MembersGen

/-! ## The criterion with two test families

The review of #494 (item 1): "Extract an explicitly named finite two-family testing criterion
(point/empty and point/discard for all closed inputs) … prove sufficiency against the full
placed-test family, not just necessity. … the coverage half should explicitly use the
uncovered-point obstruction … without claiming test minimality." -/

section Criterion

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **The uncovered-point obstruction: the point/empty tests give coverage** (support; ledger
S0.psh; DT report l. 184, step 7: "An uncovered closed c against ∅ gives 0 classes"; VDT report
l. 126): an R_c-shaped arrow that passes every point/empty test `[−i(c)] ⊎ ∅` is exhaustive at its
input. A closed value `c` that no guard covers unifies with no guard, so against `[−i(c)] ⊎ ∅`
there is no class (`not_shadowClassCount_one_arrowPair`), the obstruction that IC6's (⇒) reads
from membership; here it is read from the family alone. A guard that unifies with a closed value
`c` has `c` among its instances (`instanceSet_of_unifiable`). By contradiction, so with choice. -/
theorem exhaustiveAt_of_pointEmptyTests (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hempT : ∀ T, pointEmptyTests A T → PSh (arrowLocation κ a b) f T) :
    ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f := by
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  have hshape := arrowShape_of_rcShaped ha hb hf
  have hfT : Typed genSignature (arrowLocation κ a b) f := hf.typed
  obtain ⟨k₀, hk₀⟩ := exists_occurs_of_rcShaped hf
  have hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      PlainTerm π := fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  intro v hv
  apply Classical.byContradiction
  intro hnot
  refine not_shadowClassCount_one_arrowPair rootSite_zero_ne_one hcti hshape
    (isValue_iff_inT_none.mp hv).plainTerm hπ hk₀ (fun k p π hp hu => hnot ?_)
    (hempT _ ⟨v, hv, rfl⟩).2
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
  obtain ⟨Γ, hΓ⟩ := hfT k s hs
  rw [rayRef_eq_rayAt hs] at hp
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt hp
  have hπA : InT genSignature Γ A π :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hj ▸ hΓ j)
  exact ⟨k, s, Γ, j, π, hs, hΓ, hj, instanceSet_of_unifiable isValue_genValue hπA hv hu⟩

/-- **The criterion with two test families** (generated; ledger G1.rel, given S0.*; DT report §1.4,
l. 175, (⇒) "uses only [−i(c)]⊎∅ and [−i(c)]⊎ε with c closed"; VDT report claim 2, ll. 117–126,
and l. 135: "Every constellation surviving the 2|V_A| necessity tests also passed all of S_fin";
the review of #494, item 1): a constellation is a member of `⊢ A^⊥, B` iff it passes the
point/empty test `[−i(c)] ⊎ ∅` and the point/discard test `[−i(c)] ⊎ ε` at every closed input `c`
(`pointEmptyTests`, `pointDiscardTests`).
- *Necessity*: both families are tests of the sequent (`placedTestsC_of_pointEmptyTests`,
  `placedTestsC_of_pointDiscardTests`).
- *Sufficiency, against the full placed-test family* `placedTestsC κ (arrowPlacement a b)`, which
  membership asks: the shape from DT's steps, which read only these verdicts
  (`rcShaped_of_pointTests`); coverage from the uncovered-point obstruction against `[−i(c)] ⊎ ∅`
  (`exhaustiveAt_of_pointEmptyTests`); and then every placed test is passed, by IC6 on R_c-shaped
  arrows (`arrowSequent_iff_exhaustiveAt`, its (⇐): the skeleton is a tree, one shadow, and
  grounding gives a correct diagram).

The statement is for every constellation, in particular every one in the members' universe: one
passed test puts a constellation there, so the universe need not be assumed. No minimality is
claimed: that no smaller family of tests suffices is not stated. Choice enters through the
coverage half and IC6. -/
theorem arrowSequent_iff_pointTests (ha : κ a = some A) (hb : κ b = some B) :
    arrowSequent κ a b f ↔
      (∀ T, pointEmptyTests A T → PSh (arrowLocation κ a b) f T) ∧
        ∀ T, pointDiscardTests A T → PSh (arrowLocation κ a b) f T := by
  refine ⟨fun hmem => ⟨fun T hT => hmem.2 T (placedTestsC_of_pointEmptyTests ha hb hT),
    fun T hT => hmem.2 T (placedTestsC_of_pointDiscardTests ha hb hT)⟩, fun ⟨hemp, hdis⟩ => ?_⟩
  have hrc := rcShaped_of_pointTests ha hb hemp hdis
  exact (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr
    (exhaustiveAt_of_pointEmptyTests ha hb hrc hemp)

end Criterion

/-! ## The member classes and the total maps `V_A → Real⁺(B)`

DT's Corollary D1-c for members (DT report §1.5, ll. 221–223), as the review of #495 asks: D1-a
with `CaseTyped.Realisation`'s clauses for total maps. -/

section MemberClasses

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **The `≃_c`-classes of the members of `⊢ A^⊥, B` correspond to the total maps
`V_A → Real⁺(B)`** (generated; ledger G1.rel, given S0.*; DT report §1.5, ll. 221–223,
Corollary D1-c: "Member classes correspond to total maps V_A → Real⁺(B), realised by ground splits
with t_c chosen so that ⟦t_c⟧ = φ(c)"; §0, l. 46; DT/GC record 7236434619 §1, "Member classes are
the total maps from V_A to the realisable instance sets of B, which can be fewer than all nonempty
subsets"; the review of #495), between generated types, at `{i : A, o : B}`. The map `f ↦ R_f`,
on the members of `⊢ A^⊥, B`:
1. sends each to a total map `V_A → Real⁺(B)`, given by its graph (`RealPlusPartialMap`, defined
   at every closed value of `A`): a member is an exhaustive R_c-shaped arrow (D1-a,
   `arrowMembersRcShaped_holds`), whose relation is such a map (`realPlusPartialMap_arrowRel`),
   total since it is exhaustive (`exhaustiveAt_iff_arrowRel`);
2. reaches every total map with a member: `candidateClasses_correspond`'s clause for total maps
   gives an exhaustive non-empty R_c-shaped candidate, a ground split, which is a member by IC6 on
   R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`);
3. identifies two members exactly when they are `≃_c` (D1-b, `equivC_iff_arrowRel`), members
   being non-empty R_c-shaped arrows.

So it induces a bijection from the `≃_c`-classes of the members onto the total maps
`V_A → Real⁺(B)`. This is not K3's classification, which is of the deterministic classes, by
functions: K3 (`equivC_caseArrow_iff_arrowSequent_functional`) finds the classes of `M_c^gen(A, B)`,
the members `≃_c` to a case-defined arrow, among these as the members whose relation is functional,
a total function `V_A → V_B`; here every member class, the non-deterministic ones included, is
classified by a total map whose values are realisable instance sets, which are not all the nonempty
sets of closed values (`Fixtures.fixtureAntiDiagonal`). No equivalence on the quotient is built,
and the correspondence is not a category (the review of #495): total relations with realisable
fibres need not be closed under relational composition. Choice enters through D1-a's exhaustiveness
(IC6), D1-b and the realisation. -/
theorem memberClasses_correspond (ha : κ a = some A) (hb : κ b = some B) :
    (∀ f, arrowSequent κ a b f →
      RealPlusPartialMap genSignature A B
          (ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) ∧
        ∀ c, IsValue genSignature A c →
          ∃ d, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c d) ∧
    (∀ R, RealPlusPartialMap genSignature A B R → (∀ c, IsValue genSignature A c → ∃ d, R c d) →
      ∃ f, arrowSequent κ a b f ∧
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          R x y) ∧
    (∀ f g, arrowSequent κ a b f → arrowSequent κ a b g →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)) := by
  refine ⟨fun f hmem => ?_, fun R hR htot => ?_, fun f g hf hg => ?_⟩
  · obtain ⟨hrc, hexh⟩ := arrowMembersRcShaped_holds κ a b A B ha hb f hmem
    exact ⟨realPlusPartialMap_arrowRel ha hb hrc,
      (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hrc)).mp hexh⟩
  · obtain ⟨f, hrc, -, hexh, hfR⟩ := (candidateClasses_correspond ha hb).2.2.2.2 R hR htot
    exact ⟨f, (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr hexh, hfR⟩
  · have hfs := rcShaped_of_arrowSequent ha hb hf
    have hgs := rcShaped_of_arrowSequent ha hb hg
    exact equivC_iff_arrowRel SortOracle.gen ha hb hfs hgs (exists_occurs_of_rcShaped hfs)
      (exists_occurs_of_rcShaped hgs)

end MemberClasses

/-! ## The K3 analogue for every member, over a sort signature

Over any sort signature `S`: that the sequent's tests are interface tests reads no datum of `S`;
that `≃_c` to a member is a member reads one passed test, at a closed value, so a value `d s` of
each sort; and the four K3 statements read #492's forms over a signature
(`equivC_caseArrow_iff_member_at`, `equivC_caseArrow_iff_member_copyLaw_at`), with D1-a over a
signature for their shape hypotheses. The statements at the generated types follow, as
instances. -/

section K3At

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {u : CaseSort S.Base → Bool} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f g : RawConstellation signature}

/-- **The sequent's tests are interface tests at `{i : A, o : B}`, over any sort signature**
(support; ledger S0.interface; B17, B18): a test of `⊢ A^⊥, B` is `P ⊎ (Q ⊎ ∅)`, with `P` a test at
`{i : A}` and `Q` one at `{o : B}` (`placedTestsC`). The union is typed at the arrows' location,
with finite support, and has no internal link: `P`'s site rays are at `i` and `Q`'s at `o`, and
neither has a link of its own. No datum of the signature is read. `testUniverse_of_placedTestsC` is
its instance at the generated types. -/
theorem testUniverse_of_placedTestsC_at (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hT : placedTestsC κ (arrowPlacement a b) T) :
    TestUniverse (arrowLocation κ a b) T := by
  obtain ⟨P, R, hP, ⟨Q, E, hQ, hE, rfl⟩, rfl⟩ := hT
  subst hE
  have hPU : TestUniverse (Location.single (rootSite 0) A) P := by
    have h := hP.1
    rwa [(formulaLocation_literal ha (0, [])).1] at h
  have hQU : TestUniverse (Location.single (rootSite 1) B) Q := by
    have h := hQ.1
    rwa [(formulaLocation_literal hb (1, [])).2] at h
  obtain ⟨⟨hPT, NP, hNP⟩, hPl⟩ := hPU
  obtain ⟨⟨hQT, NQ, hNQ⟩, hQl⟩ := hQU
  have hsupp : (P.disjointUnion (Q.disjointUnion (emptyConstellation signature))).SupportBelow
      (2 * NP + 4 * NQ + 2) := by
    intro n hn
    rcases occurs_pairUnion_cases hn with ⟨h2, h⟩ | ⟨h2, h⟩
    · have := hNP _ h
      omega
    · rcases occurs_pairUnion_cases h with ⟨h2', h'⟩ | ⟨-, h'⟩
      · have := hNQ _ h'
        omega
      · cases h'
  refine ⟨⟨typed_pairUnion (hPT.arrow_input ha hb)
      (typed_pairUnion (hQT.arrow_output ha hb) typed_empty), _, hsupp⟩, ?_⟩
  -- No internal link: by the sites of the two factors, and their own lack of links.
  intro k p j q x y hx hy hd
  obtain ⟨c, ℓ, t, u, rfl, rfl, ht, hu, -⟩ := hd
  have hside : ∀ {n r : Nat} {c' : Bool} {w : Term signature},
      (P.disjointUnion (Q.disjointUnion (emptyConstellation signature))).rayRef n r =
        some (LocalisedStellar.siteRay c' ℓ w) →
      (ℓ = rootSite 0 ∧ P.rayRef (n / 2) r = some (LocalisedStellar.siteRay c' ℓ w)) ∨
        (ℓ = rootSite 1 ∧ Q.rayRef (n / 2 / 2) r = some (LocalisedStellar.siteRay c' ℓ w)) := by
    intro n r c' w h
    rw [rayRef_pairUnion] at h
    split at h
    · exact .inl ⟨(siteRay_of_typed_single hPT h).1, h⟩
    · rw [rayRef_pairUnion] at h
      split at h
      · exact .inr ⟨(siteRay_of_typed_single hQT h).1, h⟩
      · cases h
  rcases hside hx with ⟨hℓ, hx'⟩ | ⟨hℓ, hx'⟩ <;> rcases hside hy with ⟨hℓ', hy'⟩ | ⟨hℓ', hy'⟩
  · subst hℓ
    exact hPl _ _ _ _ _ _ hx' hy' ⟨c, rootSite 0, t, u, rfl, rfl, ht, hu,
      .inl ⟨A, rfl, single_sortAt_self _ _⟩⟩
  · exact rootSite_zero_ne_one (hℓ.symm.trans hℓ')
  · exact rootSite_zero_ne_one (hℓ'.symm.trans hℓ)
  · subst hℓ
    exact hQl _ _ _ _ _ _ hx' hy' ⟨c, rootSite 1, t, u, rfl, rfl, ht, hu,
      .inl ⟨B, rfl, single_sortAt_self _ _⟩⟩

/-- **`≃_c` to a member is a member, over any sort signature with a value `d s` of each sort**
(support; ledger S0.interface): the sequent's tests are interface tests at the arrows' location
(`testUniverse_of_placedTestsC_at`), so `≃_c` keeps their verdicts, and a constellation that passes
one, `[−i(c)] ⊎ ∅` at the closed value `c = d A`, lies in the members' universe.
`arrowSequent_of_equivC` is its instance at the generated types. -/
theorem arrowSequent_of_equivC_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hg : arrowSequent κ a b g) (h : EquivC (arrowLocation κ a b) f g) :
    arrowSequent κ a b f := by
  have htests := arrowSequentTests_holds S κ a b A B (fun b => ⟨d (.base b), hd _⟩) ha hb
  have hQ : coPoints B (rootSite 1) (emptyConstellation signature) :=
    (coPoints_iff_testsOf_basis _).mpr ⟨testUniverse_empty, fun _ ⟨w, hw, hM⟩ => by
      rw [hM]
      exact psh_point_empty (isValue_iff_inT_none.mp hw)⟩
  have hT₀ := (htests ((point (rootSite 0) (d A)).disjointUnion
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)))).mpr
      ⟨_, _, caseType_of_basisPoints ⟨d A, hd A, rfl⟩, hQ, rfl⟩
  have hpass : ∀ T, placedTestsC κ (arrowPlacement a b) T → PSh (arrowLocation κ a b) f T :=
    fun T hT => (h T (testUniverse_of_placedTestsC_at ha hb hT)).mpr (hg.2 T hT)
  exact ⟨(hpass _ hT₀).1.core.member, hpass⟩

/-- **The K3 analogue, relationally, for every member, over any sort signature with a sort oracle,
a value `d s` of each sort and an exact singleton-sort classifier** (generated; ledger G1.D4, given
S0.*; DT report §1.10, ll. 330–331: "M_c^gen(A,B) = (members satisfying the copy law)/≃_c"; VIK
report l. 138, "the K3 analogue … None uses the size of a sort"): a member of `⊢ A^⊥, B` is `≃_c` to
a case-defined arrow iff every fibre of its relation has at most one element.
`equivC_caseArrow_iff_member_at` asks the member to be R_c-shaped and non-empty; D1-a over a
signature gives both (`rcShaped_of_arrowSequent_at`, `exists_occurs_of_rcShaped`).
`equivC_caseArrow_iff_functional_of_arrowSequent` is its instance at the generated types. -/
theorem equivC_caseArrow_iff_functional_of_arrowSequent_at (O : SortOracle S)
    (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  have hrc := rcShaped_of_arrowSequent_at hd ha hb hmem
  rw [equivC_caseArrow_iff_member_at O hd hu ha hb hrc (exists_occurs_of_rcShaped hrc)]
  exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩

/-- **The K3 analogue, with the copy law, for every member, over any sort signature with a sort
oracle, a code of the sorts, a value `d s` of each sort and an exact singleton-sort classifier**
(generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10, ll. 330–331;
DT/GC record 7236434619 §1, "So M_c^gen(A, B) = {members satisfying the copy law} / ≃_c"): with
principal unifiers, a member of `⊢ A^⊥, B` is `≃_c` to a case-defined arrow iff it satisfies the
copy law (`⅋` form, every execution). `equivC_caseArrow_iff_member_copyLaw_at`, with D1-a over a
signature for its shape hypotheses. `equivC_caseArrow_iff_copyLaw_of_arrowSequent` is its instance
at the generated types. -/
theorem equivC_caseArrow_iff_copyLaw_of_arrowSequent_at (hMGU : HMGU) (O : SortOracle S)
    (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true)
    (ha : κ a = some A) (hb : κ b = some B) (hmem : arrowSequent κ a b f)
    {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂ := by
  have hrc := rcShaped_of_arrowSequent_at hd ha hb hmem
  rw [equivC_caseArrow_iff_member_copyLaw_at hMGU O K hd hu ha hb hrc
    (exists_occurs_of_rcShaped hrc) hρ₀i hρ₀o hρ₁i hρ₁o]
  exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩

/-- **The K3 analogue, relationally, for every constellation, over any sort signature with a sort
oracle, a value `d s` of each sort and an exact singleton-sort classifier** (generated; ledger
G1.D4, given S0.*; DT report §1.10, ll. 330–331): a constellation is `≃_c` to a case-defined arrow
iff it is a member of `⊢ A^⊥, B` whose relation's fibres have at most one element. `≃_c` to a
case-defined arrow makes a member (`arrowSequent_of_equivC_at`), so no hypothesis on the
constellation is needed. `equivC_caseArrow_iff_arrowSequent_functional` is its instance at the
generated types. -/
theorem equivC_caseArrow_iff_arrowSequent_functional_at (O : SortOracle S)
    (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true) (ha : κ a = some A)
    (hb : κ b = some B) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' →
            y = y' := by
  constructor
  · intro h
    obtain ⟨g, hg, hfg⟩ := h
    have hmem := arrowSequent_of_equivC_at hd ha hb hg.2 hfg
    exact ⟨hmem, (equivC_caseArrow_iff_functional_of_arrowSequent_at O hd hu ha hb hmem).mp
      ⟨g, hg, hfg⟩⟩
  · rintro ⟨hmem, hfun⟩
    exact (equivC_caseArrow_iff_functional_of_arrowSequent_at O hd hu ha hb hmem).mpr hfun

/-- **The K3 analogue, with the copy law, for every constellation, over any sort signature with a
sort oracle, a code of the sorts, a value `d s` of each sort and an exact singleton-sort
classifier** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10,
ll. 330–331; DT/GC record 7236434619 §1): with principal unifiers, a constellation is `≃_c` to a
case-defined arrow iff it is a member of `⊢ A^⊥, B` satisfying the copy law (`⅋` form, every
execution), with no shape hypothesis. `equivC_caseArrow_iff_arrowSequent_copyLaw` is its instance at
the generated types. -/
theorem equivC_caseArrow_iff_arrowSequent_copyLaw_at (hMGU : HMGU) (O : SortOracle S)
    (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, OneValueSort S τ ↔ u τ = true)
    (ha : κ a = some A) (hb : κ b = some B) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂ := by
  constructor
  · intro h
    obtain ⟨g, hg, hfg⟩ := h
    have hmem := arrowSequent_of_equivC_at hd ha hb hg.2 hfg
    exact ⟨hmem, (equivC_caseArrow_iff_copyLaw_of_arrowSequent_at hMGU O K hd hu ha hb hmem hρ₀i
      hρ₀o hρ₁i hρ₁o).mp ⟨g, hg, hfg⟩⟩
  · rintro ⟨hmem, hcopy⟩
    exact (equivC_caseArrow_iff_copyLaw_of_arrowSequent_at hMGU O K hd hu ha hb hmem hρ₀i hρ₀o
      hρ₁i hρ₁o).mpr hcopy

end K3At

/-! ### The K3 analogue for every member, at the generated types

The base's statements, unchanged: the instances of the general forms above, with the generated
types' oracle `SortOracle.gen`, the code of their sorts `SortCode.gen`, their values `genValue` and
their exact classifier `unitLike` (`oneValueSort_iff_unitLike`), where the general form takes
them. -/

section K3

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **The sequent's tests are interface tests at `{i : A, o : B}`** (support; ledger S0.interface;
B17, B18): a test of `⊢ A^⊥, B` is `P ⊎ (Q ⊎ ∅)`, with `P` a test at `{i : A}` and `Q` one at
`{o : B}` (`placedTestsC`). `testUniverse_of_placedTestsC_at` at the generated types. -/
theorem testUniverse_of_placedTestsC (ha : κ a = some A) (hb : κ b = some B)
    {T : RawConstellation signature} (hT : placedTestsC κ (arrowPlacement a b) T) :
    TestUniverse (arrowLocation κ a b) T :=
  testUniverse_of_placedTestsC_at ha hb hT

/-- **`≃_c` to a member is a member** (support; ledger S0.interface): the sequent's tests are
interface tests at the arrows' location (`testUniverse_of_placedTestsC`), so `≃_c` keeps their
verdicts, and a constellation that passes one, `[−i(c)] ⊎ ∅`, lies in the members' universe.
`arrowSequent_of_equivC_at` at the generated types, with their values `genValue`. -/
theorem arrowSequent_of_equivC (ha : κ a = some A) (hb : κ b = some B)
    (hg : arrowSequent κ a b g) (h : EquivC (arrowLocation κ a b) f g) :
    arrowSequent κ a b f :=
  arrowSequent_of_equivC_at isValue_genValue ha hb hg h

/-- **The K3 analogue, relationally, for every member** (generated; ledger G1.D4, given S0.*; DT
report §1.10, ll. 330–331: "M_c^gen(A,B) = (members satisfying the copy law)/≃_c"): a member of
`⊢ A^⊥, B` is `≃_c` to an arrow of `M_c^gen` iff every fibre of its relation has at most one
element. #492's `equivC_caseArrow_iff_member` asks the member to be R_c-shaped and non-empty; D1-a
gives both (`arrowMembersRcShaped_holds`, `exists_occurs_of_rcShaped`).
`equivC_caseArrow_iff_functional_of_arrowSequent_at` at the generated types. -/
theorem equivC_caseArrow_iff_functional_of_arrowSequent (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' :=
  equivC_caseArrow_iff_functional_of_arrowSequent_at SortOracle.gen isValue_genValue
    oneValueSort_iff_unitLike ha hb hmem

/-- **The K3 analogue, with the copy law, for every member** (generated; ledger G1.D4, given S0.*,
S1.syntax, S1.wire and L.hMGU; DT report §1.10, ll. 330–331; DT/GC record 7236434619 §1, "So
M_c^gen(A, B) = {members satisfying the copy law} / ≃_c"): with principal unifiers, a member of
`⊢ A^⊥, B` is `≃_c` to an arrow of `M_c^gen` iff it satisfies the copy law (`⅋` form, every
execution). #492's `equivC_caseArrow_iff_member_copyLaw`, with D1-a for its shape hypotheses.
`equivC_caseArrow_iff_copyLaw_of_arrowSequent_at` at the generated types. -/
theorem equivC_caseArrow_iff_copyLaw_of_arrowSequent (hMGU : HMGU) (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b f) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂ :=
  equivC_caseArrow_iff_copyLaw_of_arrowSequent_at hMGU SortOracle.gen SortCode.gen isValue_genValue
    oneValueSort_iff_unitLike ha hb hmem hρ₀i hρ₀o hρ₁i hρ₁o

/-- **The K3 analogue, relationally, for every constellation** (generated; ledger G1.D4, given
S0.*; DT report §1.10, ll. 330–331): a constellation is `≃_c` to an arrow of `M_c^gen` iff it is a
member of `⊢ A^⊥, B` whose relation's fibres have at most one element. `≃_c` to an arrow of
`M_c^gen` makes a member (`arrowSequent_of_equivC`), so no hypothesis on the constellation is
needed: the `≃_c`-classes of `M_c^gen(A, B)` are those of the members whose relation is
functional. `equivC_caseArrow_iff_arrowSequent_functional_at` at the generated types. -/
theorem equivC_caseArrow_iff_arrowSequent_functional (ha : κ a = some A) (hb : κ b = some B) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' →
            y = y' :=
  equivC_caseArrow_iff_arrowSequent_functional_at SortOracle.gen isValue_genValue
    oneValueSort_iff_unitLike ha hb

/-- **The K3 analogue, with the copy law, for every constellation** (generated; ledger G1.D4,
given S0.*, S1.syntax, S1.wire and L.hMGU; DT report §1.10, ll. 330–331; DT/GC record 7236434619
§1): with principal unifiers, a constellation is `≃_c` to an arrow of `M_c^gen` iff it is a member
of `⊢ A^⊥, B` satisfying the copy law (`⅋` form, every execution). So `M_c^gen(A, B)` is, up to
`≃_c`, the set of members satisfying the copy law, DT's K3 analogue, with no shape hypothesis.
`equivC_caseArrow_iff_arrowSequent_copyLaw_at` at the generated types. -/
theorem equivC_caseArrow_iff_arrowSequent_copyLaw (hMGU : HMGU) (ha : κ a = some A)
    (hb : κ b = some B) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ g, CaseArrow κ a b g ∧ EquivC (arrowLocation κ a b) f g) ↔
      arrowSequent κ a b f ∧
        ∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          EquivC ((Location.single (rootSite 0) A).union
            ((Location.single (leafSite 3 .left) B).union
              (Location.single (leafSite 3 .right) B))) E₁ E₂ :=
  equivC_caseArrow_iff_arrowSequent_copyLaw_at hMGU SortOracle.gen SortCode.gen isValue_genValue
    oneValueSort_iff_unitLike ha hb hρ₀i hρ₀o hρ₁i hρ₁o

end K3

end TranscendentalSyntax.MLL.CaseTyped
