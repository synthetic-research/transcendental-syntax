import Experiments.CaseTyped.Empty.TrilemmaProofs
import Experiments.CaseTyped.ContextProbe

/-!
# R_c⁰: the trilemma at every located arrow out of `0` that passes a test, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves `trilemmaPassingArrows` of
`CaseTyped.Empty.Targets`, VET's proposition, in the third step of the review of #577's proof order
(§4, item 3: "Prove `trilemmaAtEmpty`, then VET's passing-arrow version and the two-blank
counterexample. These settle a real Question III/IV constraint and should remain independent of any
chosen resolution"). It is a proofs module, apart from the specification, which was committed before
it.

**What it proves.** *VET's proposition* (`trilemmaPassingArrows_holds`): for every inhabited `B`,
every member `e` of `⊢ 0^⊥, B`, every relocations of a composite and constellations `Eid`, `Ea` and
`Eb`, if `Eid ≃_c e`, `Ea ≃_c Eb` and GC's closure principle holds, with the pole unchanged, at
`(e, id_B)` for `Eid` and at `(e, const_a)` and `(e, const_b)` for `Ea` and `Eb`, then `e` fails
every interface test at `⊢ 0^⊥, B`. By VET's hand proof (VET report §1.1 (c), ll. 121–131): if `e`
passes `T`, the identity's cut union, `e` relocated against `K ⊎ id_B ⊎ T`, passes too, and
1. *case 1, a `−` ray at the output beside another ray there*: H3_c fails in every cut union with
   R00's wire `K` (`not_h3c_of_minus`). A `−` ray meets `K`'s `+(2)(x)` and the member's own `+`
   ray, two skeleton keys (H3_c (ii)); two `−` rays both meet `K`'s, in one star (H3_c (iii)) or in
   two, whose keys differ unless one is an alternative, which then holds a `+` ray;
2. *case 2, no `−` ray at the output*: no ray at the cut site has a partner
   (`not_partnerC_cutSite`), so each star of `e` is alone a correct saturated diagram of the cut
   union, while `K`'s component carries one of two or three vertices, `K–id_B`, or `K–id_B–τ`
   through a `+` ray of the test, kept to one per star by H3_c (iii) (`exists_wireDiagram`): two
   classes, unless `e` has no star (`noStar_of_noMinus`); and `e = ∅` meets the trilemma at `∅`
   (`trilemmaAtEmpty_holds`);
3. *case 3, one `−` ray, in a star `σ`, and no other ray at the output*: two more stars would be
   two classes (`not_pSh_of_two_singles`); with one more star, or none, the closure principle at
   the two constants tells them apart (`constants_apart`), at `[+(1)(inl ⋆)]` or at
   `[+(1)(inl ⋆)] ⊎ []`. Against `const_a` the forced tree `σ–K–const_a–[+(1)(inl ⋆)]` is a
   correct saturated diagram of four vertices (`exists_chainDiagram`) beside the isolated star's;
   against `const_b` saturation carries every diagram that meets the tree to the link of
   `−(1)(inr ⋆)` with `+(1)(inl ⋆)`, which has no solution (`not_chainVertex`), so the isolated
   star's diagram is the one class and the union passes.
Only the composites' verdicts against interface tests are used, so it holds for every execution.

**Source contract.** The target's, in `CaseTyped.Empty.Targets`: VET's record
(issuecomment-7238094827), ll. 42–51; VET's report, §1.1 (c), ll. 115–137, the proposition, its hand
proof in three cases and its notes; ET's record (issuecomment-7237443079), l. 70. The supplied items
read: S1's sort `0` with Z2, through the member's typing at `zeroLocation`; S1's syntax, the
constants `CoproductContexts.constArrow`; R00's wire (S1.wire), in `closureTest`; the relocations of
a composite (`CompositeRelocations`). The base's F3 (`CaseTyped.TreeComponents`:
`shadowEquiv_of_isolated`, `LinkDiagram.linkable_of_hasPartner`, `LinkDiagram.partnerC_endPort`,
`not_not_exists_vertexLabelOf`'s argument), the diagrams of one, two and three links
(`LinkDiagram.ofLink` and `LinkDiagram.ofPath`, `CaseTyped.Diagrams`; `LinkDiagram.ofChain3`,
`CaseTyped.ContextProbe`), their correctness (`LinkDiagram.correct_of_solves`,
`LinkDiagram.edgeHolds_iff_payloads`, `CaseTyped.Grounding`) and the argument of
`Fixtures.fixtureBlankPair_holds` (`CaseTyped.Examples`).

**What fails, and what does not follow** (the review of #584). What fails is the conjunction: a
located arrow `e` out of `0` that passes a test; the identity law up to `≃_c`, with
`const_a ∘ e ≃_c const_b ∘ e`; and GC's closure principle (B2) at `(e, id_B)`, `(e, const_a)` and
`(e, const_b)`, each at the ordinary wired cut `K ⊎ g ⊎ T` (`closureTest`), with the pole `P_sh`
unchanged. The composites are any constellations, so changing the composition alone, with these
premises kept, cannot repair it. Nothing else follows: not that interaction under the unchanged pole
cannot host an empty type, since #584 has the empty type and its RA arrow `∅` under the unchanged
pole; nor that admitting empty fibres needs a change of the pole or of the composition. Restricting
(B2)'s domain, or changing the observational equality, the tested cut or its wiring, the pole or the
arrow carrier, are alternatives. No no-go theorem is claimed, for empty fibres, for all stellar
regimes or for all located arrows.

**What is not claimed.** The two blank stars (`blankPairMeetsAll`) are not proved here. No
resolution among A, B and C: the trilemma is a constraint, not a choice; neither
Resolution B's pole, nor GC's `Ex_sl`, nor GC's dead constellation is defined or used. No congruence
claim, no closure of any gate, and nothing about identity types beyond the target's own wording. Not
the review of #577's step 4 (`concealedIsSelected`, `absorption`, `zeroCategory`,
`zeroStrictInitial`, `emptyFibrePullbacks`).

**Choices made here.**
- *VET's cases, as the definitions read them.* Case 1 is "a `−` ray at the output and another ray
  there", VET's two conditions in one; case 3 is the rest that has a `−` ray. VET's (∗) is used at
  the test that `e` passes, and (∗∗) at two consumer tests.
- *Case 2 at the test that `e` passes*, not at `T = ∅` as VET's: `K`'s component always carries a
  correct saturated diagram there, so no class count of `e ⊎ ∅` is read.
- *Case 3's tests*: `[+(1)(inl ⋆)]`, VET's `T′ = [+q(a)]`, beside one more star;
  `[+(1)(inl ⋆)] ⊎ []` beside none. In both the union with `const_b` passes with one class and the
  union with `const_a` fails with two; with `[+(1)(inl ⋆)]` alone and no other star, the union with
  `const_a` would pass, and its one class would need the forced tree's uniqueness.
- *The private helper copies*: `rayRef_of_relocate'` and `rootSite_ne'`, of
  `CaseTyped.Empty.TrilemmaProofs`' private `rayRef_of_relocate` (itself a copy of
  `CaseTyped.EmptyTypeCalibration`'s `exists_rayRef_of_relocate`) and `rootSite_ne`.
- *The cut union, named* (`closureUnion`): the relocated member beside `closureTest` at a one-star
  `g = [+(0)(x), −(1)(v)]`; `Fixtures.idArrow` and `CoproductContexts.constArrow v` are such stars
  by definition.

**Choice.** No `Classical.choice` in `rays_of_typed_zero`, `not_pSh_of_vertexCount_lt`,
`not_pSh_of_two_singles`, `not_not_exists_skelOf`, `closureLocation_isCaseTyped`,
`single_correctSaturated_of_noPartner`, `typed_of_rays` and `plain_star_isolated`. The others use it
through `SiteRelocation.relocate`, whose colour renaming uses it, as every statement with a
relocated constellation does; four proofs use it besides, through `omega` on goals that are
conjunctions or disjunctions (`partnerC_chain`, `h3c_chain`, `exists_chainDiagram` and
`trilemmaPassingArrows_holds`). The case splits are on equalities of numbers (`Nat.decEq`), or
prove `False`.

**Ledger** (plan §4). Scope: empty. Generated, proved: `trilemmaPassingArrows_holds` (G2.trilemma,
given S0.*, S1.syntax, S1.wire and S2.zero), so the target `trilemmaPassingArrows` is proved.
Support, proved: `relocate_rays_of_typed_zero`, `rayRef_closureUnion_member`, `rayRef_closureUnion`,
`occurs_closureUnion`, `siteRay_closureUnion`, `closureUnion_fixedRays`, `closureUnion` and
`siteRay_chain` (S1.wire); `not_altIn_wire`, `not_not_exists_skelOf`, `plus_of_altIn_member`,
`not_h3c_of_minus_plus`, `not_h3c_of_minus`, `not_partnerC_cutSite`, `not_hasPartner_member`,
`plain_star_isolated`, `partnerC_chain`, `not_altIn_chain` and `h3c_chain` (S0.H3c);
`closureLocation_isCaseTyped` (S0.interface); `rays_of_typed_zero`, `typed_of_rays`,
`typed_relocate_zero`, `typed_closureTest` and `supportBelow_closureTest` (S0.universe);
`not_pSh_of_vertexCount_lt`, `not_pSh_of_two_singles`, `single_correctSaturated_of_noPartner`,
`exists_wireDiagram`, `noStar_of_noMinus`, `exists_chainDiagram`, `not_chainVertex` and
`constants_apart` (S0.psh). The private helpers have no rows. Supplied here: nothing.

**Imports.** `CaseTyped.Empty.TrilemmaProofs` (`trilemmaAtEmpty_holds`, `closureLocation_sortAt`,
`closureLocation_sites`), and through it `CaseTyped.Empty.HomSetProofs` (`noTest_of_uninhabited`,
`not_sortInhabited_base`, `inhabited_iff_sortInhabited`) and the base: `CaseTyped.TreeComponents`
(F3), `CaseTyped.CoPoints` (`familyConsumers` and the consumer beside a blank star's lemmas),
`CaseTyped.InternalCompleteness` (`hasPartner_of_linkable`, `LinkDiagram.fin_three_cases`),
`CaseTyped.CopyLawExecutions` (`wire_negAtom_rayRef`, `relocate_rayRef_siteRay`, `inT_X`),
`CaseTyped.HubChains` (`twoRayStar` and its rays), `CaseTyped.Exactness` (`inlTerm_ne_inrTerm`);
`CaseTyped.ContextProbe`, for `LinkDiagram.ofChain3`, the diagram of three links in a row, which it
declares. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The rays of a constellation at `⊢ 0^⊥, C`, and of the cut unions -/

section Rays

/-- **A ray of a relocated constellation is a relocated ray** (copy of
`CaseTyped.EmptyTypeCalibration`'s `exists_rayRef_of_relocate`, private in
`CaseTyped.Empty.TrilemmaProofs` too). -/
private theorem rayRef_of_relocate' (ρ : SiteRelocation) {Φ : RawConstellation signature}
    {j p : Nat} {x : Term signature} (h : (ρ.relocate Φ).rayRef j p = some x) :
    ∃ y, Φ.rayRef j p = some y ∧ x = ρ.ray y := by
  change (Φ.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

/-- **The rays of a constellation typed at `⊢ 0^⊥, C`** (support; ledger S0.universe): a site ray
at the output `(1, [])` with a plain payload, or a plain pad. Under Z2 no payload is in `T_0`, so
no ray sits at the input. No choice. -/
theorem rays_of_typed_zero {C : ZeroSort} {Φ : RawConstellation signature}
    (h : Typed emptyBaseSignature (zeroLocation zero C) Φ) {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) :
    (∃ b t, x = LocalisedStellar.siteRay b (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  obtain ⟨Γ, hΓ⟩ := h.rayTyped hx
  rcases hΓ with ⟨b, ℓ, t, rfl, hs, hsort⟩ | hpad
  · rcases arrowLocation_sites.mp hs with rfl | rfl
    · exfalso
      rcases hsort with ⟨τ, hτ, hin⟩ | ⟨hn, -⟩
      · rw [arrowLocation_sortAt_input] at hτ
        cases hτ
        exact not_sortInhabited_base () (sortInhabited_of_inTWith (fun _ _ hv => hv.2) hin)
      · rw [arrowLocation_sortAt_input] at hn
        cases hn
    · refine .inl ⟨b, t, rfl, ?_⟩
      rcases hsort with ⟨τ, -, hin⟩ | ⟨-, hr⟩
      · exact hin.plainTerm
      · exact hr.1
  · exact .inr hpad.1

variable {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of a member out of `0`, relocated as the composite's first factor** (support; ledger
S1.wire): a site ray at the cut site `(2, [])`, the relocation of one at `(1, [])`, or a plain pad.
No choice beyond the relocation's. -/
theorem relocate_rays_of_typed_zero (hρ : CompositeRelocations ρ₀ ρ₁) {B : ZeroSort}
    {e : RawConstellation signature} (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    {k p : Nat} {y : Term signature} (h : (ρ₀.relocate e).rayRef k p = some y) :
    (∃ b t, y = LocalisedStellar.siteRay b (rootSite 2) t ∧ PlainTerm t ∧
        e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t)) ∨
      (PlainTerm y ∧ e.rayRef k p = some y) := by
  obtain ⟨x, hx, rfl⟩ := rayRef_of_relocate' ρ₀ h
  rcases rays_of_typed_zero he hx with ⟨b, t, rfl, ht⟩ | hp
  · refine .inl ⟨b, t, ?_, ht, hx⟩
    rw [LocalisedStellar.relocate_siteRay, hρ.2.1]
  · exact .inr ⟨by rw [ρ₀.ray_plain hp]; exact hp, by rw [ρ₀.ray_plain hp]; exact hx⟩

/-- **A site ray of a member out of `0` at its output, relocated** (support; ledger S1.wire): at
the cut site `(2, [])`, in the union with the cut's test at an even index. No choice beyond the
relocation's. -/
theorem rayRef_closureUnion_member (hρ : CompositeRelocations ρ₀ ρ₁)
    {e g T : RawConstellation signature} {k p : Nat} {b : Bool} {t : Term signature}
    (h : e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t)) :
    (pairUnion (ρ₀.relocate e) (closureTest ρ₁ g T)).rayRef (2 * k) p =
      some (LocalisedStellar.siteRay b (rootSite 2) t) := by
  rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * k / 2 = k by omega,
    relocate_rayRef_siteRay ρ₀ h, hρ.2.1]

/-- **The rays of a cut union `M ⊎ (K ⊎ g ⊎ T)`, for a one-star `g = [+(0)(x), −(1)(v)]`**
(support; ledger S1.wire): the member's at even indices; R00's wire `K = [+(2)(x), −(3)(x)]` at `1`;
`g`, relocated so that its input is `(3, [])`, at `5`; and the test's star `j` at `4j + 3`. No
choice beyond the relocation's. -/
theorem rayRef_closureUnion (hρ : CompositeRelocations ρ₀ ρ₁) {M T : RawConstellation signature}
    {v : Term signature} {m p : Nat} {y : Term signature}
    (h : (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef m p =
      some y) :
    (m % 2 = 0 ∧ M.rayRef (m / 2) p = some y) ∨
      (m = 1 ∧ ((p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ y = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (m = 5 ∧ ((p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 3) X) ∨
        (p = 1 ∧ y = LocalisedStellar.siteRay false (rootSite 1) v))) ∨
      (m % 4 = 3 ∧ T.rayRef (m / 4) p = some y) := by
  rw [rayRef_pairUnion] at h
  split at h
  · rename_i hm
    exact .inl ⟨hm, h⟩
  · rename_i hm
    unfold closureTest at h
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion] at h
    split at h
    · rename_i hm2
      split at h
      · rename_i hm4
        obtain ⟨hj, hp⟩ := wire_negAtom_rayRef 1 (2, []) (3, []) h
        exact .inr (.inl ⟨by omega, hp⟩)
      · rename_i hm4
        obtain ⟨x, hx, rfl⟩ := rayRef_of_relocate' ρ₁ h
        obtain ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := twoRayStar_rayRef hx
        · refine .inr (.inr (.inl ⟨by omega, .inl ⟨rfl, ?_⟩⟩))
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
        · refine .inr (.inr (.inl ⟨by omega, .inr ⟨rfl, ?_⟩⟩))
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]
    · rename_i hm2
      refine .inr (.inr (.inr ⟨by omega, ?_⟩))
      rw [show m / 4 = m / 2 / 2 by omega]
      exact h

/-- **The stars of a cut union `M ⊎ (K ⊎ g ⊎ T)`** (support; ledger S1.wire): the member's at even
indices, `K` at `1`, `g` at `5`, the test's at `4j + 3`. No choice beyond the relocation's. -/
theorem occurs_closureUnion {M T : RawConstellation signature} {v : Term signature} {m : Nat}
    (h : Occurs (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) m) :
    (m % 2 = 0 ∧ Occurs M (m / 2)) ∨ m = 1 ∨ m = 5 ∨ (m % 4 = 3 ∧ Occurs T (m / 4)) := by
  unfold Occurs pairUnion RawConstellation.disjointUnion at h
  split at h
  · rename_i hm
    exact .inl ⟨hm, h⟩
  · rename_i hm
    unfold closureTest RawConstellation.disjointUnion at h
    split at h
    · rename_i hm2
      split at h
      · rename_i hm4
        have := wire_negAtom_isSome 1 (2, []) (3, []) h
        exact .inr (.inl (by omega))
      · rename_i hm4
        rw [relocate_isSome] at h
        have := twoRayStar_isSome h
        exact .inr (.inr (.inl (by omega)))
    · rename_i hm2
      refine .inr (.inr (.inr ⟨by omega, ?_⟩))
      show (T (m / 4)).isSome = true
      rw [show m / 4 = m / 2 / 2 by omega]
      exact h

/-- **Distinct roots are distinct sites** (copy of `CaseTyped.Empty.TrilemmaProofs`' private
`rootSite_ne`). -/
private theorem rootSite_ne' {m m' : Nat} (h : m ≠ m') : rootSite m ≠ rootSite m' := fun e => by
  unfold rootSite at e
  injection e with e
  injection e with e
  exact h e

/-- **The site rays of a cut union of a member out of `0`, by site** (support; ledger S1.wire): at
the cut site `(2, [])`, the member's relocated outputs and `K`'s `+(2)(x)`; at `(3, [])`, `K`'s
`−(3)(x)` and `g`'s input `+(3)(x)`; at the output `(1, [])`, `g`'s `−(1)(v)` and the test's rays.
No other site carries a ray. No choice beyond the relocation's. -/
theorem siteRay_closureUnion (hρ : CompositeRelocations ρ₀ ρ₁) {B C : ZeroSort}
    {e T : RawConstellation signature} (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {v : Term signature} {m p : Nat}
    {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef m p =
        some (LocalisedStellar.siteRay b ℓ t)) :
    (ℓ = rootSite 2 ∧ ((m % 2 = 0 ∧
        e.rayRef (m / 2) p = some (LocalisedStellar.siteRay b (rootSite 1) t)) ∨
        (m = 1 ∧ p = 0 ∧ b = true ∧ t = X))) ∨
      (ℓ = rootSite 3 ∧ ((m = 1 ∧ p = 1 ∧ b = false ∧ t = X) ∨
        (m = 5 ∧ p = 0 ∧ b = true ∧ t = X))) ∨
      (ℓ = rootSite 1 ∧ ((m = 5 ∧ p = 1 ∧ b = false ∧ t = v) ∨
        (m % 4 = 3 ∧ T.rayRef (m / 4) p = some (LocalisedStellar.siteRay b (rootSite 1) t)))) := by
  rcases rayRef_closureUnion hρ h with ⟨hm, hM⟩ | ⟨rfl, ⟨rfl, hy⟩ | ⟨rfl, hy⟩⟩ |
      ⟨rfl, ⟨rfl, hy⟩ | ⟨rfl, hy⟩⟩ | ⟨hm, hT'⟩
  · rcases relocate_rays_of_typed_zero hρ he hM with ⟨b', t', hy, -, he'⟩ | ⟨hp, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact .inl ⟨rfl, .inl ⟨hm, he'⟩⟩
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inl ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inl ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inr ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · rcases rays_of_typed_zero hT hT' with ⟨b', t', hy, -⟩ | hp
    · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact .inr (.inr ⟨rfl, .inr ⟨hm, hT'⟩⟩)
    · exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **`K` is no alternative of the cut's test** (support; ledger S0.H3c): of the test's stars, `K`
alone holds a `+` ray at the cut site `(2, [])`; `g`'s are at `(3, [])` and the test's at the
output. No choice beyond the relocation's. -/
theorem not_altIn_wire (hρ : CompositeRelocations ρ₀ ρ₁) {C : ZeroSort}
    {L : Location emptyBaseSignature}
    {M T : RawConstellation signature} (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
    {v : Term signature} (d : StableSite) :
    ¬ AltIn L M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 d := by
  rintro (⟨h0, -⟩ | ⟨-, -, ⟨p, t, hp⟩, k', hk', ⟨p', t', hp'⟩⟩)
  · exact absurd h0 (by decide)
  · have lift : ∀ {n q u}, (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T).rayRef
        n q = some (LocalisedStellar.siteRay true d u) →
        (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef
          (2 * n + 1) q = some (LocalisedStellar.siteRay true d u) := fun {n q u} h => by
      rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
      exact h
    have hd : d = rootSite 2 := by
      rcases rayRef_closureUnion hρ (lift hp) with ⟨h, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨h, -⟩ | ⟨h, -⟩
      · omega
      · exact (LocalisedStellar.siteRay_inj he).2.1
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · omega
      · omega
    subst hd
    rcases rayRef_closureUnion hρ (lift hp') with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨-, hT'⟩
    · omega
    · exact hk' (by omega)
    · exact rootSite_ne' (by decide) (LocalisedStellar.siteRay_inj he).2.1
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rcases rays_of_typed_zero hT hT' with ⟨b', t'', he, -⟩ | hpl
      · exact rootSite_ne' (by decide) (LocalisedStellar.siteRay_inj he).2.1
      · exact LocalisedStellar.siteRay_not_plain hpl

end Rays

/-! ## Two ways a pair has more than one shadow class -/

section TwoClasses

variable {S : SortSignature} {L : Location S} {M T : RawConstellation signature}

/-- **Two correct saturated diagrams with different numbers of vertices: the pair fails** (support;
ledger S0.psh): a shadow isomorphism is a bijection of vertices, and one shadow class would relate
the two diagrams. No choice. -/
theorem not_pSh_of_vertexCount_lt {δ ε : PairDiagram L M T} (hδ : δ.CorrectSaturated)
    (hε : ε.CorrectSaturated) (hlt : δ.graph.vertexCount < ε.graph.vertexCount) :
    ¬ PSh L M T := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i, hi⟩ := hcov δ hδ
  obtain ⟨j, hj⟩ := hcov ε hε
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij
  obtain ⟨iso⟩ := hj.trans hi.symm
  have hle := fin_le_of_injective iso.vertex.forward fun x y h => by
    rw [← iso.vertex.leftInv x, h, iso.vertex.leftInv]
  omega

/-- **Two stars, each no alternative and alone a correct saturated diagram: the pair fails**
(support; ledger S0.psh; `Fixtures.fixtureBlankPair_holds`' argument, for any two such stars): a
shadow isomorphism keeps a star that is no alternative, so the two one-star diagrams are in two
shadow classes. No choice. -/
theorem not_pSh_of_two_singles {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (h₁ : Occurs (pairUnion M T) k₁)
    (h₂ : Occurs (pairUnion M T) k₂)
    (hs₁ : (LinkDiagram.single (pairUnion M T) (DualC L) k₁ h₁).CorrectSaturated)
    (hs₂ : (LinkDiagram.single (pairUnion M T) (DualC L) k₂ h₂).CorrectSaturated)
    (hl₁ : VertexLabelOf L M T k₁ (.star k₁)) (hl₂ : VertexLabelOf L M T k₂ (.star k₂)) :
    ¬ PSh L M T := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i₁, ⟨e₁⟩⟩ := hcov _ hs₁
  obtain ⟨i₂, ⟨e₂⟩⟩ := hcov _ hs₂
  have hi : i₂ = i₁ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
  subst hi
  have a := (e₁.vertexLabel ⟨0, Nat.one_pos⟩ (.star k₁)).mp hl₁
  have b := (e₂.vertexLabel ⟨0, Nat.one_pos⟩ (.star k₂)).mp hl₂
  have hw : e₂.vertex.forward ⟨0, Nat.one_pos⟩ = e₁.vertex.forward ⟨0, Nat.one_pos⟩ := by
    rw [← e₁.vertex.rightInv (e₂.vertex.forward _)]
    exact congrArg e₁.vertex.forward
      (Fin.ext (Nat.lt_one_iff.mp (e₁.vertex.backward (e₂.vertex.forward ⟨0, Nat.one_pos⟩)).isLt))
  rw [hw] at b
  rcases a with ⟨_, _, ha⟩ | ⟨_, ha⟩
  · cases ha
  · rcases b with ⟨_, _, hb⟩ | ⟨_, hb⟩
    · cases hb
    · have h12 : VertexLabel.star k₁ = .star k₂ := ha.trans hb.symm
      injection h12 with h
      exact hne h

/-- **A site ray has a skeleton key, up to double negation** (support; ledger S0.H3c): its bundle
if its star is an alternative, the ray itself otherwise; whether it is one is not decided, but the
negation of both refutes itself. No choice. -/
theorem not_not_exists_skelOf {m p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef m p = some (LocalisedStellar.siteRay b ℓ t)) :
    ¬¬ ∃ K, SkelOf L M T m p K := fun hn =>
  hn ⟨.ray m p, .inr ⟨fun ⟨d, hd⟩ => hn ⟨.bundle (sideOf m) d ℓ b, .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩⟩,
    rfl⟩⟩

end TwoClasses

/-! ## Case 1: a `−` ray at the output beside another ray there breaks H3_c -/

section CaseOne

variable {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort} {e T : RawConstellation signature}
  {v : Term signature}

/-- **A member star that is an alternative at the cut holds a `+` ray at the output** (support;
ledger S0.H3c): its `+` ray at the split's site is a relocated output. No choice beyond the
relocation's. -/
theorem plus_of_altIn_member (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e) {L : Location emptyBaseSignature}
    {Tt : RawConstellation signature} {k : Nat} {d : StableSite}
    (h : AltIn L (ρ₀.relocate e) Tt (2 * k) d) :
    ∃ p t, e.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 1) t) := by
  rcases h with ⟨-, -, ⟨p, t, hp⟩, -⟩ | ⟨h1, -⟩
  · rw [show 2 * k / 2 = k by omega] at hp
    rcases relocate_rays_of_typed_zero hρ he hp with ⟨b, t', hy, -, he'⟩ | ⟨hpl, -⟩
    · obtain ⟨rfl, -, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact ⟨p, t, he'⟩
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  · omega

/-- **A `−` ray and a `+` ray at the output break H3_c in every cut union** (support; ledger S0.H3c;
VET report §1.1 (c), case 1: "some −c ray of e has two skeleton partners (K's ray and e's own +c
ray)"): relocated, the `−` ray faces `K`'s `+(2)(x)`, whose key is a ray, `K` being no alternative,
and the member's own `+` ray, whose key is a member's; H3_c (ii) would make them one. No choice
beyond the relocation's. -/
theorem not_h3c_of_minus_plus (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {k₁ p₁ k₂ p₂ : Nat}
    {t₁ t₂ : Term signature}
    (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
    (h₂ : e.rayRef k₂ p₂ = some (LocalisedStellar.siteRay true (rootSite 1) t₂)) :
    ¬ H3c (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  intro hH
  have hc : (closureLocation zero B C).IsCaseTyped (rootSite 2) :=
    ⟨B, closureLocation_sites zero B C (by omega), (closureLocation_sortAt zero B C).2.2.1⟩
  have hp₁ : PlainTerm t₁ := by
    rcases rays_of_typed_zero he h₁ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have hp₂ : PlainTerm t₂ := by
    rcases rays_of_typed_zero he h₂ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have r₁ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
    hρ h₁
  have r₂ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
    hρ h₂
  have rK : (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 0 =
        some (LocalisedStellar.siteRay true (rootSite 2) X) := by
    rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    exact wire_negAtom_rayRef_zero 1 (2, []) (3, [])
  have hK : SkelOf (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 0 (.ray 1 0) :=
    .inr ⟨fun ⟨d, hd⟩ => not_altIn_wire hρ hT d hd, rfl⟩
  apply not_not_exists_skelOf (L := closureLocation zero B C) r₁
  rintro ⟨K₀, hK₀⟩
  apply not_not_exists_skelOf (L := closureLocation zero B C) r₂
  rintro ⟨K₂, hK₂⟩
  have hK₂eq := hH.skeleton _ _ _ _ _ _ _ _ _ _ _ hK₀ hK₀
    ⟨_, _, r₁, rK, dualC_of_caseTyped (b := false) hc hp₁ plainTerm_X⟩
    ⟨_, _, r₁, r₂, dualC_of_caseTyped (b := false) hc hp₁ hp₂⟩ hK hK₂
  rcases hK₂ with ⟨d₀, -, b₀, ℓ₀, t₀, -, rfl⟩ | ⟨-, rfl⟩
  · cases hK₂eq
  · injection hK₂eq with h
    omega

/-- **A `−` ray at the output beside another ray there breaks H3_c in every cut union** (support;
ledger S0.H3c; VET report §1.1 (c), case 1: "e has rays of both signs at q, or two −q rays. Then
some −c ray of e has two skeleton partners (K's ray and e's own +c ray), or K's +c(z) has two"):
with a `+` ray, `not_h3c_of_minus_plus`; with a second `−` ray, `K`'s `+(2)(x)` faces both, in one
star (H3_c (iii)) or in two, whose keys are two rays unless one star is an alternative, which then
holds a `+` ray. No choice beyond the relocation's. -/
theorem not_h3c_of_minus (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {k₁ p₁ k₂ p₂ : Nat} {b₂ : Bool}
    {t₁ t₂ : Term signature}
    (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
    (h₂ : e.rayRef k₂ p₂ = some (LocalisedStellar.siteRay b₂ (rootSite 1) t₂))
    (hne : k₁ ≠ k₂ ∨ p₁ ≠ p₂) :
    ¬ H3c (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  cases b₂
  · intro hH
    have hc : (closureLocation zero B C).IsCaseTyped (rootSite 2) :=
      ⟨B, closureLocation_sites zero B C (by omega), (closureLocation_sortAt zero B C).2.2.1⟩
    have hp : ∀ {k p t}, e.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        PlainTerm t := fun {k p t} h => by
      rcases rays_of_typed_zero he h with ⟨b₀, t₀, hy, ht⟩ | hpl
      · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
      · exact absurd hpl LocalisedStellar.siteRay_not_plain
    have r₁ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
      hρ h₁
    have r₂ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
      hρ h₂
    have rK : (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 0 =
          some (LocalisedStellar.siteRay true (rootSite 2) X) := by
      rw [rayRef_pairUnion, ite_eq_right (by omega)]
      unfold closureTest
      rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
      exact wire_negAtom_rayRef_zero 1 (2, []) (3, [])
    have hP₁ : PartnerC (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) 1 0 (2 * k₁) p₁ :=
      ⟨_, _, rK, r₁, dualC_of_caseTyped (b := true) hc plainTerm_X (hp h₁)⟩
    have hP₂ : PartnerC (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) 1 0 (2 * k₂) p₂ :=
      ⟨_, _, rK, r₂, dualC_of_caseTyped (b := true) hc plainTerm_X (hp h₂)⟩
    have hK : SkelOf (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 0 (.ray 1 0) :=
      .inr ⟨fun ⟨d, hd⟩ => not_altIn_wire hρ hT d hd, rfl⟩
    -- A member star that is an alternative holds a `+` ray: the first case.
    have hplus : ∀ {k d}, AltIn (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) (2 * k) d → False :=
      fun {k d} hd => by
      obtain ⟨p, t, hpt⟩ := plus_of_altIn_member hρ he hd
      exact not_h3c_of_minus_plus hρ he hT h₁ hpt hH
    by_cases hk : k₁ = k₂
    · subst hk
      have hq := hH.oneRayPerStar _ _ _ _ _ hP₁ hP₂
      rcases hne with h | h
      · exact h rfl
      · exact h hq
    · apply not_not_exists_skelOf (L := closureLocation zero B C) r₁
      rintro ⟨K₁, hK₁⟩
      apply not_not_exists_skelOf (L := closureLocation zero B C) r₂
      rintro ⟨K₂, hK₂⟩
      have heq := hH.skeleton _ _ _ _ _ _ _ _ _ _ _ hK hK hP₁ hP₂ hK₁ hK₂
      rcases hK₁ with ⟨d, hd, -⟩ | ⟨-, rfl⟩
      · exact hplus hd
      · rcases hK₂ with ⟨d, hd, -⟩ | ⟨-, rfl⟩
        · exact hplus hd
        · injection heq with h
          omega
  · exact not_h3c_of_minus_plus hρ he hT h₁ h₂

end CaseOne

/-! ## The fixed rays of a cut union, and one-star diagrams with no partner -/

section Fixed

variable {ρ₀ ρ₁ : SiteRelocation} {M T : RawConstellation signature} {v : Term signature}

/-- **The rays of `K` and of `g` in a cut union, and the test's** (support; ledger S1.wire): `K`'s
`+(2)(x)` and `−(3)(x)` at `1`, `g`'s `+(3)(x)` and `−(1)(v)` at `5`, and the test's star `j` at
`4j + 3`. No choice beyond the relocation's. -/
theorem closureUnion_fixedRays (hρ : CompositeRelocations ρ₀ ρ₁) :
    (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 0 =
        some (LocalisedStellar.siteRay true (rootSite 2) X) ∧
      (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 1 =
        some (LocalisedStellar.siteRay false (rootSite 3) X) ∧
      (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 5 0 =
        some (LocalisedStellar.siteRay true (rootSite 3) X) ∧
      (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 5 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) v) ∧
      ∀ j p, (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef
        (4 * j + 3) p = T.rayRef j p := by
  refine ⟨?_, ?_, ?_, ?_, fun j p => ?_⟩
  · rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    exact wire_negAtom_rayRef_zero 1 (2, []) (3, [])
  · rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    exact wire_negAtom_rayRef_one 1 (2, []) (3, [])
  · rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    show (ρ₁.relocate (twoRayStar (rootSite 0) X (rootSite 1) v)).rayRef 0 0 = _
    rw [relocate_rayRef_siteRay ρ₁ twoRayStar_rayRef_zero, hρ.2.2.1]
  · rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    show (ρ₁.relocate (twoRayStar (rootSite 0) X (rootSite 1) v)).rayRef 0 1 = _
    rw [relocate_rayRef_siteRay ρ₁ twoRayStar_rayRef_one, hρ.2.2.2]
  · rw [rayRef_pairUnion, ite_eq_right (by omega), show (4 * j + 3) / 2 = 2 * j + 1 by omega]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      show (2 * j + 1) / 2 = j by omega]

/-- **The root sites `1` to `3` of the cut's location are case-typed** (support; ledger
S0.interface). No choice. -/
theorem closureLocation_isCaseTyped (A B C : ZeroSort) :
    (closureLocation A B C).IsCaseTyped (rootSite 1) ∧
      (closureLocation A B C).IsCaseTyped (rootSite 2) ∧
      (closureLocation A B C).IsCaseTyped (rootSite 3) :=
  ⟨⟨C, closureLocation_sites A B C (by omega), (closureLocation_sortAt A B C).2.1⟩,
    ⟨B, closureLocation_sites A B C (by omega), (closureLocation_sortAt A B C).2.2.1⟩,
    ⟨B, closureLocation_sites A B C (by omega), (closureLocation_sortAt A B C).2.2.2⟩⟩

variable {S : SortSignature} {L : Location S}

/-- **A star none of whose rays has a partner is alone a correct saturated diagram** (support;
ledger S0.psh): no link ends at it. No choice. -/
theorem single_correctSaturated_of_noPartner {k : Nat} (hk : Occurs (pairUnion M T) k)
    (h : ∀ p, ¬ HasPartner L (pairUnion M T) k p) :
    (LinkDiagram.single (pairUnion M T) (DualC L) k hk).CorrectSaturated :=
  ⟨LinkDiagram.single_correct k hk, LinkDiagram.single_saturated hk fun d =>
    ⟨fun hs => h d.left.index.val
      ⟨d.target, d.right.index.val, _, _, hs ▸ d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩,
    fun ht => h d.right.index.val
      ⟨d.source, d.left.index.val, _, _, ht ▸ d.right.rayRef_eq, d.left.rayRef_eq, d.link.symm⟩⟩⟩

end Fixed

/-! ## Case 2: no `−` ray at the output -/

section CaseTwo

variable {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort} {e T : RawConstellation signature}
  {v : Term signature}

/-- **With no `−` ray at the output, no ray at the cut site `(2, [])` has a partner** (support;
ledger S0.H3c; VET report §1.1 (c), case 2: "e's stars are isolated in every cut union"): the cut
site carries only the member's relocated `+` rays and `K`'s `+(2)(x)`, all of one sign. No choice
beyond the relocation's. -/
theorem not_partnerC_cutSite (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
    (hno : ∀ k p t, e.rayRef k p ≠ some (LocalisedStellar.siteRay false (rootSite 1) t))
    {m p j q : Nat} {b : Bool} {t : Term signature}
    (hm : (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef m p =
        some (LocalisedStellar.siteRay b (rootSite 2) t)) :
    ¬ PartnerC (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) m p j q := by
  have hminus : ∀ {n r u}, (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef n r =
        some (LocalisedStellar.siteRay false (rootSite 2) u) → False := fun {n r u} h => by
    rcases siteRay_closureUnion hρ he hT h with ⟨-, ⟨-, he'⟩ | ⟨-, -, h, -⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hno _ _ _ he'
    · cases h
    · exact rootSite_ne' (by decide) h
    · exact rootSite_ne' (by decide) h
  rintro ⟨x, y, hx, hy, hd⟩
  rw [hm] at hx
  cases hx
  obtain ⟨u, rfl, -, -, -⟩ := hd.of_siteRay rfl
  cases b
  · exact hminus hm
  · exact hminus hy

/-- **With no `−` ray at the output, the member's stars have no partner in a cut union** (support;
ledger S0.H3c): their rays are relocated `+` rays at `(2, [])` or pads. No choice beyond the
relocation's. -/
theorem not_hasPartner_member (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
    (hno : ∀ k p t, e.rayRef k p ≠ some (LocalisedStellar.siteRay false (rootSite 1) t))
    (k p : Nat) :
    ¬ HasPartner (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) (2 * k) p := by
  rintro ⟨j, q, hP⟩
  obtain ⟨x, y, hx, hy, hd⟩ := hP
  have hx' := hx
  rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * k / 2 = k by omega] at hx'
  rcases relocate_rays_of_typed_zero hρ he hx' with ⟨b, t, rfl, -, -⟩ | ⟨hpl, -⟩
  · exact not_partnerC_cutSite hρ he hT hno hx ⟨_, _, hx, hy, hd⟩
  · obtain ⟨b, ℓ, t, u, rfl, -⟩ := hd
    exact LocalisedStellar.siteRay_not_plain hpl

/-- **`K`'s component carries a correct saturated diagram, `K–id_B` or `K–id_B–τ`** (support;
ledger S0.psh; VET report §1.1 (a), ll. 52–56, at any test): with no `−` ray at the output, `K`'s
`+(2)(x)` has no partner, so `K` and `id_B`, linked at `(3, [])`, form a saturated diagram when the
test has no `+` ray at the output; when it has one, in a star `τ`, `id_B`'s `−(1)(x)` meets it, and
H3_c (iii) keeps `τ` to one such ray. Either way more than one vertex. No choice beyond the
relocation's. -/
theorem exists_wireDiagram (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : TestUniverse (zeroLocation zero B) T)
    (hno : ∀ k p t, e.rayRef k p ≠ some (LocalisedStellar.siteRay false (rootSite 1) t))
    (hH : H3c (closureLocation zero B B) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)) :
    ¬¬ ∃ δ : PairDiagram (closureLocation zero B B) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T),
        δ.CorrectSaturated ∧ 1 < δ.graph.vertexCount := by
  intro hnot
  obtain ⟨rK0, rK1, rg0, rg1, rT⟩ := closureUnion_fixedRays (M := ρ₀.relocate e) (T := T)
    (v := X) hρ
  obtain ⟨hcq, -, hcd⟩ := closureLocation_isCaseTyped zero B B
  have hTt := hT.1.1
  have hK0 : ∀ {j q}, ¬ PartnerC (closureLocation zero B B) (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)) 1 0 j q :=
    not_partnerC_cutSite hρ he hTt hno rK0
  -- The rays of `K` and `g`, by position.
  have hK : ∀ {p x}, (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)).rayRef 1 p = some x →
      p = 0 ∨ p = 1 := fun {p x} h => by
    rcases rayRef_closureUnion hρ h with ⟨h, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact .inl rfl
    · exact .inr rfl
    · omega
    · omega
  have hg : ∀ {p x}, (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)).rayRef 5 p = some x →
      p = 0 ∨ p = 1 := fun {p x} h => by
    rcases rayRef_closureUnion hρ h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨h, -⟩
    · omega
    · omega
    · exact .inl rfl
    · exact .inr rfl
    · omega
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef rK1
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef rg0
  obtain ⟨s₂, hs₂i, hs₂v⟩ := RawConstellation.exists_ray_of_rayRef rg1
  have hl₁ : DualC (closureLocation zero B B) r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact dualC_of_caseTyped (b := false) hcd plainTerm_X plainTerm_X
  -- The partners of `g`'s `−(1)(x)` are the test's `+` rays at the output.
  have hgq : ∀ {j q}, PartnerC (closureLocation zero B B) (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)) 5 1 j q →
      j % 4 = 3 ∧ ∃ u, T.rayRef (j / 4) q = some (LocalisedStellar.siteRay true (rootSite 1) u) :=
    fun {j q} ⟨x, y, hx, hy, hd⟩ => by
      rw [rg1] at hx
      cases hx
      obtain ⟨u, rfl, -, -, -⟩ := hd.of_siteRay rfl
      rcases siteRay_closureUnion hρ he hTt hy with ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, ⟨-, -, h, -⟩ | ⟨hj, hT'⟩⟩
      · exact absurd h (rootSite_ne' (by decide))
      · exact absurd h (rootSite_ne' (by decide))
      · cases h
      · exact ⟨hj, u, hT'⟩
  -- Case (ii): a `+` ray of the test at the output, in the star `j₀`; `K–id_B–τ` is saturated.
  have hcase : ¬ ∃ j₀ p₀ g₀, T.rayRef j₀ p₀ =
      some (LocalisedStellar.siteRay true (rootSite 1) g₀) := by
    rintro ⟨j₀, p₀, g₀, hj₀⟩
    have hg₀ : PlainTerm g₀ := by
      rcases rays_of_typed_zero hTt hj₀ with ⟨b₀, t₀, hy, ht⟩ | hpl
      · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
      · exact absurd hpl LocalisedStellar.siteRay_not_plain
    obtain ⟨r₃, hr₃i, hr₃v⟩ := RawConstellation.exists_ray_of_rayRef ((rT j₀ p₀).trans hj₀)
    have hl₂ : DualC (closureLocation zero B B) s₂.value r₃.value := by
      rw [hs₂v, hr₃v]
      exact dualC_of_caseTyped (b := false) hcq plainTerm_X hg₀
    let δ := LinkDiagram.ofPath r₁ r₂ s₂ r₃ hl₁ hl₂ (by rw [hr₂i, hs₂i]; decide)
    refine hnot ⟨δ, ⟨δ.correct_of_solves
      (ξ := fun w => if w.val = 2 then (fun y => .var y) else fun _ => g₀) fun ed => ?_, ?_⟩,
      (show 1 < 3 by decide)⟩
    · rcases fin_two_eq_zero_or_one ed with rfl | rfl
      · exact (δ.edgeHolds_iff_payloads (e := ⟨0, (by decide : 0 < 2)⟩) hr₁v hr₂v plainTerm_X
          plainTerm_X).mpr rfl
      · exact (δ.edgeHolds_iff_payloads (e := ⟨1, (by decide : 1 < 2)⟩) hs₂v hr₃v plainTerm_X
          hg₀).mpr (Term.subst_var g₀).symm
    · rintro ⟨w, pos⟩ hlk
      obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hlk
      rcases LinkDiagram.fin_three_cases w with rfl | rfl | rfl
      · change PartnerC _ _ 1 pos j q at hP
        obtain ⟨x, -, hx, -⟩ := id hP
        rcases hK hx with rfl | rfl
        · exact (hK0 hP).elim
        · exact ⟨⟨0, (by decide : 0 < 2)⟩, false, rayPort_ext rfl hr₁i⟩
      · change PartnerC _ _ 5 pos j q at hP
        obtain ⟨x, -, hx, -⟩ := id hP
        rcases hg hx with rfl | rfl
        · exact ⟨⟨0, (by decide : 0 < 2)⟩, true, rayPort_ext rfl hr₂i⟩
        · exact ⟨⟨1, (by decide : 1 < 2)⟩, false, rayPort_ext rfl hs₂i⟩
      · change PartnerC _ _ (4 * j₀ + 3) pos j q at hP
        obtain ⟨x, y, hx, hy, hd⟩ := hP
        rw [rT] at hx
        rcases rays_of_typed_zero hTt hx with ⟨b, u, rfl, hu⟩ | hpl
        · obtain ⟨u', rfl, -, -, -⟩ := hd.of_siteRay rfl
          rcases siteRay_closureUnion hρ he hTt hy with ⟨h, -⟩ | ⟨h, -⟩ |
              ⟨-, ⟨rfl, rfl, hb, -⟩ | ⟨-, hT'⟩⟩
          · exact absurd h (rootSite_ne' (by decide))
          · exact absurd h (rootSite_ne' (by decide))
          · have hb' : b = true := by
              cases b
              · cases hb
              · rfl
            subst hb'
            have hq := hH.oneRayPerStar 5 1 (4 * j₀ + 3) p₀ pos
              ⟨_, _, rg1, (rT j₀ p₀).trans hj₀, dualC_of_caseTyped (b := false) hcq plainTerm_X
                hg₀⟩
              ⟨_, _, rg1, (rT j₀ pos).trans hx, dualC_of_caseTyped (b := false) hcq plainTerm_X
                hu⟩
            subst hq
            exact ⟨⟨1, (by decide : 1 < 2)⟩, true, rayPort_ext rfl hr₃i⟩
          · obtain ⟨b', u'', hy', hu''⟩ | hpl := rays_of_typed_zero hTt hT'
            · obtain ⟨rfl, -, rfl⟩ := LocalisedStellar.siteRay_inj hy'
              exact (hT.2 _ _ _ _ _ _ hx hT' (dualC_of_caseTyped
                ⟨B, arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output⟩ hu
                hu'')).elim
            · exact absurd hpl LocalisedStellar.siteRay_not_plain
        · obtain ⟨b, ℓ, t, u, rfl, -⟩ := hd
          exact (LocalisedStellar.siteRay_not_plain hpl).elim
  -- Case (i): no `+` ray of the test at the output; `K–id_B` is saturated.
  let δ := LinkDiagram.ofLink r₁ r₂ hl₁
  refine hnot ⟨δ, ⟨δ.correct_of_solves (ξ := fun _ y => .var y) fun ed =>
      (δ.edgeHolds_iff_payloads (e := ed) hr₁v hr₂v plainTerm_X plainTerm_X).mpr rfl, ?_⟩,
    (show 1 < 2 by decide)⟩
  rintro ⟨w, pos⟩ hlk
  obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hlk
  rcases fin_two_eq_zero_or_one w with rfl | rfl
  · change PartnerC _ _ 1 pos j q at hP
    obtain ⟨x, -, hx, -⟩ := id hP
    rcases hK hx with rfl | rfl
    · exact (hK0 hP).elim
    · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
  · change PartnerC _ _ 5 pos j q at hP
    obtain ⟨x, -, hx, -⟩ := id hP
    rcases hg hx with rfl | rfl
    · exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl hr₂i⟩
    · obtain ⟨-, u, hu⟩ := hgq hP
      exact (hcase ⟨_, _, _, hu⟩).elim

/-- **Case 2: with no `−` ray at the output, a member whose cut union with `id_B` passes a test
has no star** (support; ledger S0.psh; VET report §1.1 (c), case 2: "e's stars are isolated in
every cut union, and give c(e) classes … Then the right side of (∗) always fails"): if the
identity's cut union at `T` passes, each star of `e` is alone a correct saturated diagram there
(`not_hasPartner_member`), one vertex against `K`'s component's diagram of more
(`exists_wireDiagram`): two shadow classes. No choice beyond the relocation's. -/
theorem noStar_of_noMinus (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : TestUniverse (zeroLocation zero B) T)
    (hno : ∀ k p t, e.rayRef k p ≠ some (LocalisedStellar.siteRay false (rootSite 1) t))
    (hcut : PSh (closureLocation zero B B) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)) :
    ∀ k, e k = none := by
  intro k
  cases hk : e k with
  | none => rfl
  | some s =>
      exfalso
      have hocc : Occurs (pairUnion (ρ₀.relocate e)
          (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T)) (2 * k) := by
        show (if 2 * k % 2 = 0 then (ρ₀.relocate e) (2 * k / 2) else
          (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T) (2 * k / 2)).isSome = true
        rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, relocate_isSome, hk]
        rfl
      have hs := single_correctSaturated_of_noPartner hocc
        (not_hasPartner_member hρ he hT.1.1 hno k)
      exact exists_wireDiagram hρ he hT hno hcut.1.core.h3c fun ⟨δ, hδ, hlt⟩ =>
        not_pSh_of_vertexCount_lt hs hδ hlt hcut

end CaseTwo

/-! ## Case 3: one `−` ray at the output, against the two constants -/

/-- **The cut union of GC's closure principle at `(f, [+(0)(x), −(1)(v)])` and the test `T`**
(support; ledger S1.wire): `f`, relocated by `ρ₀`, beside `K ⊎ g ⊎ T` (`closureTest`). -/
noncomputable abbrev closureUnion (ρ₀ ρ₁ : SiteRelocation) (f : RawConstellation signature)
    (v : Term signature) (T : RawConstellation signature) : RawConstellation signature :=
  pairUnion (ρ₀.relocate f) (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)

section Universe

variable {S : SortSignature} {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort}
  {e T : RawConstellation signature}

/-- **A constellation is typed when its rays are, under one context** (support; ledger
S0.universe). No choice. -/
theorem typed_of_rays {L : Location S} {Φ : RawConstellation signature} (Γ : SortCtx S)
    (h : ∀ k p x, Φ.rayRef k p = some x → RayTyped S L Γ x) : Typed S L Φ :=
  fun k s hk => ⟨Γ, fun i => h k i.val (s.2 i) (IndexedRay.rayRef_eq ⟨s.1, s.2, hk, i⟩)⟩

/-- **A star whose rays are all plain has no partner and is no alternative** (support; ledger
S0.H3c): partners and splits need site rays. No choice. -/
theorem plain_star_isolated {L : Location S} {M T : RawConstellation signature} {m : Nat}
    (h : ∀ p y, (pairUnion M T).rayRef m p = some y → PlainTerm y) :
    (∀ p, ¬ HasPartner L (pairUnion M T) m p) ∧ ¬ ∃ d, AltIn L M T m d := by
  refine ⟨fun p ⟨j, q, x, y, hx, _, b, ℓ, t, u, hxe, _⟩ => ?_, fun ⟨d, hd⟩ => ?_⟩
  · exact LocalisedStellar.siteRay_not_plain (hxe ▸ h p x hx)
  · rcases hd with ⟨h0, -, ⟨p, t, hp⟩, -⟩ | ⟨h1, -, ⟨p, t, hp⟩, -⟩
    · have hu : (pairUnion M T).rayRef m p = some (LocalisedStellar.siteRay true d t) := by
        rw [rayRef_pairUnion, ite_eq_left h0]
        exact hp
      exact LocalisedStellar.siteRay_not_plain (h p _ hu)
    · have hu : (pairUnion M T).rayRef m p = some (LocalisedStellar.siteRay true d t) := by
        rw [rayRef_pairUnion, ite_eq_right (by omega)]
        exact hp
      exact LocalisedStellar.siteRay_not_plain (h p _ hu)

/-- **A member out of `0`, relocated as the first factor, is typed at the cut's location**
(support; ledger S0.universe): its output's rays move to the cut site `(2, [])`, of the same sort
`B`; its pads stay. No choice beyond the relocation's. -/
theorem typed_relocate_zero (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e) :
    Typed emptyBaseSignature (closureLocation zero B C) (ρ₀.relocate e) := by
  intro k s hk
  obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨Γ, hΓ⟩ := he k s₀ hs₀
  refine ⟨Γ, fun i => ?_⟩
  show RayTyped emptyBaseSignature _ Γ (ρ₀.ray (s₀.2 i))
  rcases hΓ i with ⟨b, ℓ, t, hr, hs, hsort⟩ | hpad
  · rw [hr, LocalisedStellar.relocate_siteRay]
    rcases arrowLocation_sites.mp hs with rfl | rfl
    · have e0 : (zeroLocation zero B).sortAt (rootSite 0) = some zero := arrowLocation_sortAt_input
      rw [e0] at hsort
      rw [hρ.1]
      exact .inl ⟨b, _, t, rfl, closureLocation_sites zero B C (by omega),
        (closureLocation_sortAt zero B C).1 ▸ hsort⟩
    · have e1 : (zeroLocation zero B).sortAt (rootSite 1) = some B := arrowLocation_sortAt_output
      rw [e1] at hsort
      rw [hρ.2.1]
      exact .inl ⟨b, _, t, rfl, closureLocation_sites zero B C (by omega),
        (closureLocation_sortAt zero B C).2.2.1 ▸ hsort⟩
  · rw [ρ₀.ray_plain hpad.1]
    exact .inr hpad

/-- **The closure test at a one-star `g` is typed at the cut's location** (support; ledger
S0.universe): `K` and `g`'s input carry `x` at `B` (Z2: `B` inhabited), `g`'s output `v ∈ T_C`,
and the test keeps its typing at the composite's location. No choice beyond the relocation's. -/
theorem typed_closureTest (hρ : CompositeRelocations ρ₀ ρ₁)
    (hB : SortInhabited emptyBaseSignature B) {v : Term signature}
    (hv : InT emptyBaseSignature (fun y => if y = 0 then some B else none) C v)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) :
    Typed emptyBaseSignature (closureLocation zero B C)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  have hX : ∀ (b : Bool) (n : Nat), (n = 2 ∨ n = 3) →
      RayTyped emptyBaseSignature (closureLocation zero B C)
        (fun y => if y = 0 then some B else none) (LocalisedStellar.siteRay b (rootSite n) X) :=
    fun b n hn => by
      have hs : (closureLocation zero B C).sortAt (rootSite n) = some B := by
        rcases hn with rfl | rfl
        · exact (closureLocation_sortAt zero B C).2.2.1
        · exact (closureLocation_sortAt zero B C).2.2.2
      exact .inl ⟨b, rootSite n, X, rfl, closureLocation_sites zero B C (by omega),
        .inl ⟨B, hs, inT_X hB⟩⟩
  unfold closureTest
  refine typed_pairUnion (typed_pairUnion (typed_of_rays (fun y => if y = 0 then some B else none)
    fun k p x h => ?_) (typed_of_rays (fun y => if y = 0 then some B else none)
    fun k p x h => ?_)) (hT.mono fun ℓ hℓ => ?_)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := wire_negAtom_rayRef 1 (2, []) (3, []) h
    · exact hX true 2 (.inl rfl)
    · exact hX false 3 (.inr rfl)
  · obtain ⟨y, hy, rfl⟩ := rayRef_of_relocate' ρ₁ h
    obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRayStar_rayRef hy
    · rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
      exact hX true 3 (.inr rfl)
    · rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]
      exact .inl ⟨false, rootSite 1, v, rfl, closureLocation_sites zero B C (by omega),
        .inl ⟨C, (closureLocation_sortAt zero B C).2.1, hv⟩⟩
  · rcases arrowLocation_sites.mp hℓ with rfl | rfl
    · exact ⟨closureLocation_sites zero B C (by omega),
        (closureLocation_sortAt zero B C).1.trans
          (arrowLocation_sortAt_input (κ := arrowQuotientTyping zero C) (a := 0) (b := 1)).symm⟩
    · exact ⟨closureLocation_sites zero B C (by omega),
        (closureLocation_sortAt zero B C).2.1.trans
          (arrowLocation_sortAt_output (κ := arrowQuotientTyping zero C) (a := 0) (b := 1)).symm⟩

/-- **The closure test has finite support** (support; ledger S0.universe). No choice beyond the
relocation's. -/
theorem supportBelow_closureTest {v : Term signature} {N : Nat} (hT : T.SupportBelow N) :
    (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T).SupportBelow
      (2 * (2 * (1 + 1) + N)) :=
  ProofStructure.supportBelow_disjointUnion (ProofStructure.supportBelow_disjointUnion
    (fun i hi => by have := wire_negAtom_isSome 1 (2, []) (3, []) hi; omega)
    (fun i hi => by
      rw [relocate_isSome] at hi
      have := twoRayStar_isSome hi
      omega)) hT

end Universe

section CaseThree

variable {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort} {e T : RawConstellation signature}
  {k₁ p₁ : Nat} {t₁ : Term signature}

/-- **The site rays of the chain union** (support; ledger S1.wire; VET report §1.1 (c), case 3):
when `e`'s one ray at the output is `−(1)(t₁)` at `(k₁, p₁)` and the test's one ray is
`+(1)(inl ⋆)` at `(0, 0)`, the union's site rays are the chain's six: `e`'s relocated ray, `K`'s
two, `g`'s two and the test's. No choice beyond the relocation's. -/
theorem siteRay_chain (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
    (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
    (honly : ∀ k p b t, e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t) →
      k = k₁ ∧ p = p₁)
    (hTr : ∀ j p y, T.rayRef j p = some y →
      j = 0 ∧ p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm))
    {v : Term signature} {m p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (closureUnion ρ₀ ρ₁ e v T).rayRef m p = some (LocalisedStellar.siteRay b ℓ t)) :
    (m = 2 * k₁ ∧ p = p₁ ∧ b = false ∧ ℓ = rootSite 2) ∨
      (m = 1 ∧ p = 0 ∧ b = true ∧ ℓ = rootSite 2) ∨
      (m = 1 ∧ p = 1 ∧ b = false ∧ ℓ = rootSite 3) ∨
      (m = 5 ∧ p = 0 ∧ b = true ∧ ℓ = rootSite 3) ∨
      (m = 5 ∧ p = 1 ∧ b = false ∧ ℓ = rootSite 1) ∨
      (m = 3 ∧ p = 0 ∧ b = true ∧ ℓ = rootSite 1) := by
  rcases siteRay_closureUnion hρ he hT h with ⟨hℓ, ⟨hm, he'⟩ | ⟨hm, hp, hb, -⟩⟩ |
      ⟨hℓ, ⟨hm, hp, hb, -⟩ | ⟨hm, hp, hb, -⟩⟩ | ⟨hℓ, ⟨hm, hp, hb, -⟩ | ⟨hm, hT'⟩⟩
  · obtain ⟨hk, hp⟩ := honly _ _ _ _ he'
    rw [hk, hp, h₁] at he'
    obtain ⟨hb, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj he')
    exact .inl ⟨by omega, hp, hb.symm, hℓ⟩
  · exact .inr (.inl ⟨hm, hp, hb, hℓ⟩)
  · exact .inr (.inr (.inl ⟨hm, hp, hb, hℓ⟩))
  · exact .inr (.inr (.inr (.inl ⟨hm, hp, hb, hℓ⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hm, hp, hb, hℓ⟩))))
  · obtain ⟨hj, hp, hy⟩ := hTr _ _ _ hT'
    obtain ⟨hb, -⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inr (.inr (.inr (.inr ⟨by omega, hp, hb, hℓ⟩))))

variable (hρ : CompositeRelocations ρ₀ ρ₁) (he : Typed emptyBaseSignature (zeroLocation zero B) e)
  (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
  (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
  (honly : ∀ k p b t, e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t) →
    k = k₁ ∧ p = p₁)
  (hTr : ∀ j p y, T.rayRef j p = some y →
    j = 0 ∧ p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm))
include hρ he hT h₁ honly hTr

/-- **The partners in the chain union: the chain's three links** (support; ledger S0.H3c; VET
report §1.1 (c), case 3: "σ–K–const_c is a forced tree"): `e`'s ray against `K`'s `+(2)(x)`, `K`'s
`−(3)(x)` against `g`'s input, and `g`'s output against the test's ray, whatever `v`. Each ray has
at most one partner. No choice beyond the relocation's. -/
theorem partnerC_chain {v : Term signature} {L : Location emptyBaseSignature} {m p j q : Nat}
    (h : PartnerC L (closureUnion ρ₀ ρ₁ e v T) m p j q) :
    (m = 2 * k₁ ∧ p = p₁ ∧ j = 1 ∧ q = 0) ∨ (m = 1 ∧ p = 0 ∧ j = 2 * k₁ ∧ q = p₁) ∨
      (m = 1 ∧ p = 1 ∧ j = 5 ∧ q = 0) ∨ (m = 5 ∧ p = 0 ∧ j = 1 ∧ q = 1) ∨
      (m = 5 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨ (m = 3 ∧ p = 0 ∧ j = 5 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, b, ℓ, t, u, rfl, rfl, -⟩ := h
  have hne : ∀ {n n' : Nat}, n ≠ n' → ℓ = rootSite n → ℓ = rootSite n' → False :=
    fun hn h h' => rootSite_ne' hn (h.symm.trans h')
  rcases siteRay_chain hρ he hT h₁ honly hTr hx with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases siteRay_chain hρ he hT h₁ honly hTr hy with
      ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ |
      ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;>
    first
      | omega
      | exact (hne (by decide) h4 g4).elim
      | (subst h3; exact absurd g3 (by decide))

/-- **No star of the chain union is an alternative** (support; ledger S0.H3c): `e` has no `+` ray,
and the test's `+` rays, `K`'s, `g`'s and the test's own, sit one at each of three sites. No choice
beyond the relocation's. -/
theorem not_altIn_chain {v : Term signature} (m : Nat) (d : StableSite) :
    ¬ AltIn (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) m d := by
  have lift : ∀ {n r u}, (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T).rayRef n r =
      some (LocalisedStellar.siteRay true d u) →
      (closureUnion ρ₀ ρ₁ e v T).rayRef (2 * n + 1) r = some (LocalisedStellar.siteRay true d u) :=
    fun {n r u} h => by
      rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
      exact h
  rintro (⟨h0, -, ⟨p, t, hp⟩, -⟩ | ⟨h1, -, ⟨p, t, hp⟩, k', hk', ⟨p', t', hp'⟩⟩)
  · have hu : (closureUnion ρ₀ ρ₁ e v T).rayRef m p = some (LocalisedStellar.siteRay true d t) := by
      rw [rayRef_pairUnion, ite_eq_left h0]
      exact hp
    rcases siteRay_chain hρ he hT h₁ honly hTr hu with ⟨-, -, a3, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩ |
        ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩
    · cases a3
    all_goals omega
  · have hA := siteRay_chain hρ he hT h₁ honly hTr (lift hp)
    have hB := siteRay_chain hρ he hT h₁ honly hTr (lift hp')
    have hne : ∀ {n n' : Nat}, n ≠ n' → d = rootSite n → d = rootSite n' → False :=
      fun hn h h' => rootSite_ne' hn (h.symm.trans h')
    rcases hA with ⟨a1, -, a3, a4⟩ | ⟨a1, -, a3, a4⟩ | ⟨a1, -, a3, a4⟩ | ⟨a1, -, a3, a4⟩ |
        ⟨a1, -, a3, a4⟩ | ⟨a1, -, a3, a4⟩ <;>
      rcases hB with ⟨b1, -, b3, b4⟩ | ⟨b1, -, b3, b4⟩ | ⟨b1, -, b3, b4⟩ | ⟨b1, -, b3, b4⟩ |
        ⟨b1, -, b3, b4⟩ | ⟨b1, -, b3, b4⟩ <;>
      first
        | omega
        | exact hne (by decide) a4 b4
        | exact absurd a3 (by decide)
        | exact absurd b3 (by decide)

/-- **H3_c on the chain union** (support; ledger S0.H3c): no star is an alternative, so each ray
is its own key, and each ray has at most one partner (`partnerC_chain`). No choice beyond the
relocation's. -/
theorem h3c_chain {v : Term signature} :
    H3c (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  have hnalt := not_altIn_chain hρ he hT h₁ honly hTr (v := v)
  have hkey : ∀ {k p K}, SkelOf (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) k p K → K = .ray k p := by
    rintro k p K (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (hnalt k d hd).elim
    · rfl
  refine ⟨splitsWellShaped_of_noAlt fun k d h => hnalt (2 * k) d (.inl ⟨by omega, by
      rw [show 2 * k / 2 = k by omega]; exact h⟩),
    splitsWellShaped_of_noAlt fun k d h => hnalt (2 * k + 1) d (.inr ⟨by omega, by
      rw [show (2 * k + 1) / 2 = k by omega]; exact h⟩),
    fun k p k' p' j q j' q' K K₁ K₂ hK hK' hP hP' hK₁ hK₂ => ?_,
    fun k p j q q' hP hP' => ?_⟩
  · rw [hkey hK] at hK'
    injection hkey hK' with hk hp
    rw [hkey hK₁, hkey hK₂]
    have a := partnerC_chain hρ he hT h₁ honly hTr hP
    have b := partnerC_chain hρ he hT h₁ honly hTr hP'
    have hj : j = j' ∧ q = q' := by omega
    rw [hj.1, hj.2]
  · have a := partnerC_chain hρ he hT h₁ honly hTr hP
    have b := partnerC_chain hρ he hT h₁ honly hTr hP'
    omega

end CaseThree

/-- **`inl ⋆` and `inr ⋆` are closed plain terms** (support; no ledger item). No choice. -/
private theorem ground_inl_inr :
    Term.Ground (inlTerm unitTerm : Term signature) ∧
      Term.Ground (inrTerm unitTerm : Term signature) ∧
      PlainTerm (inlTerm unitTerm : Term signature) ∧
      PlainTerm (inrTerm unitTerm : Term signature) :=
  ⟨ground_of_isValue (S := emptyBaseSignature) (τ := .sum .one .one) (.inl .unit),
    ground_of_isValue (S := emptyBaseSignature) (τ := .sum .one .one) (.inr .unit),
    InTWith.plainTerm (S := emptyBaseSignature) (V := fun _ _ => False) (τ := .sum .one .one)
      (.inl .unit),
    InTWith.plainTerm (S := emptyBaseSignature) (V := fun _ _ => False) (τ := .sum .one .one)
      (.inr .unit)⟩

section CaseThreeDiagrams

variable {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort} {e T : RawConstellation signature}
  {k₁ p₁ : Nat} {t₁ : Term signature}
  (hρ : CompositeRelocations ρ₀ ρ₁) (he : Typed emptyBaseSignature (zeroLocation zero B) e)
  (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
  (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
  (honly : ∀ k p b t, e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t) →
    k = k₁ ∧ p = p₁)
  (hTr : ∀ j p y, T.rayRef j p = some y →
    j = 0 ∧ p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm))
  (hT0 : T.rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm)))
include hρ he hT h₁ honly hTr hT0

/-- **Against `const_a`, the forced tree `σ–K–const_a–τ` is a correct saturated diagram**
(support; ledger S0.psh; VET report §1.1 (c), case 3: "σ–K–const_c is a forced tree, and acts as
the closed point [−q(c)]"): `σ`'s `−(2)(t₁)` meets `K`'s `+(2)(x)`, `K`'s `−(3)(x)` the constant's
input, and its output `−(1)(inl ⋆)` the test's `+(1)(inl ⋆)`; `t₁` for both `x`s solves it, and
every ray with a partner is linked. Four vertices. No choice beyond the relocation's. -/
theorem exists_chainDiagram :
    ∃ δ : PairDiagram (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inlTerm unitTerm)) T),
      δ.CorrectSaturated ∧ δ.graph.vertexCount = 4 := by
  obtain ⟨rK0, rK1, rg0, rg1, rT⟩ := closureUnion_fixedRays (M := ρ₀.relocate e) (T := T)
    (v := inlTerm unitTerm) hρ
  obtain ⟨hcq, hcc, hcd⟩ := closureLocation_isCaseTyped zero B C
  obtain ⟨ga, -, pa, -⟩ := ground_inl_inr
  have ht₁ : PlainTerm t₁ := by
    rcases rays_of_typed_zero he h₁ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) (inlTerm unitTerm))
      (T := T) hρ h₁)
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef rK0
  obtain ⟨s₂, hs₂i, hs₂v⟩ := RawConstellation.exists_ray_of_rayRef rK1
  obtain ⟨r₃, hr₃i, hr₃v⟩ := RawConstellation.exists_ray_of_rayRef rg0
  obtain ⟨s₃, hs₃i, hs₃v⟩ := RawConstellation.exists_ray_of_rayRef rg1
  obtain ⟨r₄, hr₄i, hr₄v⟩ := RawConstellation.exists_ray_of_rayRef ((rT 0 0).trans hT0)
  have l₁ : DualC (closureLocation zero B C) r₁.value r₂.value := by
    rw [hr₁v, hr₂v]; exact dualC_of_caseTyped (b := false) hcc ht₁ plainTerm_X
  have l₂ : DualC (closureLocation zero B C) s₂.value r₃.value := by
    rw [hs₂v, hr₃v]; exact dualC_of_caseTyped (b := false) hcd plainTerm_X plainTerm_X
  have l₃ : DualC (closureLocation zero B C) s₃.value r₄.value := by
    rw [hs₃v, hr₄v]; exact dualC_of_caseTyped (b := false) hcq pa pa
  let δ := LinkDiagram.ofChain3 r₁ r₂ s₂ r₃ s₃ r₄ l₁ l₂ l₃ (by rw [hr₂i, hs₂i]; decide)
    (by rw [hr₃i, hs₃i]; decide)
  refine ⟨δ, ⟨δ.correct_of_solves (ξ := fun w => if w.val = 1 ∨ w.val = 2 then (fun _ => t₁)
    else fun y => .var y) fun ed => ?_, ?_⟩, rfl⟩
  · rcases LinkDiagram.fin_three_cases ed with rfl | rfl | rfl
    · exact (δ.edgeHolds_iff_payloads (e := ⟨0, (by decide : 0 < 3)⟩) hr₁v hr₂v ht₁
        plainTerm_X).mpr (Term.subst_var t₁)
    · exact (δ.edgeHolds_iff_payloads (e := ⟨1, (by decide : 1 < 3)⟩) hs₂v hr₃v plainTerm_X
        plainTerm_X).mpr rfl
    · exact (δ.edgeHolds_iff_payloads (e := ⟨2, (by decide : 2 < 3)⟩) hs₃v hr₄v pa pa).mpr
        ((LocalisedStellar.subst_eq_self_of_ground ga _).trans
          (LocalisedStellar.subst_eq_self_of_ground ga _).symm)
  · rintro ⟨w, pos⟩ hlk
    obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hlk
    rcases w with ⟨_ | _ | _ | _ | n, hw⟩
    · change PartnerC _ _ (2 * k₁) pos j q at hP
      have hp : pos = p₁ := by
        have := partnerC_chain hρ he hT h₁ honly hTr hP
        omega
      exact ⟨⟨0, (by decide : 0 < 3)⟩, false, rayPort_ext rfl (hr₁i.trans hp.symm)⟩
    · change PartnerC _ _ 1 pos j q at hP
      have := partnerC_chain hρ he hT h₁ honly hTr hP
      rcases (show pos = 0 ∨ pos = 1 by omega) with rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 3)⟩, true, rayPort_ext rfl hr₂i⟩
      · exact ⟨⟨1, (by decide : 1 < 3)⟩, false, rayPort_ext rfl hs₂i⟩
    · change PartnerC _ _ 5 pos j q at hP
      have := partnerC_chain hρ he hT h₁ honly hTr hP
      rcases (show pos = 0 ∨ pos = 1 by omega) with rfl | rfl
      · exact ⟨⟨1, (by decide : 1 < 3)⟩, true, rayPort_ext rfl hr₃i⟩
      · exact ⟨⟨2, (by decide : 2 < 3)⟩, false, rayPort_ext rfl hs₃i⟩
    · change PartnerC _ _ 3 pos j q at hP
      have hp : pos = 0 := by
        have := partnerC_chain hρ he hT h₁ honly hTr hP
        omega
      subst hp
      exact ⟨⟨2, (by decide : 2 < 3)⟩, true, rayPort_ext rfl hr₄i⟩
    · exact absurd hw (by show ¬ (n + 4 < 4); omega)

/-- **Against `const_b`, no correct saturated diagram meets the forced tree** (support; ledger
S0.psh; VET report §1.1 (c), case 3: "the two sides of (∗∗) count r + 1 and r + 0"): saturation
carries a diagram from `σ`, `K` or `const_b` along the forced links to the link of `const_b`'s
`−(1)(inr ⋆)` with the test's `+(1)(inl ⋆)`, and from the test's star straight to it; that
equation has no solution. No choice beyond the relocation's. -/
theorem not_chainVertex
    {δ : PairDiagram (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T)}
    (hδ : δ.CorrectSaturated) (w : Fin δ.graph.vertexCount) :
    δ.map.vertex w ≠ 2 * k₁ ∧ δ.map.vertex w ≠ 1 ∧ δ.map.vertex w ≠ 5 ∧ δ.map.vertex w ≠ 3 := by
  obtain ⟨rK0, rK1, rg0, rg1, rT⟩ := closureUnion_fixedRays (M := ρ₀.relocate e) (T := T)
    (v := inrTerm unitTerm) hρ
  obtain ⟨hcq, hcc, hcd⟩ := closureLocation_isCaseTyped zero B C
  obtain ⟨ga, gb, pa, pb⟩ := ground_inl_inr
  have ht₁ : PlainTerm t₁ := by
    rcases rays_of_typed_zero he h₁ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have rσ := rayRef_closureUnion_member
    (g := twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) (T := T) hρ h₁
  have r3 := (rT 0 0).trans hT0
  -- A ray with a partner, at a vertex, ends an edge whose other end is a partner.
  have step : ∀ (w : Fin δ.graph.vertexCount) (p m' p' : Nat),
      PartnerC (closureLocation zero B C) (closureUnion ρ₀ ρ₁ e (inrTerm unitTerm) T)
        (δ.map.vertex w) p m' p' →
      ∃ (ed : Fin δ.graph.edgeCount) (c : Bool), δ.map.endPort ed c = ⟨w, p⟩ ∧
        PartnerC (closureLocation zero B C) (closureUnion ρ₀ ρ₁ e (inrTerm unitTerm) T)
          (δ.map.vertex w) p (δ.map.vertex (δ.map.endPort ed (!c)).vertex)
            (δ.map.endPort ed (!c)).position := fun w p m' p' hP => by
    obtain ⟨ed, c, hed⟩ := hδ.2 ⟨w, p⟩ (LinkDiagram.linkable_of_hasPartner ⟨m', p', hP⟩)
    have h := δ.partnerC_endPort ed c
    rw [hed] at h
    exact ⟨ed, c, hed, h⟩
  -- The link of `−(1)(inr ⋆)` with `+(1)(inl ⋆)` has no solution.
  have bad : ∀ (ed : Fin δ.graph.edgeCount) (c : Bool),
      δ.map.vertex (δ.map.endPort ed c).vertex = 5 → (δ.map.endPort ed c).position = 1 →
      δ.map.vertex (δ.map.endPort ed (!c)).vertex = 3 → (δ.map.endPort ed (!c)).position = 0 →
      False := fun ed c h5 h1 h3 h0 => by
    obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ.1
    have e5 := δ.rayRef_endPort ed c
    have e3 := δ.rayRef_endPort ed (!c)
    rw [h5, h1, rg1] at e5
    rw [h3, h0, r3] at e3
    cases c
    · have h := (δ.edgeHolds_iff_payloads (Option.some.inj e5).symm (Option.some.inj e3).symm
        pb pa).mp (hξ ed)
      rw [LocalisedStellar.subst_eq_self_of_ground gb, LocalisedStellar.subst_eq_self_of_ground ga]
        at h
      exact inlTerm_ne_inrTerm h.symm
    · have h := (δ.edgeHolds_iff_payloads (Option.some.inj e3).symm (Option.some.inj e5).symm
        pa pb).mp (hξ ed)
      rw [LocalisedStellar.subst_eq_self_of_ground gb, LocalisedStellar.subst_eq_self_of_ground ga]
        at h
      exact inlTerm_ne_inrTerm h
  have at5 : ∀ w, δ.map.vertex w = 5 → False := fun w hw => by
    obtain ⟨ed, c, hed, hP⟩ := step w 1 3 0
      (by rw [hw]; exact ⟨_, _, rg1, r3, dualC_of_caseTyped (b := false) hcq pb pa⟩)
    have := partnerC_chain hρ he hT h₁ honly hTr hP
    exact bad ed c (by rw [hed]; exact hw) (by rw [hed]) (by omega) (by omega)
  have at1 : ∀ w, δ.map.vertex w = 1 → False := fun w hw => by
    obtain ⟨ed, c, hed, hP⟩ := step w 1 5 0
      (by rw [hw]; exact ⟨_, _, rK1, rg0, dualC_of_caseTyped (b := false) hcd plainTerm_X
        plainTerm_X⟩)
    have := partnerC_chain hρ he hT h₁ honly hTr hP
    exact at5 (δ.map.endPort ed (!c)).vertex (by omega)
  refine ⟨fun hw => ?_, at1 w, at5 w, fun hw => ?_⟩
  · obtain ⟨ed, c, hed, hP⟩ := step w p₁ 1 0
      (by rw [hw]; exact ⟨_, _, rσ, rK0, dualC_of_caseTyped (b := false) hcc ht₁ plainTerm_X⟩)
    have := partnerC_chain hρ he hT h₁ honly hTr hP
    exact at1 (δ.map.endPort ed (!c)).vertex (by omega)
  · obtain ⟨ed, c, hed, hP⟩ := step w 0 5 1
      (by rw [hw]; exact ⟨_, _, r3, rg1, dualC_of_caseTyped (b := true) hcq pa pb⟩)
    have := partnerC_chain hρ he hT h₁ honly hTr hP
    exact bad ed (!c) (by omega) (by omega) (by rw [Bool.not_not, hed]; exact hw)
      (by rw [Bool.not_not, hed])

/-- **Case 3: beside one isolated star, the two constants are told apart** (support; ledger S0.psh;
VET report §1.1 (c), case 3: "Take T′ = [+q(a)]: the two sides of (∗∗) count r + 1 and r + 0"):
when the stars of the cut union are the forced tree's and one more, `ι`, with only pads, the union
with `const_b` passes, its one class `ι`'s (`not_chainVertex`), and the union with `const_a`
fails, the forced tree being another class (`exists_chainDiagram`). No choice beyond the
relocation's. -/
theorem constants_apart (hB : SortInhabited emptyBaseSignature B) (hfin : ∃ N, e.SupportBelow N)
    (hTu : TestUniverse (zeroLocation zero C) T)
    (hvb : InT emptyBaseSignature (fun y => if y = 0 then some B else none) C (inrTerm unitTerm))
    {ι : Nat} (hιo : ∀ v, Occurs (closureUnion ρ₀ ρ₁ e v T) ι)
    (hιr : ∀ v p y, (closureUnion ρ₀ ρ₁ e v T).rayRef ι p = some y → PlainTerm y)
    (hcov : ∀ m, Occurs (closureUnion ρ₀ ρ₁ e (inrTerm unitTerm) T) m →
      m = 2 * k₁ ∨ m = 1 ∨ m = 5 ∨ m = 3 ∨ m = ι) :
    ¬ (PSh (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inlTerm unitTerm)) T) ↔
      PSh (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T)) := by
  intro hiff
  have hsingle : ∀ v, (LinkDiagram.single (closureUnion ρ₀ ρ₁ e v T)
      (DualC (closureLocation zero B C)) ι (hιo v)).CorrectSaturated :=
    fun v => single_correctSaturated_of_noPartner (hιo v) (plain_star_isolated (hιr v)).1
  have hH := h3c_chain hρ he hT h₁ honly hTr (v := inrTerm unitTerm)
  obtain ⟨hpl, hnalt⟩ := plain_star_isolated (L := closureLocation zero B C)
    (hιr (inrTerm unitTerm))
  have hlab : VertexLabelOf (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T) ι (.star ι) :=
    .inr ⟨hnalt, rfl⟩
  have hiso : Isolated (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T) (.star ι) := by
    rintro k p (⟨d, -, h⟩ | ⟨-, h⟩) hP
    · cases h
    · injection h with h
      subst h
      exact hpl p hP
  have hcount : ShadowClassCount (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T) 1 := by
    refine ⟨fun _ => LinkDiagram.single _ _ ι (hιo _), fun _ => hsingle _,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun ε hε => ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
    have hv := hcov _ (ε.map.vertexDefined ⟨0, ε.connected.1⟩)
    have hn := not_chainVertex hρ he hT h₁ honly hTr hT0 hε ⟨0, ε.connected.1⟩
    have hι : ε.map.vertex ⟨0, ε.connected.1⟩ = ι := by omega
    exact shadowEquiv_of_isolated hH.oneSplit hiso ⟨⟨0, ε.connected.1⟩, by rw [hι]; exact hlab⟩
      ⟨⟨0, Nat.one_pos⟩, hlab⟩
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨NT, hNT⟩ := hTu.1.2
  have hpass : PSh (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T) :=
    ⟨⟨⟨⟨typed_relocate_zero hρ he, N, fun i hi => hN i (by rwa [relocate_isSome] at hi)⟩,
      ⟨typed_closureTest hρ hB hvb hT, _, supportBelow_closureTest hNT⟩, hH⟩, 1, hcount⟩,
      hcount⟩
  obtain ⟨δ, hδ, h4⟩ := exists_chainDiagram hρ he hT h₁ honly hTr hT0
  exact not_pSh_of_vertexCount_lt (hsingle _) hδ (by rw [h4]; show 1 < 4; decide) (hiff.mpr hpass)

end CaseThreeDiagrams

/-! ## VET's proposition -/

/-- **VET's proposition, the trilemma at every located arrow out of `0` that passes a test,
proved** (generated; ledger G2.trilemma, given S0.*, S1.syntax, S1.wire and S2.zero; the target
`Empty.trilemmaPassingArrows`; VET record ll. 42–51; VET report §1.1 (c), ll. 115–131, the hand
proof in three cases): suppose a member `e` of `⊢ 0^⊥, B` passes a test `T`, the identity law
holds up to `≃_c` and the closure principle holds at `(e, id_B)`; then the identity's cut union
passes `T` too, and
1. *a `−` ray at the output beside another ray there* breaks H3_c in it (`not_h3c_of_minus`);
2. *no `−` ray at the output*: `e` has no star (`noStar_of_noMinus`), so `e = ∅`, and the trilemma
   at `∅` (`trilemmaAtEmpty_holds`) refutes the hypotheses;
3. *one `−` ray at the output, in `σ`, and no other ray there*: two more stars would be two
   classes of that cut union (`not_pSh_of_two_singles`); with one more, `τ`, the constants are
   told apart at `[+(1)(inl ⋆)]`, and with none at `[+(1)(inl ⋆)] ⊎ []` (`constants_apart`),
   against `const_a ∘ e ≃_c const_b ∘ e` and the closure principle at the two constants.
So the conjunction fails: a located arrow out of `0` that passes a test, the identity law and
`const_a ∘ e ≃_c const_b ∘ e` up to `≃_c`, and (B2) at the ordinary wired cut with the pole
unchanged. The composites are any constellations, so this holds for every execution, and changing
the composition alone, with these premises kept, cannot repair it. Nothing more is claimed (the
module docstring): restricting (B2)'s domain, or changing the observational equality, the tested cut
or its wiring, the pole or the arrow carrier, are alternatives, and no resolution among A, B and C
is claimed: the trilemma is a constraint, not a choice. -/
theorem trilemmaPassingArrows_holds : trilemmaPassingArrows := by
  intro B hB e he ρ₀ ρ₁ hρ Eid Ea Eb hEid hEab hcid hca hcb T hT hpass
  have hBi := (inhabited_iff_sortInhabited B).mp hB
  obtain ⟨het, hfin⟩ := ((noTest_of_uninhabited (κ := arrowQuotientTyping zero B) (a := 0)
    (b := 1) rfl (not_sortInhabited_base ())).2 e).mp he
  have hcut : PSh (closureLocation zero B B) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) X) T) :=
    (hcid T hT).mpr ((hEid T hT).mpr hpass)
  -- Case 1: a `−` ray at the output beside another ray there.
  have hn1 : ¬ ∃ k₁ p₁ t₁ k₂ p₂ b₂ t₂,
      e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁) ∧
      e.rayRef k₂ p₂ = some (LocalisedStellar.siteRay b₂ (rootSite 1) t₂) ∧ (k₁ ≠ k₂ ∨ p₁ ≠ p₂) :=
    fun ⟨_, _, _, _, _, _, _, h₁, h₂, hne⟩ =>
      not_h3c_of_minus hρ het hT.1.1 h₁ h₂ hne hcut.1.core.h3c
  -- Case 2: no `−` ray at the output.
  have hn2 : ¬ ∀ k p t, e.rayRef k p ≠ some (LocalisedStellar.siteRay false (rootSite 1) t) :=
    fun hno => by
      have he0 : e = emptyConstellation signature :=
        funext (noStar_of_noMinus hρ het hT hno hcut)
      subst he0
      exact (trilemmaAtEmpty_holds B hB ρ₀ ρ₁ hρ).2.2 Eid ⟨hEid, hcid⟩
  apply hn2
  -- Case 3: one `−` ray at the output, at `(k₁, p₁)`, and no other ray there.
  intro k₁ p₁ t₁ h₁
  have honly : ∀ k p b t, e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t) →
      k = k₁ ∧ p = p₁ := fun k p b t h =>
    Decidable.byContradiction fun hne => hn1 ⟨k₁, p₁, t₁, k, p, b, t, h₁, h, by omega⟩
  have hplain : ∀ v T' k, k ≠ k₁ → ∀ p y,
      (closureUnion ρ₀ ρ₁ e v T').rayRef (2 * k) p = some y → PlainTerm y :=
    fun v T' k hk p y h => by
    rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * k / 2 = k by omega] at h
    rcases relocate_rays_of_typed_zero hρ het h with ⟨b, t, -, -, he'⟩ | ⟨hpl, -⟩
    · exact absurd (honly _ _ _ _ he').1 hk
    · exact hpl
  have hocc : ∀ v T' k, Occurs e k → Occurs (closureUnion ρ₀ ρ₁ e v T') (2 * k) :=
    fun v T' k hk => by
      show (if 2 * k % 2 = 0 then (ρ₀.relocate e) (2 * k / 2) else
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T') (2 * k / 2)).isSome = true
      rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega, relocate_isSome]
      exact hk
  have hmem : ∀ m, m % 2 = 0 → Occurs (ρ₀.relocate e) (m / 2) → m = 2 * (m / 2) ∧
      Occurs e (m / 2) := fun m hm ho => by
    unfold Occurs at ho
    rw [relocate_isSome] at ho
    exact ⟨by omega, ho⟩
  -- Two more stars would be two classes of the identity's cut union.
  have hr : ∀ k k', k ≠ k₁ → k' ≠ k₁ → Occurs e k → Occurs e k' → k = k' :=
    fun k k' hk hk' ok ok' => Decidable.byContradiction fun hne => by
      obtain ⟨hp, hna⟩ := plain_star_isolated (L := closureLocation zero B B) (hplain X T k hk)
      obtain ⟨hp', hna'⟩ := plain_star_isolated (L := closureLocation zero B B)
        (hplain X T k' hk')
      exact not_pSh_of_two_singles (by omega) (hocc X T k ok) (hocc X T k' ok')
        (single_correctSaturated_of_noPartner _ hp) (single_correctSaturated_of_noPartner _ hp')
        (.inr ⟨hna, rfl⟩) (.inr ⟨hna', rfl⟩) hcut
  -- The consumer `[+(1)(inl ⋆)]`, with and without a blank star.
  have hconst : ∀ T', TestUniverse (zeroLocation zero (.sum .one .one)) T' →
      (PSh (closureLocation zero B (.sum .one .one)) (ρ₀.relocate e)
          (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inlTerm unitTerm)) T') ↔
        PSh (closureLocation zero B (.sum .one .one)) (ρ₀.relocate e)
          (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) (inrTerm unitTerm)) T')) :=
    fun T' hT' => (hca T' hT').trans ((hEab T' hT').trans (hcb T' hT').symm)
  let G : GuardFamily emptyBaseSignature := [(fun _ => none, inlTerm unitTerm)]
  have hws : WellSortedFamily emptyBaseSignature (.sum .one .one) G := fun g hg => by
    rw [List.mem_singleton.mp hg]
    exact .inl .unit
  have hT₀ : Typed emptyBaseSignature (zeroLocation zero (.sum .one .one))
      (familyConsumers (rootSite 1) G) := (typed_familyConsumers hws).arrow_output rfl rfl
  have hT₀r : ∀ j p y, (familyConsumers (rootSite 1) G).rayRef j p = some y →
      j = 0 ∧ p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm) :=
    fun j p y h => by
      obtain ⟨hp, hj, rfl⟩ := rayRef_familyConsumers h
      have hj0 : j = 0 := by
        have : j < 1 := hj
        omega
      subst hj0
      exact ⟨rfl, hp, rfl⟩
  have hT₀0 : (familyConsumers (rootSite 1) G).rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) (inlTerm unitTerm)) :=
    rayRef_familyConsumers_of_lt (G := G) Nat.one_pos
  have hvb : InT emptyBaseSignature (fun y => if y = 0 then some B else none) (.sum .one .one)
      (inrTerm unitTerm) := .inr .unit
  -- One more star `τ`: told apart at `[+(1)(inl ⋆)]`.
  have hr1 : ¬ ∃ k₂, k₂ ≠ k₁ ∧ Occurs e k₂ := fun ⟨k₂, hk₂, ok₂⟩ => by
    have hTu : TestUniverse (zeroLocation zero (.sum .one .one)) (familyConsumers (rootSite 1) G) :=
      ⟨⟨hT₀, 1, fun j hj => occurs_familyConsumers.mp hj⟩, noInternalLinks_familyConsumers⟩
    refine constants_apart hρ het hT₀ h₁ honly hT₀r hT₀0 hBi hfin hTu hvb (ι := 2 * k₂)
      (fun v => hocc v _ k₂ ok₂) (fun v => hplain v _ k₂ hk₂) (fun m hm => ?_) (hconst _ hTu)
    rcases occurs_closureUnion hm with ⟨h0, ho⟩ | h1 | h5 | ⟨h3, ho⟩
    · obtain ⟨hm2, ho'⟩ := hmem m h0 ho
      by_cases hk : m / 2 = k₁
      · exact .inl (by omega)
      · exact .inr (.inr (.inr (.inr (by rw [hm2, hr _ _ hk hk₂ ho' ok₂]))))
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h5))
    · have : m / 4 < 1 := occurs_familyConsumers.mp ho
      exact .inr (.inr (.inr (.inl (by omega))))
  -- No other star: told apart at `[+(1)(inl ⋆)] ⊎ []`.
  have hTu : TestUniverse (zeroLocation zero (.sum .one .one))
      ((familyConsumers (rootSite 1) G).disjointUnion (blanks 1)) := by
    refine ⟨⟨typed_pairUnion hT₀ (typed_blanks 1), _, ProofStructure.supportBelow_disjointUnion
      (fun j hj => occurs_familyConsumers.mp hj) (fun j hj => occurs_blanks.mp hj)⟩,
      fun k p j q x y hx hy hd => ?_⟩
    obtain ⟨-, -, rfl⟩ := Fixtures.rayRef_consumerBlank hx
    obtain ⟨-, -, rfl⟩ := Fixtures.rayRef_consumerBlank hy
    obtain ⟨b, ℓ, t, u, h1, h2, -⟩ := hd
    obtain ⟨hb1, -⟩ := LocalisedStellar.siteRay_inj h1
    obtain ⟨hb2, -⟩ := LocalisedStellar.siteRay_inj h2
    subst hb1
    exact absurd hb2 (by decide)
  have h7 : ∀ v p, (closureUnion ρ₀ ρ₁ e v ((familyConsumers (rootSite 1) G).disjointUnion
      (blanks 1))).rayRef 7 p = ((familyConsumers (rootSite 1) G).disjointUnion
        (blanks 1)).rayRef 1 p := fun v p => (closureUnion_fixedRays hρ).2.2.2.2 1 p
  refine constants_apart hρ het hTu.1.1 h₁ honly (fun j p y h => Fixtures.rayRef_consumerBlank h)
    (by rw [RawConstellation.rayRef_disjointUnion]; exact hT₀0) hBi hfin hTu hvb (ι := 7)
    (fun v => rfl) (fun v p y h => ?_) (fun m hm => ?_) (hconst _ hTu)
  · rw [h7] at h
    exact absurd (Fixtures.rayRef_consumerBlank h).1 (by decide)
  · rcases occurs_closureUnion hm with ⟨h0, ho⟩ | h1 | h5 | ⟨h3, ho⟩
    · obtain ⟨hm2, ho'⟩ := hmem m h0 ho
      by_cases hk : m / 2 = k₁
      · exact .inl (by omega)
      · exact (hr1 ⟨_, hk, ho'⟩).elim
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h5))
    · rcases Fixtures.occurs_consumerBlank ho with h | h
      · exact .inr (.inr (.inr (.inl (by omega))))
      · exact .inr (.inr (.inr (.inr (by omega))))

end TranscendentalSyntax.MLL.CaseTyped.Empty
