import Experiments.CaseTyped.ContextualSufficiencyFull
import Experiments.CaseTyped.ContextualSufficiencyKernels

/-!
# R_c⁺: positive B1.5 over the split tests and the typed points, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the general statements of item 1 of
`CaseTyped.ContextualSufficiencyFull`, the split co-points, after the review of #557 (review
6177802951), item 5. No statement of `CaseTyped.ContextualSufficiencyFull`, or of any other module,
is changed here, and every declaration is in the namespace `ContextualSufficiencyFull`. **Six
statements are proved, as stated, and none was found false: the split tests' admissibility and the
pole's constancy at them, the census at them, its reading by the function and the guard partition,
and class multiplicity at a split test and over the closed points with every co-point. The
separators of item 1 are proved in `CaseTyped.ContextualSufficiencyFullCalibration`. The statements
of items 2 and 3 stayed targets here, the proofs having passed the brief's 1,500 lines, so the step
stopped after item 1; the step after this one proves them, in
`CaseTyped.ContextualSufficiencyFullTable` and its calibration.**

**What it proves.**
- *The tests and the pole* (`splitTestAdmissible_holds`, `splitPoleConstant_holds`): the consumers
  of a well-sorted family are an interface test (`testUniverse_familyConsumers`), and of an
  exhaustive disjoint split a co-point (G2′'s (⇐), `coPoints_of_shape`), so `[−i(c)] ⊎ (H ⊎ ∅)` is a
  test of `⊢ A^⊥, B` (`arrowSequentTests`); every arrow of the fragment passes it under `P_sh`.
- *Common closed instances* (`exists_commonInstance`, `unifiable_of_commonInstance`): two terms of
  one generated type unify exactly when they have a common closed sorted instance, through the
  sorted grounding of a unifier. At a sort with one closed value too.
- *The rays and the links of a split test's union* (`rayRef_splitTest`, `rayKind_splitUnion`,
  `occurs_splitUnion`, `linkedRefs_splitUnion_iff`): the consumer `s` at `8s + 3`; a guard with the
  point when it unifies with `c`, and every output with every consumer whose guard it unifies with.
- *The leg of a link* (`exists_legClassAt`): a correct saturated class equal to every class with
  that link, its entry the free ray instantiated by a principal unifier of the two payloads, read
  off a principal solution of the link merged into one scope; for any payloads and any number of
  partners.
- *The fork given by its two links* (`exists_forkClassAtLinks`), closed, with entry `[]`, equal to
  every class with both links; and *a solution read on one link* (`forget_solves_link`), the scoped
  solution of a correct diagram, scopes forgotten, making two linked rays one term.
- *The census at a split test* (`splitCensus_holds`): one matched pair (`existsUnique_matchedPair`),
  every output meeting some consumer (`exists_outputMeets`); the classes are the matched star's fork
  with the point and the consumer holding `f c`, a leg for each unmatched star and each consumer its
  output meets, and each lone consumer, distinct, and no other. A fork with another consumer is
  saturated and not correct: its own solution would send `f c` into that consumer's guard, which a
  disjoint split excludes. So #564's hand count,
  `1 + Σ_{j ≠ k₀} #{s : tⱼ ~ hₛ} + #{s : no tₖ ~ hₛ}`, is right.
- *Nothing finer than the function and the blocks* (`outputMeetsSemantic_holds`): an output meets a
  guard exactly when the function sends a value of its block into the guard's instances.
- *Class multiplicity* (`splitMultiplicityAt_holds`, `splitMultiplicityStated_holds`): at a split
  test, a bijection of the classes is one of the indices; one guarded partition gives a bijection of
  the stars keeping their blocks (`exists_blockBijection`), so one star count and a bijection of the
  indices (`splitIndex_nonempty`); the guard set fixes the guard partition
  (`guardPartition_eq_of_guardSet`), so the guarded incidence and the sharing refine it.

**Where `HMGU` enters.** Only where an entry is read: the leg's entry and the census's.

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyFull`'s, from the review of
#557 (review 6177802951), item 5; its source contract is theirs. The facts used: from #561
(`CaseTyped.BoundaryTestCensusProofs`): `exists_edge_of_linkedRefs`, `exists_edgeAt`,
`sourceDiagram_eq_of_embedding` and `linkedRefs_of_linkable` (ll. 528, 541, 584 and 921); from #557
(`CaseTyped.ConstantSplitCensusProofs`): `dual_siteRay_iff_at`, `not_dual_sameSign` and
`not_dual_of_site_ne` (ll. 174, 192 and 199); from #564 (`CaseTyped.ContextualSufficiencyProofs`):
`occurs_caseStars`, `rayRef_caseStars`, `caseConditions_of_inFragment`, `existsUnique_matchesAt`,
`rayInjectiveExecution_of_actualisation`, `exists_isolatedClass` and `multiplicityKernel_holds` (ll.
175, 182, 432, 565, 672, 751 and 1778); from #566 (`CaseTyped.ContextualSufficiencyKernels`):
`unifiable_rename_iff`, `guardEntry_eq_iff`, `exists_value_of_mem`, `subst_output_eq`,
`functionOf_of_matched`, `functionOf_eq_of_sharing` and `guardSet_eq_of_sharing` (ll. 172, 236, 312,
337, 512, 910 and 927). From the main library: `rayInjectiveSaturated_of_not_linkable`,
`rayInjectiveSaturated_iff_not_linkable` and `portAvailable_of_ray`
(`TranscendentalSyntax.RayInjectiveSaturation`, ll. 930, 954 and 965);
`RayInjectiveCorrectSaturatedDiagram.ofClosed` and `rayInjectiveExecution_ofClosed`
(`TranscendentalSyntax.Execution`, ll. 403 and 689);
`RayInjectiveCorrectSaturatedDiagram.onRaw_correct` (`TranscendentalSyntax.ExecutionConstellation`,
l. 184); `ScopedTerm.subst_fromTerm_fromTerm`, `ScopedTerm.forget` and
`ScopedTerm.forget_subst_fromTerm` (`TranscendentalSyntax.ExecutionLinkPaths`, ll. 252, 940 and
944); `ScopedTerm.subst_comp` (`TranscendentalSyntax.PrincipalUnification`, l. 29);
`ScopeCode.forFin`, `ScopeCode.forFinDecode`, `ScopeCode.forFinDecode_encode` and
`ScopedTerm.toSource` (`TranscendentalSyntax.ScopedReification`, ll. 30, 46, 49 and 60);
`DiagramOver.principalProblemSolution_exists_of_singleMGU`
(`TranscendentalSyntax.FinitePrincipalMGUExistence`, l. 117);
`DiagramOver.freeRayTerm_eq_freeRayValue` and `DiagramOver.freeRayValue_eq`
(`TranscendentalSyntax.ExecutionOneVariable`, ll. 232 and 245);
`IndexBijection.eq_of_fin` (`TranscendentalSyntax.CyclicCovers`, l. 80). From R00: `arity_site`,
`siteRay_inj`, `Unifiable.symm`, `oneRay_rayRef` and `value_of_rayRef` (`LocalisedStellar.Core`, ll.
488, 491, 510, 660 and 731) and `subst_eq_self_of_ground` (`LocalisedStellar.TestFrames`, l. 112).
From R_c⁺: `unifiable_of_instanceSet`, `familyConsumers_apply`, `rayRef_familyConsumers_of_lt`,
`rayRef_familyConsumers`, `occurs_familyConsumers`, `universeOne_familyConsumers` and
`coPoints_of_shape` (`CaseTyped.CoPoints`, ll. 160, 211, 224, 231, 251, 275 and 537);
`arrowSequentTests_holds` and `caseType_of_basisPoints` (`CaseTyped.Roles`, ll. 707 and 592);
`SortOracle.gen`, `SortOracle.subst_sortedGrounding_of_inT`,
`SortOracle.closedSorted_sortedGrounding`, `ground_of_isValue` and `isValue_subst_of_closedSorted`
(`CaseTyped.Grounding`, ll. 268, 1009, 1021, 561 and 1284); `exists_closedSorted_gen`
(`CaseTyped.NegativeGuardProofs`, l. 254); `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l.
546); `InTWith.plainTerm` and `sortInhabited_gen` (`CaseTyped.Sorts`, ll. 410 and 961).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the split tests in G2′'s normal form, and selections of both boundary sites' colours. Not proved
here, and so not claimed beyond their hand arguments here: the statements of items 2 and 3 (the
typed points with variables, and the table over `SplitOrVarPointTestClass`), proved in
`CaseTyped.ContextualSufficiencyFullTable`. That the guarded partition is
the kernel of class multiplicity: it is not (`splitKernelCoarser`, calibration). No closure of B1.5
or of C3; nothing about HoTT, dependent or identity types; nothing at N.

**Choices made here.**
- *The classes are found by saturation and embeddings*, #561's method; with a split an output has
  several partners, so the leg and the fork are given by their links, and their uniqueness is stated
  for the classes with those links.
- *A class with the matched star and a wrong consumer is excluded by its own solution*
  (`forget_solves_link`), not by building it.
- *The leg's entry is read off a principal solution merged into one scope* (`mergedSolution`), so
  that #564's `rayInjectiveExecution_of_actualisation` applies, and its two halves, reified by
  `ScopeCode.forFin`, are the principal unifier.
- *The stars' bijection is chosen* from the equal guard partitions (`exists_blockBijection`).
- *The private helpers copy #564's and #561's leg and fork constructions*, private there.

**Choice.** As the axiom probe reports, `Classical.choice` is in thirteen of the module's
twenty-seven public declarations: `exists_legClassAt` and `exists_forkClassAtLinks`, through the
class carrier and the embedding argument; `existsUnique_matchedPair`, `exists_outputMeets`,
`eq_of_blockOf_eq`, `exists_blockBijection` and `outputMeetsSemantic_holds`, through
`caseConditions_of_inFragment` or a choice of stars; `splitIndex_nonempty`, `splitCensus_holds`,
`splitMultiplicityAt_holds` and `splitMultiplicityStated_holds`, through the carrier and the
bijections; `splitTestAdmissible_holds` and `splitPoleConstant_holds`, through `coPoints_of_shape`'s
use of F2. The terms, the rays, the links, `testUniverse_familyConsumers`, `forget_solves_link`,
`not_unifiable_of_disjointFamily` and `guardPartition_eq_of_guardSet` rest on `propext` and
`Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`splitTestAdmissible_holds` and `splitPoleConstant_holds` (G0.roles, given S0.*);
`outputMeetsSemantic_holds`, `splitMultiplicityAt_holds` and `splitMultiplicityStated_holds`
(G1.eqc, given S0.*); `splitCensus_holds` (G1.eqc, given S0.* and L.hMGU). Support, proved: common
instances (S0.pres); the consumers as an interface test (S0.universe); the rays and stars of a split
test's union (S0.sequent); their colours, the leg, the fork, a solution on one link, the matched
pair, the outputs' consumers and the indices' bijection (S0.exec); the links (S0.duality); a
disjoint family at indices (S0.H3c); the guard set's partition and the stars' blocks and bijection
(S0.interface). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyFull`, for the statements;
`CaseTyped.ContextualSufficiencyKernels`, for #566's lemmas, and through it #564's, #561's and
#557's and the main library's execution facts above. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels

/-! ## Terms -/

section Terms

private theorem plainTerm_X : PlainTerm X := .var 0

/-- A site ray has the variables of its payload (a private helper; #564's is private). -/
private theorem hasVar_siteRay_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (LocalisedStellar.siteRay b ℓ t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, LocalisedStellar.arity_site ℓ⟩, h⟩⟩

/-- A closed term is unified with a pattern by matching it (a private helper; #564's and #566's
are private). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-- **Two terms of one generated type that unify have a common closed sorted instance** (support;
ledger S0.pres): the sorted groundings of the two halves of a unifier
(`SortOracle.subst_sortedGrounding_of_inT`), which send both terms to the projection of their
common image, a closed value. At a sort with one closed value too. No choice. -/
theorem exists_commonInstance {Γ Δ : SortCtx genSignature} {τ : CaseSort genSignature.Base}
    {t h : Term signature} (ht : InT genSignature Γ τ t) (hh : InT genSignature Δ τ h)
    (hu : LocalisedStellar.Unifiable t h) :
    ∃ v, IsValue genSignature τ v ∧ InstanceSet genSignature Γ t v ∧
      InstanceSet genSignature Δ h v := by
  obtain ⟨α, β, e⟩ := hu
  have hθ := SortOracle.gen.closedSorted_sortedGrounding
    (fun _ s _ => sortInhabited_gen s) (Γ := Γ) α
  have hθ' := SortOracle.gen.closedSorted_sortedGrounding
    (fun _ s _ => sortInhabited_gen s) (Γ := Δ) β
  refine ⟨_, isValue_subst_of_closedSorted hθ ht, ⟨_, hθ, rfl⟩, ⟨_, hθ', ?_⟩⟩
  rw [SortOracle.gen.subst_sortedGrounding_of_inT hh,
    SortOracle.gen.subst_sortedGrounding_of_inT ht, e]

/-- **A common instance unifies** (support; ledger S0.pres). No choice. -/
theorem unifiable_of_commonInstance {Γ Δ : SortCtx genSignature} {t h v : Term signature}
    (ht : InstanceSet genSignature Γ t v) (hh : InstanceSet genSignature Δ h v) :
    LocalisedStellar.Unifiable t h := by
  obtain ⟨θ, -, rfl⟩ := ht
  obtain ⟨θ', -, e⟩ := hh
  exact ⟨θ, θ', e.symm⟩

end Terms

/-! ## The split tests and the pole -/

section Tests

/-- **The consumers of a well-sorted family are an interface test at `{o : B}`** (support; ledger
S0.universe): typed and finite (`universeOne_familyConsumers`), and their rays, all `+`, are linked
with none of them. No choice. -/
theorem testUniverse_familyConsumers {B : CaseSort genSignature.Base} {G : GuardFamily genSignature}
    (hws : WellSortedFamily genSignature B G) :
    TestUniverse (Location.single (rootSite 1) B) (familyConsumers (rootSite 1) G) := by
  refine ⟨universeOne_familyConsumers hws, fun k p j q x y hx hy => ?_⟩
  intro hd
  obtain ⟨-, hk, hx'⟩ := rayRef_familyConsumers hx
  obtain ⟨-, hj, hy'⟩ := rayRef_familyConsumers hy
  rw [hx', hy'] at hd
  obtain ⟨b, ℓ, u, u', h1, h2, -⟩ := hd
  have e1 := (LocalisedStellar.siteRay_inj h1).1
  have e2 := (LocalisedStellar.siteRay_inj h2).1
  cases b <;> simp at e1 e2

/-- **Every split test is a test of the sequent, proved** (generated; ledger G0.roles, given S0.*;
the statement `splitTestAdmissible`): by `arrowSequentTests`, the point `[−i(c)]` being a closed
point of `⟦A⟧`'s basis (`caseType_of_basisPoints`) and the consumers of an exhaustive disjoint
split a co-point of `B` (G2′'s (⇐), `coPoints_of_shape`). Choice: through `coPoints_of_shape`. -/
theorem splitTestAdmissible_holds : splitTestAdmissible := by
  rintro A B _ ⟨c, G, hc, ⟨hne, hws, hdisj, hexh⟩, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) c, familyConsumers (rootSite 1) G, caseType_of_basisPoints ⟨c, hc, rfl⟩,
      ?_, rfl⟩
  exact coPoints_of_shape (testUniverse_familyConsumers hws)
    (.inr ⟨G, hne, hws, hdisj, hexh, LocalisedStellar.ErasedEquivalent.refl _⟩)

/-- **The regime's pole separates nothing at the split tests, proved** (generated; ledger G0.roles,
given S0.*; the statement `splitPoleConstant`): an arrow of the fragment is a member of
`⊢ A^⊥, B`, so it passes every sequent test under `P_sh` (`splitTestAdmissible_holds`). Choice:
through `splitTestAdmissible_holds`. -/
theorem splitPoleConstant_holds : splitPoleConstant :=
  fun A B _ hf X hX => hf.2.2 X (splitTestAdmissible_holds A B X hX)

end Tests

/-! ## The rays and the links at a split test -/

section Rays

variable {l : Cases} {c : Term signature} {G : GuardFamily genSignature}

/-- **The rays of `[−i(c)] ⊎ (H ⊎ ∅)`** (support; ledger S0.sequent): the point's at `(0, 0)` and
the consumer `s`'s at `(4s + 1, 0)`. No choice. -/
theorem rayRef_splitTest {j p : Nat} {x : Term signature}
    (h : (splitTest c G).rayRef j p = some x) :
    (j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (∃ s g, G[s]? = some g ∧ j = 4 * s + 1 ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  unfold splitTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rw [ite_eq_right hj, RawConstellation.rayRef_disjointUnion] at h
    by_cases hj' : j / 2 % 2 = 0
    · rw [ite_eq_left hj'] at h
      obtain ⟨rfl, hs, rfl⟩ := rayRef_familyConsumers h
      exact .inr ⟨j / 2 / 2, _, List.getElem?_eq_getElem hs, by omega, rfl, rfl⟩
    · rw [ite_eq_right hj'] at h
      simp [RawConstellation.rayRef, emptyConstellation] at h

/-- **The rays of a presentation's union with a split test, by kind** (support; ledger S0.sequent):
a guard `+i(gₖ)` at `(2k, 0)`, an output `−o(tₖ)` at `(2k, 1)`, the point `−i(c)` at `(1, 0)`, or a
consumer `+o(hₛ)` at `(8s + 3, 0)`. No choice. -/
theorem rayKind_splitUnion {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest c G)).rayRef k p = some x) :
    (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
      (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 1 ∧
        x = LocalisedStellar.siteRay false (rootSite 1) q.2) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (∃ s g, G[s]? = some g ∧ k = 8 * s + 3 ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_caseStars.mp h
    · exact .inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩)
  · rw [ite_eq_right hk] at h
    rcases rayRef_splitTest h with ⟨h0, hp, hx⟩ | ⟨s, g, hg, h1, hp, hx⟩
    · exact .inr (.inr (.inl ⟨by omega, hp, hx⟩))
    · exact .inr (.inr (.inr ⟨s, g, hg, by omega, hp, hx⟩))

/-- **The union's rays at a star of the presentation** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_even (k p : Nat) :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef (2 * k) p = (caseStars l).rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  congr 1
  omega

/-- **The union's point** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_point :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false (rootSite 0) c) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold splitTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  rfl

/-- **The union's consumer `s`** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_consumer {s : Nat} {g : SortCtx genSignature × Term signature}
    (hs : G[s]? = some g) :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef (8 * s + 3) 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold splitTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
    RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  have e : (8 * s + 3) / 2 / 2 / 2 = s := by omega
  rw [e]
  exact rayRef_familyConsumers_of_lt hlt

/-- **The stars of the union** (support; ledger S0.sequent): the presentation's at even indices
below twice its length, the point at `1` and the consumers at `8s + 3`. No choice. -/
theorem occurs_splitUnion {k : Nat}
    (h : (((caseStars l).disjointUnion (splitTest c G)) k).isSome) :
    (k % 2 = 0 ∧ k / 2 < l.length) ∨ k = 1 ∨ (∃ s, s < G.length ∧ k = 8 * s + 3) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, occurs_caseStars.mp h⟩
  · rw [ite_eq_right hk] at h
    unfold splitTest RawConstellation.disjointUnion at h
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_cons, List.length_nil] at this
      exact .inr (.inl (by omega))
    · rw [ite_eq_right hk'] at h
      by_cases hk'' : k / 2 / 2 % 2 = 0
      · rw [ite_eq_left hk''] at h
        have hs : k / 2 / 2 / 2 < G.length := occurs_familyConsumers.mp h
        exact .inr (.inr ⟨k / 2 / 2 / 2, hs, by omega⟩)
      · rw [ite_eq_right hk''] at h
        simp [emptyConstellation] at h

/-- **Every ray of the union is a site ray, so coloured** (support; ledger S0.exec). No choice. -/
theorem hasColour_splitUnion {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest c G)).rayRef k p = some x) :
    x.hasColour = true := by
  rcases rayKind_splitUnion h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ <;> rfl

/-- **At a split test, the links are the split links** (support; ledger S0.duality), for a selection
of both boundary sites' colours, plain cases, a plain `c` and plain guards: a guard with the point
when it unifies with `c`, and every output with every consumer whose guard it unifies with;
nothing else, two rays of one sign, or at two sites, never being linked. No choice. -/
theorem linkedRefs_splitUnion_iff {A : Bool → Nat → Prop} (hA : MatchesBoth A)
    (hl : ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2) (pc : PlainTerm c)
    (hG : ∀ g ∈ G, PlainTerm g.2) (a b : Nat × Nat) :
    ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A a b ↔
      SplitLink l c G a b ∨ SplitLink l c G b a := by
  have plain1 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.1 := fun hq => (hl _ (List.mem_of_getElem? hq)).1
  have plain2 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.2 := fun hq => (hl _ (List.mem_of_getElem? hq)).2
  have plainG : ∀ {s : Nat} {g : SortCtx genSignature × Term signature}, G[s]? = some g →
      PlainTerm g.2 := fun hg => hG _ (List.mem_of_getElem? hg)
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k₁, p₁⟩ := a
    obtain ⟨k₂, p₂⟩ := b
    rcases rayKind_splitUnion hx with ⟨j, q, hq, rfl, rfl, rfl⟩ | ⟨j, q, hq, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨s, g, hg, rfl, rfl, rfl⟩ <;>
      rcases rayKind_splitUnion hy with ⟨j', q', hq', rfl, rfl, rfl⟩ |
        ⟨j', q', hq', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s', g', hg', rfl, rfl, rfl⟩
    -- a guard
    · exact absurd hd (not_dual_sameSign (plain1 hq) (plain1 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plain2 hq') s01)
    · exact .inl (.inl ⟨j, ⟨q, hq, ((dual_siteRay_iff_at (plain1 hq) pc).mp hd).2.2.2.2⟩,
        rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plainG hg') s01)
    -- an output
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) (plain1 hq') s01.symm)
    · exact absurd hd (not_dual_sameSign (plain2 hq) (plain2 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) pc s01.symm)
    · exact .inl (.inr ⟨j, s', ⟨q, g', hq, hg',
        ((dual_siteRay_iff_at (plain2 hq) (plainG hg')).mp hd).2.2.2.2⟩, rfl, rfl⟩)
    -- the point
    · exact .inr (.inl ⟨j', ⟨q', hq', ((dual_siteRay_iff_at (plain1 hq') pc).mp hd.symm
        ).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne pc (plain2 hq') s01)
    · exact absurd hd (not_dual_sameSign pc pc)
    · exact absurd hd (not_dual_of_site_ne pc (plainG hg') s01)
    -- a consumer
    · exact absurd hd (not_dual_of_site_ne (plainG hg) (plain1 hq') s01.symm)
    · exact .inr (.inr ⟨j', s, ⟨q', g, hq', hg,
        ((dual_siteRay_iff_at (plain2 hq') (plainG hg)).mp hd.symm).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plainG hg) pc s01.symm)
    · exact absurd hd (not_dual_sameSign (plainG hg) (plainG hg'))
  · have guard : ∀ {j q}, l[j]? = some q → LocalisedStellar.Unifiable q.1 c →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A (2 * j, 0) (1, 0) :=
      fun hq hu => ⟨_, _, (rayRef_splitUnion_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inl ⟨rfl, rfl⟩⟩), rayRef_splitUnion_point,
        (dual_siteRay_iff_at (plain1 hq) pc).mpr ⟨hA.1.1, hA.1.2, rfl, rfl, hu⟩⟩
    have output : ∀ {j s}, OutputMeets l G j s →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A (2 * j, 1) (8 * s + 3, 0) := by
      rintro j s ⟨q, g, hq, hg, hu⟩
      exact ⟨_, _, (rayRef_splitUnion_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inr ⟨rfl, rfl⟩⟩), rayRef_splitUnion_consumer hg,
        (dual_siteRay_iff_at (plain2 hq) (plainG hg)).mpr ⟨hA.2.2, hA.2.1, rfl, rfl, hu⟩⟩
    have symm : ∀ {a b}, ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A a b →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A b a :=
      fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
    unfold SplitLink
    rintro ((⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨j, s, hm, rfl, rfl⟩) |
      (⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨j, s, hm, rfl, rfl⟩))
    · exact guard hq hu
    · exact output hm
    · exact symm (guard hq hu)
    · exact symm (output hm)

end Rays

/-! ## Scoped terms: one scope, and a principal unifier

A principal solution of a diagram's problem, its scopes merged into one vertex by the code
`ScopeCode.forFin`, is again principal (`mergedSolution`), so the actualisation sits at one vertex
and #564's `rayInjectiveExecution_of_actualisation` reads the entry. Its two halves at the two ends
of one link, reified, are a principal unifier of their payloads (`PrincipalUnifier`). -/

section Scoped

/-- The scoped form of a term forgets back to the term (a private helper). -/
private theorem forget_fromTerm {V : Type} (w : V) (t : Term signature) :
    ScopedTerm.forget (ScopedTerm.fromTerm w t) = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.fromTerm w (args i))) = _
      exact congrArg (Term.app head) (funext ih)

/-- Reifying a substituted term at one vertex (a private helper). -/
private theorem toSource_subst_fromTerm {n : Nat} (θ : Fin n → Nat → ScopedTerm signature (Fin n))
    (w : Fin n) (t : Term signature) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm w t)).toSource (ScopeCode.forFin n) =
      Term.subst (fun x => (θ w x).toSource (ScopeCode.forFin n)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i))).toSource _) = _
      exact congrArg (Term.app head) (funext ih)

/-- Forgetting a substituted scoped term, through its reification (a private helper). -/
private theorem forget_subst_toSource {n : Nat} (hn : 0 < n)
    (μ : Fin n → Nat → ScopedTerm signature (Fin n)) (s : ScopedTerm signature (Fin n)) :
    ScopedTerm.forget (ScopedTerm.subst μ s) =
      Term.subst (fun k => ScopedTerm.forget
        (μ (ScopeCode.forFinDecode n hn k).1 (ScopeCode.forFinDecode n hn k).2))
        (s.toSource (ScopeCode.forFin n)) := by
  induction s with
  | var w z =>
      show ScopedTerm.forget (μ w z) = ScopedTerm.forget
        (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w z)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w z)).2)
      rw [ScopeCode.forFinDecode_encode]
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.subst μ (args i))) =
        Term.app head (fun i => Term.subst _ ((args i).toSource _))
      exact congrArg (Term.app head) (funext ih)

/-- Merging every scope into the vertex `o` is reifying there (a private helper). -/
private theorem subst_merge {n : Nat} (o : Fin n) (s : ScopedTerm signature (Fin n)) :
    ScopedTerm.subst (fun w z => ScopedTerm.var o ((ScopeCode.forFin n).encode w z)) s =
      ScopedTerm.fromTerm o (s.toSource (ScopeCode.forFin n)) := by
  induction s with
  | var w z => rfl
  | app head args ih =>
      change ScopedTerm.app head _ = ScopedTerm.app head _
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **A principal solution with every value at one vertex** (a private helper): `u` followed by the
merging of every scope into `o`, which the decoding of `ScopeCode.forFin` undoes, so it is again
principal. -/
private def mergedSolution {Ψ : Constellation signature} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} (u : δ.PrincipalProblemSolution) (o : Fin δ.graph.vertexCount) :
    δ.PrincipalProblemSolution where
  substitution := fun w x =>
    ScopedTerm.fromTerm o ((u.substitution w x).toSource (ScopeCode.forFin _))
  solves := fun e => by
    have key : ∀ t, ScopedTerm.subst (fun w x =>
        ScopedTerm.fromTerm o ((u.substitution w x).toSource (ScopeCode.forFin _))) t =
        ScopedTerm.subst (fun w z => ScopedTerm.var o ((ScopeCode.forFin _).encode w z))
          (ScopedTerm.subst u.substitution t) := fun t => by
      rw [ScopedTerm.subst_comp]
      exact congrArg (ScopedTerm.subst · t) (funext fun w => funext fun x =>
        (subst_merge o _).symm)
    have h := u.solves e
    show ScopedTerm.subst _ (δ.underlyingEquation e).lhs =
      ScopedTerm.subst _ (δ.underlyingEquation e).rhs
    rw [key, key]
    exact congrArg _ h
  principal := fun η hη => by
    obtain ⟨μ, hμ⟩ := u.principal η hη
    have hn : 0 < δ.graph.vertexCount := Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt
    refine ⟨fun _ k => μ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2,
      fun w x => ?_⟩
    rw [hμ w x, ← subst_merge o, ScopedTerm.subst_comp]
    refine congrArg (ScopedTerm.subst · _) (funext fun w' => funext fun z => ?_)
    show μ w' z = μ (ScopeCode.forFinDecode _ hn ((ScopeCode.forFin _).encode w' z)).1
      (ScopeCode.forFinDecode _ hn ((ScopeCode.forFin _).encode w' z)).2
    rw [ScopeCode.forFinDecode_encode]

end Scoped

/-! ## Classes around one link: the leg

The leg of a link from the reference `(i, qL)` to the one-ray star `j`: its class, with every class
that has that link equal to it (#561's embedding argument), and its entry, the free ray
instantiated by a principal unifier of the two payloads. #564's leg lemmas ask the linked ray to
have one partner, which fails at a split test, where an output meets several consumers; here the
uniqueness is stated for the classes with the link, and the entry is read off a principal solution
for any payloads. The private helpers copy #564's, private there. -/

section Leg

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- The graph with two vertices and one edge, from the first to the second. -/
private abbrev legGraph : FiniteMultigraph := ⟨2, 1, fun _ => 0, fun _ => 1⟩

private theorem legGraph_connected : legGraph.Connected := by
  refine ⟨by decide, fun u w => ?_⟩
  have h : ∀ x : Fin 2, FiniteMultigraph.Walk legGraph 0 x := fun x => match x with
    | ⟨0, _⟩ => .refl _
    | ⟨1, _⟩ => .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact (h u).symm.trans (h w)

private theorem legGraph_edge_eq (f g : Fin legGraph.edgeCount) : f = g :=
  Fin.ext (by
    have hf : f.val < 1 := f.isLt
    have hg : g.val < 1 := g.isLt
    omega)

/-- The leg's labels: the source and the target of its link. -/
private def legLabel (i j : Nat) : Fin 2 → Nat
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

private theorem legLabel_getElem {i j : Nat} (k : Fin 2) :
    [i, j][k.val]? = some (legLabel i j k) :=
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The diagram of one link `e`, presented on `R` (a private helper). -/
private def legPresented (e : DependencyEdge R A) : PresentedDiagram R A where
  presentation :=
    { graph := legGraph
      map :=
        { vertex := legLabel e.source e.target
          vertexDefined := fun k => match k with
            | ⟨0, _⟩ => by
                show (R e.source).isSome = true
                rw [e.left.found]
                rfl
            | ⟨1, _⟩ => by
                show (R e.target).isSome = true
                rw [e.right.found]
                rfl
          edge := fun _ => e
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := legGraph_connected
  rayLinksSimple :=
    ⟨fun _ h => Nat.zero_ne_one (congrArg (fun p => p.vertex.val) h),
      fun f g hfg => absurd (legGraph_edge_eq f g) hfg⟩

/-- The leg's vertices in another diagram (a private helper). -/
private def legVertices {n : Nat} (u w : Fin n) : Fin 2 → Fin n
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w

/-- The leg's embedding into a diagram with the same link (a private helper): its source to `u`,
its target to `w`, its edge to `a`. -/
private def legEmbedding {i j qL : Nat} (hij : i ≠ j) {e : DependencyEdge R A}
    (hs : e.source = i) (htg : e.target = j) (hl : e.left.index.val = qL)
    (hrr : e.right.index.val = 0) {ε : PresentedDiagram R A}
    (u w : Fin ε.presentation.graph.vertexCount) (a : Fin ε.presentation.graph.edgeCount)
    (hu : ε.presentation.map.vertex u = i) (hw : ε.presentation.map.vertex w = j)
    (ha : SameUndirectedLink (⟨u, qL⟩ : RayPort ε.presentation.graph) ⟨w, 0⟩
      (ε.presentation.leftPort a) (ε.presentation.rightPort a)) :
    DiagramEmbedding (presentedDiagramOver (legPresented e)) (presentedDiagramOver ε) :=
  have hvl : ∀ k : Fin 2, ε.presentation.map.vertex (legVertices u w k) = legLabel i j k :=
    fun k => match k with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hw
  have hlab : ∀ k : Fin 2, (legPresented e).presentation.map.vertex k = legLabel i j k :=
    fun k => match k with
      | ⟨0, _⟩ => hs
      | ⟨1, _⟩ => htg
  { vertex :=
      { forward := legVertices u w
        injective := fun k k' h => by
          have e := (hvl k).symm.trans ((congrArg ε.presentation.map.vertex h).trans (hvl k'))
          match k, k', e with
          | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
          | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
          | ⟨0, _⟩, ⟨1, _⟩, e => exact absurd e hij
          | ⟨1, _⟩, ⟨0, _⟩, e => exact absurd e.symm hij }
    edge :=
      { forward := fun _ => a
        injective := fun f g _ => legGraph_edge_eq f g }
    starLabel := fun k => (hlab k).trans (hvl k).symm
    rayLink := fun _ => by
      show SameUndirectedLink (⟨u, e.left.index.val⟩ : RayPort ε.presentation.graph)
        ⟨w, e.right.index.val⟩ _ _
      rw [hl, hrr]
      exact ha }

/-- Correctness from one substitution per vertex (a private helper; #564's is private). -/
private theorem correct_of_vertexSubst {δ : PresentedDiagram R A}
    (θ : Fin (presentedDiagramOver δ).graph.vertexCount → Nat → Term signature)
    (h : ∀ e, Term.subst (θ ((presentedDiagramOver δ).graph.source e))
        (Term.underlying ((presentedDiagramOver δ).diagram.presentation.map.edge e).left.value) =
      Term.subst (θ ((presentedDiagramOver δ).graph.target e))
        (Term.underlying ((presentedDiagramOver δ).diagram.presentation.map.edge e).right.value)) :
    (presentedDiagramOver δ).correct2022 := by
  let δ' := presentedDiagramOver δ
  refine ⟨fun w x => ScopedTerm.fromTerm ⟨0, δ'.diagram.connected.1⟩ (θ w x), fun e => ?_⟩
  change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
    ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
  rw [ScopedTerm.subst_fromTerm_fromTerm θ, ScopedTerm.subst_fromTerm_fromTerm θ]
  exact congrArg _ (h e)

/-- A class's representative on `R` uses every linkable port (a private helper; #561's and #564's
are private). -/
private theorem onRaw_sealed (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∀ p, ¬ PortIncident (presentedDiagramOver d.onRaw) p →
      ¬ (presentedDiagramOver d.onRaw).Linkable p :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

/-- The colour-erased site ray (a private helper; #564's is private). -/
private theorem underlying_siteRay (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.underlying (LocalisedStellar.siteRay b ℓ t) = Term.app (.plain ℓ.colour) fun _ => t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]

/-- **The leg of a link, its entry from a principal unifier, and every class with that link**
(support; ledger S0.exec): for a link from the reference `(i, qL)`, a site ray `±ℓ(t)`, to the
one-ray star `j`, whose ray is `∓ℓ(h)`, with `t` and `h` plain and unifiable, and the star `i`'s
other ray `±ℓ'(g)`, at `qF`, linked to nothing, the diagram of the link is a correct saturated class
on `[i, j]` with one edge; every class with a vertex at `i` linked at `qL` to a vertex at `j` is
it, by #561's embedding argument (`sourceDiagram_eq_of_embedding`); and for every `hMGU` its entry
is `[±ℓ'(gσ)]` for a principal unifier `σ` of `t` and `h`, read off a principal solution of the
link, merged into one scope (`mergedSolution`, `rayInjectiveExecution_of_actualisation`). At a split
test, an unmatched star's leg to a consumer, whose entry is its guard ray instantiated; at a typed
point, a matched star's leg to the point, whose entry is its output instantiated. Choice: through
the class carrier, the embedding argument and the principal solution that `hMGU` gives. -/
theorem exists_legClassAt {i j qL qF : Nat} (hij : i ≠ j) (hq : qL ≠ qF)
    (hlink : R.LinkedRefs A (i, qL) (j, 0)) (hfree : ∀ b, ¬ R.LinkedRefs A (i, qF) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = qL ∨ p = qF) ∧ (k = j → p = 0))
    {bL bF : Bool} {ℓL ℓF : StableSite} {t h g : Term signature} (pt : PlainTerm t)
    (ph : PlainTerm h) (hx : R.rayRef i qL = some (LocalisedStellar.siteRay bL ℓL t))
    (hy : R.rayRef j 0 = some (LocalisedStellar.siteRay (!bL) ℓL h))
    (hz : R.rayRef i qF = some (LocalisedStellar.siteRay bF ℓF g))
    (hu : LocalisedStellar.Unifiable t h) :
    ∃ cl : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars cl [i, j] 1 ∧
      (∀ hMGU : HMGU, ∃ σ ρ, PrincipalUnifier t h σ ρ ∧
        rayInjectiveExecution hMGU cl =
          Quotient.mk _ (unaryStar (LocalisedStellar.siteRay bF ℓF (Term.subst σ g)))) ∧
      ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A)
        (u w : Fin d.onRaw.presentation.graph.vertexCount)
        (a : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = i → d.onRaw.presentation.map.vertex w = j →
        SameUndirectedLink (⟨u, qL⟩ : RayPort d.onRaw.presentation.graph) ⟨w, 0⟩
          (d.onRaw.presentation.leftPort a) (d.onRaw.presentation.rightPort a) → d = cl := by
  obtain ⟨e, hs, htg, hl, hr⟩ := exists_edge_of_linkedRefs hlink
  let D := legPresented e
  let δ := presentedDiagramOver D
  have hi : DiagramRayInjective δ := fun _ f g _ _ => legGraph_edge_eq f g
  have hlab : ∀ k : Fin 2, D.presentation.map.vertex k = legLabel i j k := fun k => match k with
    | ⟨0, _⟩ => hs
    | ⟨1, _⟩ => htg
  have hports : ∀ p : RayPort legGraph, PortIncident δ p ↔ p = ⟨0, qL⟩ ∨ p = ⟨1, 0⟩ := by
    intro p
    have hl' : δ.diagram.presentation.leftPort (0 : Fin 1) = (⟨0, qL⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hl
    have hr' : δ.diagram.presentation.rightPort (0 : Fin 1) = (⟨1, 0⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hr
    constructor
    · rintro ⟨f, hf | hf⟩
      · rw [legGraph_edge_eq f 0, hl'] at hf
        exact .inl hf.symm
      · rw [legGraph_edge_eq f 0, hr'] at hf
        exact .inr hf.symm
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 1), .inl hl'⟩
      · exact ⟨(0 : Fin 1), .inr hr'⟩
  have hpos : ∀ (k : Fin 2) (q : Nat) (x : Term signature),
      R.rayRef (legLabel i j k) q = some x →
        (legLabel i j k = i ∧ k.val = 0 ∧ (q = qL ∨ q = qF)) ∨ (k.val = 1 ∧ q = 0) :=
    fun k q x h => match k, h with
      | ⟨0, _⟩, h => .inl ⟨rfl, rfl, (hrays _ _ _ h).1 rfl⟩
      | ⟨1, _⟩, h => .inr ⟨rfl, (hrays _ _ _ h).2 rfl⟩
  have hray : ∀ (pv : Fin legGraph.vertexCount) (pp : Nat) (x : Term signature),
      δ.raw.rayRef (δ.diagram.presentation.map.vertex pv) pp = some x →
        R.rayRef (legLabel i j pv) pp = some x := fun pv pp x h => by
    have h' : R.rayRef (D.presentation.map.vertex pv) pp = some x := h
    rw [hlab pv] at h'
    exact h'
  have hseal : ∀ p, ¬ PortIncident δ p → ¬ δ.Linkable p := by
    rintro ⟨pv, pp⟩ hni hlk
    obtain ⟨b, x, y, hx, hy, hd⟩ := linkedRefs_of_linkable hlk
    have hx' := hray pv pp x hx
    rcases hpos pv pp x hx' with ⟨hli, hv0, hp | hp⟩ | ⟨hv1, hp⟩
    · refine hni ((hports _).mpr (.inl ?_))
      rw [hp]
      exact congrArg (fun k => (⟨k, qL⟩ : RayPort legGraph)) (Fin.ext hv0)
    · rw [hli, hp] at hx'
      exact hfree b ⟨x, y, hx', hy, hd⟩
    · refine hni ((hports _).mpr (.inr ?_))
      rw [hp]
      exact congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph)) (Fin.ext hv1)
  have hsat := rayInjectiveSaturated_of_not_linkable δ hi hseal
  obtain ⟨r0, hr0, hr0v⟩ := RawConstellation.exists_ray_of_rayRef hz
  have hfreeP : FreePort δ (⟨0, qF⟩ : RayPort legGraph) := by
    refine ⟨portAvailable_of_ray δ (⟨0, qF⟩ : RayPort legGraph) (r0.castOcc hs.symm) hr0,
      fun h => ?_⟩
    rcases (hports _).mp h with h | h
    · exact hq (congrArg RayPort.position h).symm
    · exact Nat.zero_ne_one (congrArg (fun p => p.vertex.val) h)
  have honly : ∀ p : RayPort legGraph, FreePort δ p → p = ⟨0, qF⟩ := by
    rintro ⟨pv, pp⟩ ⟨hav, hni⟩
    obtain ⟨r', hr'⟩ := δ.rawRayAtAvailablePort ⟨pv, pp⟩ hav
    have hx : R.rayRef (legLabel i j pv) pp = some r'.value := by
      have h := r'.rayRef_eq
      rw [show r'.index.val = pp from hr'] at h
      exact hray pv pp _ h
    rcases hpos pv pp _ hx with ⟨-, hv0, hp | hp⟩ | ⟨hv1, hp⟩
    · refine absurd ((hports _).mpr (.inl ?_)) hni
      rw [hp]
      exact congrArg (fun k => (⟨k, qL⟩ : RayPort legGraph)) (Fin.ext hv0)
    · rw [hp]
      exact congrArg (fun k => (⟨k, qF⟩ : RayPort legGraph)) (Fin.ext hv0)
    · refine absurd ((hports _).mpr (.inr ?_)) hni
      rw [hp]
      exact congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph)) (Fin.ext hv1)
  let ord : IndexBijection (Fin 1) {p : RayPort δ.graph // FreePort δ p} :=
    { forward := fun _ => ⟨(⟨0, qF⟩ : RayPort legGraph), hfreeP⟩
      backward := fun _ => 0
      leftInv := fun k => Fin.ext (by
        have hk : k.val < 1 := k.isLt
        show 0 = k.val
        omega)
      rightInv := fun p => Subtype.ext (honly p.val p.property).symm }
  have hval : ∀ k, δ.freeRayValue (ord.forward k) = LocalisedStellar.siteRay bF ℓF g := fun _ =>
    (DiagramOver.freeRayValue_eq δ (ord.forward 0) (r0.castOcc hs.symm) hr0).trans hr0v
  have hel : e.left.value = LocalisedStellar.siteRay bL ℓL t :=
    LocalisedStellar.value_of_rayRef e.left (a := (i, qL)) (Prod.ext hs hl) hx
  have her : e.right.value = LocalisedStellar.siteRay (!bL) ℓL h :=
    LocalisedStellar.value_of_rayRef e.right (a := (j, 0)) (Prod.ext htg hr) hy
  obtain ⟨α, β, hαβ⟩ := hu
  have hc : δ.correct2022 := correct_of_vertexSubst
    (fun v => if v.val = 0 then α else β) fun _ => by
      show Term.subst α (Term.underlying e.left.value) =
        Term.subst β (Term.underlying e.right.value)
      rw [hel, her, underlying_siteRay _ _ pt, underlying_siteRay _ _ ph]
      show Term.app _ (fun _ => Term.subst α t) = Term.app _ (fun _ => Term.subst β h)
      rw [hαβ]
  refine ⟨⟨⟨sourceDiagramOf δ, hi⟩, hsat, hc⟩, ⟨δ, rfl, rfl, rfl, fun k => ?_⟩, fun hMGU => ?_,
    fun d u w a hu hw ha => ?_⟩
  · show [i, j][k.val]? = some (D.presentation.map.vertex k)
    rw [hlab k]
    exact legLabel_getElem k
  · let v₀ : Fin δ.graph.vertexCount := ⟨0, Nat.zero_lt_two⟩
    let v₁ : Fin δ.graph.vertexCount := ⟨1, Nat.one_lt_two⟩
    let e₀ : Fin δ.graph.edgeCount := ⟨0, Nat.one_pos⟩
    obtain ⟨u₀⟩ := δ.principalProblemSolution_exists_of_singleMGU hc (hMGU _)
    have heq : ∀ η : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount),
        ScopedEquation.Satisfied η (δ.underlyingEquation e₀) ↔
          ScopedTerm.subst η (ScopedTerm.fromTerm v₀
              (Term.underlying (LocalisedStellar.siteRay bL ℓL t))) =
            ScopedTerm.subst η (ScopedTerm.fromTerm v₁
              (Term.underlying (LocalisedStellar.siteRay (!bL) ℓL h))) := by
      intro η
      show ScopedTerm.subst η (ScopedTerm.fromTerm v₀ (Term.underlying e.left.value)) =
          ScopedTerm.subst η (ScopedTerm.fromTerm v₁ (Term.underlying e.right.value)) ↔ _
      rw [hel, her]
    refine ⟨fun x => (u₀.substitution v₀ x).toSource (ScopeCode.forFin _),
      fun y => (u₀.substitution v₁ y).toSource (ScopeCode.forFin _), ⟨?_, fun σ' ρ' h' => ?_⟩, ?_⟩
    · have h0 := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) ((heq _).mp (u₀.solves e₀))
      rw [toSource_subst_fromTerm, toSource_subst_fromTerm, underlying_siteRay _ _ pt,
        underlying_siteRay _ _ ph] at h0
      injection h0 with _ h1
      exact congrFun h1 ⟨0, LocalisedStellar.arity_site ℓL⟩
    · let θ : Fin δ.graph.vertexCount → Nat → Term signature := fun v =>
        if v.val = 0 then σ' else ρ'
      have hsol : ∀ f, ScopedEquation.Satisfied (fun v x => ScopedTerm.fromTerm v₀ (θ v x))
          (δ.underlyingEquation f) := fun f => by
        rw [legGraph_edge_eq f e₀, heq, ScopedTerm.subst_fromTerm_fromTerm,
          ScopedTerm.subst_fromTerm_fromTerm, underlying_siteRay _ _ pt, underlying_siteRay _ _ ph]
        show ScopedTerm.fromTerm v₀ (Term.app _ (fun _ => Term.subst σ' t)) =
          ScopedTerm.fromTerm v₀ (Term.app _ (fun _ => Term.subst ρ' h))
        rw [h']
      obtain ⟨μ, hμ⟩ := u₀.principal _ hsol
      have hn : 0 < δ.graph.vertexCount := Nat.zero_lt_two
      refine ⟨fun k => ScopedTerm.forget
        (μ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2), fun x => ?_,
        fun y => ?_⟩
      · have h1 : ScopedTerm.forget (ScopedTerm.fromTerm v₀ (θ v₀ x)) =
            ScopedTerm.forget (ScopedTerm.subst μ (u₀.substitution v₀ x)) :=
          congrArg ScopedTerm.forget (hμ v₀ x)
        rw [forget_fromTerm, forget_subst_toSource hn] at h1
        exact h1
      · have h1 : ScopedTerm.forget (ScopedTerm.fromTerm v₀ (θ v₁ y)) =
            ScopedTerm.forget (ScopedTerm.subst μ (u₀.substitution v₁ y)) :=
          congrArg ScopedTerm.forget (hμ v₁ y)
        rw [forget_fromTerm, forget_subst_toSource hn] at h1
        exact h1
    · refine rayInjectiveExecution_of_actualisation hMGU δ rfl (mergedSolution u₀ v₀) v₀
        (fun _ => LocalisedStellar.siteRay bF ℓF
          (Term.subst (fun x => (u₀.substitution v₀ x).toSource (ScopeCode.forFin _)) g))
        ord fun k => ?_
      show ScopedTerm.subst (mergedSolution u₀ v₀).substitution (δ.freeRayTerm (ord.forward k)) = _
      rw [DiagramOver.freeRayTerm_eq_freeRayValue, hval k]
      exact ScopedTerm.subst_fromTerm_fromTerm
        (fun w x => (u₀.substitution w x).toSource (ScopeCode.forFin _)) v₀ v₀ _
  · have h := sourceDiagram_eq_of_embedding (legEmbedding hij hs htg hl hr u w a hu hw ha)
      d.onRaw_rayInjective hseal
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

end Leg

/-! ## Classes around one star: the fork, given its two links

#564's fork asks each of the centre's rays to have one partner, which fails at a split test, where
the matched star's output may meet several consumers. Here the fork is given by its two links, and
the uniqueness is stated for the classes with both links; that a class with another consumer is
not correct is read off its own solution (`forget_solves_link`). The private helpers copy #564's,
private there. -/

section Fork

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- The graph with three vertices and two edges, from the first vertex to each of the others. -/
private abbrev forkGraph : FiniteMultigraph := ⟨3, 2, fun _ => 0, Fin.succ⟩

private theorem forkGraph_connected : forkGraph.Connected := by
  refine ⟨by decide, fun u w => ?_⟩
  have h : ∀ x : Fin 3, FiniteMultigraph.Walk forkGraph 0 x := fun x => match x with
    | ⟨0, _⟩ => .refl _
    | ⟨1, _⟩ => .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    | ⟨2, _⟩ => .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact (h u).symm.trans (h w)

/-- The fork's labels: the centre `a` and the leaves `b` and `c`. -/
private def forkLabel (a b c : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem forkLabel_injective {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {i j : Fin 3} (h : forkLabel a b c i = forkLabel a b c j) : i = j := by
  match i, j, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, h => exact absurd h hab
  | ⟨0, _⟩, ⟨2, _⟩, h => exact absurd h hac
  | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h.symm hab
  | ⟨1, _⟩, ⟨2, _⟩, h => exact absurd h hbc
  | ⟨2, _⟩, ⟨0, _⟩, h => exact absurd h.symm hac
  | ⟨2, _⟩, ⟨1, _⟩, h => exact absurd h.symm hbc

/-- The fork's edges: the first link, then the second. -/
private def forkEdge (e₀ e₁ : DependencyEdge R A) : Fin 2 → DependencyEdge R A
  | ⟨0, _⟩ => e₀
  | ⟨1, _⟩ => e₁

private theorem forkEdge_left (e₀ e₁ : DependencyEdge R A) (h₀l : e₀.left.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (e : Fin 2) : (forkEdge e₀ e₁ e).left.index.val = e.val := by
  match e with
  | ⟨0, _⟩ => exact h₀l
  | ⟨1, _⟩ => exact h₁l

/-- The fork, presented on `R` (a private helper): the centre `a`, linked by `e₀` from its ray `0`
to the star `b`, and by `e₁` from its ray `1` to the star `c`. -/
private def forkPresented {a b c : Nat} (e₀ e₁ : DependencyEdge R A) (h₀s : e₀.source = a)
    (h₀t : e₀.target = b) (h₁s : e₁.source = a) (h₁t : e₁.target = c) : PresentedDiagram R A where
  presentation :=
    { graph := forkGraph
      map :=
        { vertex := forkLabel a b c
          vertexDefined := fun k => match k with
            | ⟨0, _⟩ => by
                show (R a).isSome = true
                rw [← h₀s, e₀.left.found]
                rfl
            | ⟨1, _⟩ => by
                show (R b).isSome = true
                rw [← h₀t, e₀.right.found]
                rfl
            | ⟨2, _⟩ => by
                show (R c).isSome = true
                rw [← h₁t, e₁.right.found]
                rfl
          edge := forkEdge e₀ e₁
          preservesSource := fun e => match e with
            | ⟨0, _⟩ => h₀s
            | ⟨1, _⟩ => h₁s
          preservesTarget := fun e => match e with
            | ⟨0, _⟩ => h₀t
            | ⟨1, _⟩ => h₁t } }
  connected := forkGraph_connected
  rayLinksSimple :=
    ⟨fun e h => Fin.succ_ne_zero e (congrArg RayPort.vertex h).symm, fun e f hef h => by
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hef (Fin.succ_inj.mp (congrArg RayPort.vertex h))
      · exact Fin.succ_ne_zero f (congrArg RayPort.vertex h).symm⟩

section ForkFacts

variable {a b c : Nat} {e₀ e₁ : DependencyEdge R A} {h₀s : e₀.source = a} {h₀t : e₀.target = b}
  {h₁s : e₁.source = a} {h₁t : e₁.target = c}

/-- The fork is ray-injective (a private helper). -/
private theorem fork_rayInjective (h₀l : e₀.left.index.val = 0) (h₁l : e₁.left.index.val = 1) :
    DiagramRayInjective (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)) := by
  intro p e f he hf
  have key := forkEdge_left e₀ e₁ h₀l h₁l
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Fin.ext ((key e).symm.trans
      ((congrArg RayPort.position (he.trans hf.symm)).trans (key f)))
  · exact absurd (congrArg RayPort.vertex (he.trans hf.symm)) (Fin.succ_ne_zero f).symm
  · exact absurd (congrArg RayPort.vertex (he.trans hf.symm)) (Fin.succ_ne_zero e)
  · exact Fin.succ_inj.mp (congrArg RayPort.vertex (he.trans hf.symm))

/-- The fork uses every port of its three stars (a private helper). -/
private theorem fork_closed (h₀l : e₀.left.index.val = 0) (h₀r : e₀.right.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (h₁r : e₁.right.index.val = 0)
    (hrays : ∀ k p x, R.rayRef k p = some x →
      (k = a → p = 0 ∨ p = 1) ∧ (k = b → p = 0) ∧ (k = c → p = 0)) :
    DiagramClosed (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)) := by
  have key : ∀ (k : Fin 3) (pp : Nat) (x : Term signature),
      R.rayRef (forkLabel a b c k) pp = some x →
        PortIncident (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)) ⟨k, pp⟩ := by
    intro k pp x hrr
    match k, hrr with
    | ⟨0, _⟩, hrr =>
        rcases (hrays _ _ _ hrr).1 rfl with rfl | rfl
        · exact ⟨(0 : Fin 2), .inl (congrArg (RayPort.mk _) h₀l)⟩
        · exact ⟨(1 : Fin 2), .inl (congrArg (RayPort.mk _) h₁l)⟩
    | ⟨1, _⟩, hrr =>
        obtain rfl := (hrays _ _ _ hrr).2.1 rfl
        exact ⟨(0 : Fin 2), .inr (congrArg (RayPort.mk _) h₀r)⟩
    | ⟨2, _⟩, hrr =>
        obtain rfl := (hrays _ _ _ hrr).2.2 rfl
        exact ⟨(1 : Fin 2), .inr (congrArg (RayPort.mk _) h₁r)⟩
  rintro ⟨⟨pv, pp⟩, hav, hni⟩
  obtain ⟨r, hr⟩ :=
    (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)).rawRayAtAvailablePort ⟨pv, pp⟩ hav
  have hrr : R.rayRef (forkLabel a b c pv) pp = some r.value := by
    have h := r.rayRef_eq
    rw [show r.index.val = pp from hr] at h
    exact h
  exact hni (key pv pp _ hrr)

end ForkFacts

/-- The fork's vertices in another diagram (a private helper). -/
private def forkVertices {n : Nat} (u w₁ w₃ : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w₁
  | ⟨2, _⟩ => w₃

/-- The fork's edges in another diagram (a private helper). -/
private def forkEdges {m : Nat} (a₀ a₁ : Fin m) : Fin 2 → Fin m
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

/-- The fork's embedding into a diagram with the same three stars and two links (a private
helper). -/
private def forkEmbedding {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e₀ e₁ : DependencyEdge R A} {h₀s : e₀.source = a} {h₀t : e₀.target = b}
    {h₁s : e₁.source = a} {h₁t : e₁.target = c}
    (h₀l : e₀.left.index.val = 0) (h₀r : e₀.right.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (h₁r : e₁.right.index.val = 0) {ε : PresentedDiagram R A}
    (u w₁ w₃ : Fin ε.presentation.graph.vertexCount)
    (a₀ a₁ : Fin ε.presentation.graph.edgeCount)
    (hu : ε.presentation.map.vertex u = a) (hw₁ : ε.presentation.map.vertex w₁ = b)
    (hw₃ : ε.presentation.map.vertex w₃ = c)
    (ha₀ : SameUndirectedLink (⟨u, 0⟩ : RayPort ε.presentation.graph) ⟨w₁, 0⟩
      (ε.presentation.leftPort a₀) (ε.presentation.rightPort a₀))
    (ha₁ : SameUndirectedLink (⟨u, 1⟩ : RayPort ε.presentation.graph) ⟨w₃, 0⟩
      (ε.presentation.leftPort a₁) (ε.presentation.rightPort a₁)) :
    DiagramEmbedding (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t))
      (presentedDiagramOver ε) :=
  have hl : ∀ k : Fin 3, ε.presentation.map.vertex (forkVertices u w₁ w₃ k) = forkLabel a b c k :=
    fun k => match k with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hw₁
      | ⟨2, _⟩ => hw₃
  have hne : a₀ ≠ a₁ := fun h => by
    rw [h] at ha₀
    have h01 : (⟨u, 0⟩ : RayPort ε.presentation.graph) ≠ ⟨u, 1⟩ :=
      fun e => Nat.zero_ne_one (congrArg RayPort.position e)
    have hu3 : (⟨u, 0⟩ : RayPort ε.presentation.graph) ≠ ⟨w₃, 0⟩ := fun e =>
      hac (hu.symm.trans ((congrArg ε.presentation.map.vertex (congrArg RayPort.vertex e)).trans
        hw₃))
    rcases ha₀ with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rcases ha₁ with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact h01 (h0.trans h1.symm)
    · exact hu3 (h0.trans h3.symm)
    · exact hu3 (h0.trans h3.symm)
    · exact h01 (h0.trans h1.symm)
  { vertex :=
      { forward := forkVertices u w₁ w₃
        injective := fun i j h => forkLabel_injective hab hac hbc
          ((hl i).symm.trans ((congrArg ε.presentation.map.vertex h).trans (hl j))) }
    edge :=
      { forward := forkEdges a₀ a₁
        injective := fun i j h => match i, j, h with
          | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
          | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
          | ⟨0, _⟩, ⟨1, _⟩, h => absurd h hne
          | ⟨1, _⟩, ⟨0, _⟩, h => absurd h.symm hne }
    starLabel := fun k => (hl k).symm
    rayLink := fun e => match e with
      | ⟨0, _⟩ => by
          show SameUndirectedLink (⟨u, e₀.left.index.val⟩ : RayPort ε.presentation.graph)
            ⟨w₁, e₀.right.index.val⟩ _ _
          rw [h₀l, h₀r]
          exact ha₀
      | ⟨1, _⟩ => by
          show SameUndirectedLink (⟨u, e₁.left.index.val⟩ : RayPort ε.presentation.graph)
            ⟨w₃, e₁.right.index.val⟩ _ _
          rw [h₁l, h₁r]
          exact ha₁ }

/-- **The fork given by its two links, closed, and every class with both links** (support; ledger
S0.exec): when the reference `(a, 0)` is linked to `(b, 0)` and `(a, 1)` to `(c, 0)`, the star `a`
has rays at `0` and `1` only, `b` and `c` at `0` only, and one substitution per star solves the two
links, the fork is a correct saturated class, closed, on `[a, b, c]` with two edges, and its entry
is `[]`; every class with a vertex at `a` linked at `0` to a vertex at `b` and at `1` to a vertex at
`c` is it. #564's `exists_forkClassAt`, without asking the centre's rays for one partner each.
Choice: through the class carrier and the embedding argument. -/
theorem exists_forkClassAtLinks {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hl0 : R.LinkedRefs A (a, 0) (b, 0)) (hl1 : R.LinkedRefs A (a, 1) (c, 0))
    (hrays : ∀ k p x, R.rayRef k p = some x →
      (k = a → p = 0 ∨ p = 1) ∧ (k = b → p = 0) ∧ (k = c → p = 0))
    {x₀ x₁ y w : Term signature} (hx₀ : R.rayRef a 0 = some x₀) (hx₁ : R.rayRef a 1 = some x₁)
    (hy : R.rayRef b 0 = some y) (hw : R.rayRef c 0 = some w)
    (hsol : ∃ θa θb θc : Nat → Term signature,
      Term.subst θa (Term.underlying x₀) = Term.subst θb (Term.underlying y) ∧
        Term.subst θa (Term.underlying x₁) = Term.subst θc (Term.underlying w)) :
    ∃ cl : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars cl [a, b, c] 2 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU cl = UnorderedAlphaStar.empty) ∧
      ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A)
        (u w₁ w₃ : Fin d.onRaw.presentation.graph.vertexCount)
        (a₀ a₁ : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = a → d.onRaw.presentation.map.vertex w₁ = b →
        d.onRaw.presentation.map.vertex w₃ = c →
        SameUndirectedLink (⟨u, 0⟩ : RayPort d.onRaw.presentation.graph) ⟨w₁, 0⟩
          (d.onRaw.presentation.leftPort a₀) (d.onRaw.presentation.rightPort a₀) →
        SameUndirectedLink (⟨u, 1⟩ : RayPort d.onRaw.presentation.graph) ⟨w₃, 0⟩
          (d.onRaw.presentation.leftPort a₁) (d.onRaw.presentation.rightPort a₁) → d = cl := by
  obtain ⟨e₀, h₀s, h₀t, h₀l, h₀r⟩ := exists_edge_of_linkedRefs hl0
  obtain ⟨e₁, h₁s, h₁t, h₁l, h₁r⟩ := exists_edge_of_linkedRefs hl1
  have hi := fork_rayInjective (h₀s := h₀s) (h₀t := h₀t) (h₁s := h₁s) (h₁t := h₁t) h₀l h₁l
  have hcl := fork_closed (h₀s := h₀s) (h₀t := h₀t) (h₁s := h₁s) (h₁t := h₁t) h₀l h₀r h₁l h₁r
    hrays
  obtain ⟨θa, θb, θc, h₀, h₁⟩ := hsol
  have he₀l : e₀.left.value = x₀ := LocalisedStellar.value_of_rayRef e₀.left (a := (a, 0))
    (Prod.ext h₀s h₀l) hx₀
  have he₀r : e₀.right.value = y := LocalisedStellar.value_of_rayRef e₀.right (a := (b, 0))
    (Prod.ext h₀t h₀r) hy
  have he₁l : e₁.left.value = x₁ := LocalisedStellar.value_of_rayRef e₁.left (a := (a, 1))
    (Prod.ext h₁s h₁l) hx₁
  have he₁r : e₁.right.value = w := LocalisedStellar.value_of_rayRef e₁.right (a := (c, 0))
    (Prod.ext h₁t h₁r) hw
  have hc : (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)).correct2022 :=
    correct_of_vertexSubst (fun v => if v.val = 0 then θa else if v.val = 1 then θb else θc)
      fun e => match e with
        | ⟨0, _⟩ => by
            show Term.subst θa (Term.underlying e₀.left.value) =
              Term.subst θb (Term.underlying e₀.right.value)
            rw [he₀l, he₀r]
            exact h₀
        | ⟨1, _⟩ => by
            show Term.subst θa (Term.underlying e₁.left.value) =
              Term.subst θc (Term.underlying e₁.right.value)
            rw [he₁l, he₁r]
            exact h₁
  refine ⟨RayInjectiveCorrectSaturatedDiagram.ofClosed _ hi hcl hc,
    ⟨_, rfl, rfl, rfl, fun k => ?_⟩, fun hMGU => rayInjectiveExecution_ofClosed hMGU _ hi hcl hc,
    fun d u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₀ ha₁ => ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  · have h := sourceDiagram_eq_of_embedding
      (forkEmbedding hab hac hbc h₀l h₀r h₁l h₁r u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₀ ha₁)
      d.onRaw_rayInjective fun p hni hl => hcl ⟨p, hl.portAvailable, hni⟩
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

end Fork

/-! ## A correct diagram's solution, read on one link -/

section Solutions

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- **A solution of a diagram's problem, read on one link** (support; ledger S0.exec): for an edge
`a` that joins the ports `(u, p)` and `(w, q)`, whose rays are `x` and `y`, the solution's
substitutions at `u` and at `w`, their scopes forgotten (`ScopedTerm.forget`), make `x` and `y`,
colours erased, one term. No choice. -/
theorem forget_solves_link {δ : PresentedDiagram R A}
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm signature (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {u w : Fin δ.presentation.graph.vertexCount} {p q : Nat}
    (a : Fin δ.presentation.graph.edgeCount)
    (ha : SameUndirectedLink (⟨u, p⟩ : RayPort δ.presentation.graph) ⟨w, q⟩
      (δ.presentation.leftPort a) (δ.presentation.rightPort a))
    {x y : Term signature} (hx : R.rayRef (δ.presentation.map.vertex u) p = some x)
    (hy : R.rayRef (δ.presentation.map.vertex w) q = some y) :
    Term.subst (fun z => ScopedTerm.forget (θ u z)) (Term.underlying x) =
      Term.subst (fun z => ScopedTerm.forget (θ w z)) (Term.underlying y) := by
  have h : ScopedTerm.forget (ScopedTerm.subst θ (ScopedTerm.fromTerm
      (δ.presentation.graph.source a)
      (Term.underlying (δ.presentation.map.edge a).left.value))) =
      ScopedTerm.forget (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.presentation.graph.target a)
        (Term.underlying (δ.presentation.map.edge a).right.value))) :=
    congrArg ScopedTerm.forget (hθ a)
  rw [ScopedTerm.forget_subst_fromTerm, ScopedTerm.forget_subst_fromTerm] at h
  have hsrc := δ.presentation.map.preservesSource a
  have htgt := δ.presentation.map.preservesTarget a
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsu : δ.presentation.graph.source a = u := (congrArg RayPort.vertex h1).symm
    have hpl : (δ.presentation.map.edge a).left.index.val = p :=
      (congrArg RayPort.position h1).symm
    have htw : δ.presentation.graph.target a = w := (congrArg RayPort.vertex h2).symm
    have hqr : (δ.presentation.map.edge a).right.index.val = q :=
      (congrArg RayPort.position h2).symm
    have hlv : (δ.presentation.map.edge a).left.value = x :=
      LocalisedStellar.value_of_rayRef _ (a := (δ.presentation.map.vertex u, p))
        (Prod.ext (hsrc.trans (congrArg _ hsu)) hpl) hx
    have hrv : (δ.presentation.map.edge a).right.value = y :=
      LocalisedStellar.value_of_rayRef _ (a := (δ.presentation.map.vertex w, q))
        (Prod.ext (htgt.trans (congrArg _ htw)) hqr) hy
    rw [hsu, htw, hlv, hrv] at h
    exact h
  · have hsw : δ.presentation.graph.source a = w := (congrArg RayPort.vertex h2).symm
    have hql : (δ.presentation.map.edge a).left.index.val = q :=
      (congrArg RayPort.position h2).symm
    have htu : δ.presentation.graph.target a = u := (congrArg RayPort.vertex h1).symm
    have hpr : (δ.presentation.map.edge a).right.index.val = p :=
      (congrArg RayPort.position h1).symm
    have hlv : (δ.presentation.map.edge a).left.value = y :=
      LocalisedStellar.value_of_rayRef _ (a := (δ.presentation.map.vertex w, q))
        (Prod.ext (hsrc.trans (congrArg _ hsw)) hql) hy
    have hrv : (δ.presentation.map.edge a).right.value = x :=
      LocalisedStellar.value_of_rayRef _ (a := (δ.presentation.map.vertex u, p))
        (Prod.ext (htgt.trans (congrArg _ htu)) hpr) hx
    rw [hsw, htu, hlv, hrv] at h
    exact h.symm

/-- The labels of any representative of a class are the stars that `OnStars` names (a private
helper; #564's is private). -/
private theorem labels_of_onStars {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
    {L : List Nat} {m : Nat} (h : OnStars d L m) {δ : DiagramOver (quotientOfRaw R) A}
    (hδ : sourceDiagramOf δ = d.val.val) :
    (∀ a ∈ L, ∃ v, δ.diagram.presentation.map.vertex v = a) ∧
      ∀ v, δ.diagram.presentation.map.vertex v ∈ L := by
  obtain ⟨δ₁, hδ₁, hv₁, -, hl₁⟩ := h
  obtain ⟨iso⟩ := Quotient.exact (hδ₁.trans hδ.symm)
  refine ⟨fun a ha => ?_, fun v => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    let v₁ : Fin δ₁.graph.vertexCount := ⟨k, by omega⟩
    refine ⟨iso.vertex.forward v₁, (iso.starLabel v₁).symm.trans ?_⟩
    have h1 := hl₁ v₁
    rw [List.getElem?_eq_getElem hk] at h1
    exact (Option.some.inj h1).symm
  · have h1 := hl₁ (iso.vertex.backward v)
    rw [iso.starLabel, iso.vertex.rightInv] at h1
    exact List.mem_of_getElem? h1

/-- **Two classes whose `OnStars` name label lists: equal classes have each list's labels in the
other's** (a private helper). -/
private theorem labels_sub_of_eq {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
    {L L' : List Nat} {m m' : Nat} (h : OnStars d L m) (h' : OnStars d' L' m') (he : d = d') :
    ∀ a ∈ L, a ∈ L' := by
  intro a ha
  subst he
  obtain ⟨v, hv⟩ := (labels_of_onStars h d.onRaw_class).1 a ha
  have hin := (labels_of_onStars h' d.onRaw_class).2 v
  rwa [hv] at hin

end Solutions

/-! ## The census at a split test

For an arrow of the fragment and a split test, the classes are the matched star's fork with the
point and the consumer that holds `f c`, the legs of the unmatched stars to the consumers their
outputs meet, and the lone consumers. Every class has a vertex at a star of the arrow, or is a lone
consumer: the point's ray and a met consumer's ray are linked to a star; the labels of the
representatives tell the classes apart. -/

section SplitCensus

variable {A B : CaseSort genSignature.Base} {l : Cases} {c : Term signature}
  {G : GuardFamily genSignature} {Asel : Bool → Nat → Prop}

/-- The cases of a fragment's presentation are plain (a private helper; #564's is private). -/
private theorem plain_of (h : CaseConditions A B l) : ∀ p ∈ l, PlainTerm p.1 ∧ PlainTerm p.2 :=
  fun p hp => by
    obtain ⟨Γ, hg, ht⟩ := h.typed p hp
    exact ⟨InTWith.plainTerm hg, InTWith.plainTerm ht⟩

/-- The guards of a well-sorted family are plain (a private helper). -/
private theorem plainG_of (hws : WellSortedFamily genSignature B G) : ∀ g ∈ G, PlainTerm g.2 :=
  fun g hg => InTWith.plainTerm (hws g hg)

/-- **Two guards of a disjoint family at two positions do not unify** (support; ledger S0.H3c): the
family's pairwise condition, read at indices. No choice. -/
theorem not_unifiable_of_disjointFamily (hd : DisjointFamily genSignature G) {s s' : Nat}
    {g g' : SortCtx genSignature × Term signature} (hs : G[s]? = some g) (hs' : G[s']? = some g')
    (hne : s ≠ s') : ¬ LocalisedStellar.Unifiable g.2 g'.2 := by
  obtain ⟨hsl, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hsl', rfl⟩ := List.getElem?_eq_some_iff.mp hs'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.mp hd s s' hsl hsl' h
  · exact fun hu => List.pairwise_iff_getElem.mp hd s' s hsl' hsl h hu.symm

/-- **Exactly one star matches `c`, and exactly one consumer of a split holds its output** (support;
ledger S0.exec): the match (`existsUnique_matchesAt`), and the output `f c`, a closed value of `B`
(`functionOf_of_matched`, `valueFunction_arrowRel`), is an instance of one guard of the split, two
guards sharing it unifying. Choice: through `caseConditions_of_inFragment`. -/
theorem existsUnique_matchedPair (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hG : IsSplit B G) :
    ∃ k s, MatchedPair l c G k s ∧ ∀ k' s', MatchedPair l c G k' s' → k' = k ∧ s' = s := by
  have h := caseConditions_of_inFragment hf
  obtain ⟨k, ⟨p, hk, hu⟩, hku⟩ := existsUnique_matchesAt h hc
  obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hc)).mp hu
  have hp : p ∈ l := List.mem_of_getElem? hk
  have hv : IsValue genSignature B (Term.subst σ p.2) :=
    ((valueFunction_arrowRel hf).1 c _ (functionOf_of_matched hf hc hp hσ)).2
  obtain ⟨g, hg, hgv⟩ := hG.2.2.2 _ hv
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hg
  refine ⟨k, s, ⟨p, g, σ, hk, hs, hσ, unifiable_of_instanceSet hgv⟩,
    fun k' s' ⟨p', g', σ', hk', hs', hσ', hu'⟩ => ?_⟩
  have hkk : k' = k :=
    hku k' ⟨p', hk', (unifiable_iff_subst (ground_of_isValue hc)).mpr ⟨σ', hσ'⟩⟩
  subst hkk
  have hpp : p' = p := Option.some.inj (hk'.symm.trans hk)
  subst hpp
  refine ⟨rfl, Classical.byContradiction fun hne => ?_⟩
  have he : Term.subst σ' p'.2 = Term.subst σ p'.2 := subst_output_eq hf hp (hσ'.trans hσ.symm)
  obtain ⟨α, β, e1⟩ := hu'
  obtain ⟨θ, -, e2⟩ := hgv
  rw [he, Term.subst_of_ground (ground_of_isValue hv)] at e1
  exact not_unifiable_of_disjointFamily hG.2.2.1 hs' hs hne ⟨β, θ, e1.symm.trans e2.symm⟩

/-- **Every output meets some consumer of an exhaustive split** (support; ledger S0.exec): the
output, a term of `T_B`, has a closed sorted instance, which some guard covers. No choice beyond
the lemmas'. -/
theorem exists_outputMeets (hf : InFragment A B l) (hG : IsSplit B G) {k : Nat}
    {p : Term signature × Term signature} (hk : l[k]? = some p) : ∃ s, OutputMeets l G k s := by
  obtain ⟨Γ, -, ht⟩ := (caseConditions_of_inFragment hf).typed p (List.mem_of_getElem? hk)
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  obtain ⟨g, hg, hgv⟩ := hG.2.2.2 _ (isValue_subst_of_closedSorted hθ ht)
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hg
  exact ⟨s, p, g, hk, hs, unifiable_of_commonInstance ⟨θ, hθ, rfl⟩ hgv⟩

/-- The star of the union at the consumer `s` (a private helper). -/
private theorem splitUnion_consumer_star {s : Nat} {g : SortCtx genSignature × Term signature}
    (hs : G[s]? = some g) :
    ((caseStars l).disjointUnion (splitTest c G)) (8 * s + 3) =
      some (unaryStar (LocalisedStellar.siteRay true (rootSite 1) g.2)) := by
  rw [show 8 * s + 3 = 2 * (4 * s + 1) + 1 by omega, RawConstellation.disjointUnion_odd]
  unfold splitTest
  rw [show 4 * s + 1 = 2 * (2 * s) + 1 by omega, RawConstellation.disjointUnion_odd,
    RawConstellation.disjointUnion_even, familyConsumers_apply, hs]
  rfl

/-- The positions of the union's rays (a private helper). -/
private theorem split_rays {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest c G)).rayRef k p = some x) :
    (k % 2 = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (∀ s, k = 8 * s + 3 → p = 0) := by
  rcases rayKind_splitUnion h with ⟨j, q, -, rfl, rfl, -⟩ | ⟨j, q, -, rfl, rfl, -⟩ |
    ⟨rfl, rfl, -⟩ | ⟨s, g, -, rfl, rfl, -⟩
  · exact ⟨fun _ => .inl rfl, fun h => by omega, fun _ h => by omega⟩
  · exact ⟨fun _ => .inr rfl, fun h => by omega, fun _ h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => rfl, fun _ h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun _ _ => rfl⟩

section Links

variable (hL : ∀ a b, ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel a b ↔
  SplitLink l c G a b ∨ SplitLink l c G b a)
include hL

/-- A guard's partner is the point (a private helper). -/
private theorem splitLinks_guard {k : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel (2 * k, 0) b) :
    MatchesAt l c k ∧ b = (1, 0) := by
  rw [hL] at h
  rcases h with ((⟨k', hm, h1, rfl⟩ | ⟨k', s, -, h1, -⟩) | (⟨k', -, -, h2⟩ | ⟨k', s, -, -, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    have hkk : k' = k := by omega
    exact ⟨hkk ▸ hm, rfl⟩
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h2
    omega
  · simp only [Prod.mk.injEq] at h2
    omega

/-- An output's partners are the consumers it meets (a private helper). -/
private theorem splitLinks_output {k : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel (2 * k, 1) b) :
    ∃ s, OutputMeets l G k s ∧ b = (8 * s + 3, 0) := by
  rw [hL] at h
  rcases h with ((⟨k', -, h1, -⟩ | ⟨k', s, hm, h1, rfl⟩) | (⟨k', -, -, h2⟩ | ⟨k', s, -, -, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    have hkk : k' = k := by omega
    exact ⟨s, hkk ▸ hm, rfl⟩
  · simp only [Prod.mk.injEq] at h2
    omega
  · simp only [Prod.mk.injEq] at h2
    omega

/-- The point's partners are the matched guards (a private helper). -/
private theorem splitLinks_point {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel (1, 0) b) :
    ∃ k, MatchesAt l c k ∧ b = (2 * k, 0) := by
  rw [hL] at h
  rcases h with ((⟨k', -, h1, -⟩ | ⟨k', s, -, h1, -⟩) | (⟨k', hm, rfl, -⟩ | ⟨k', s, -, -, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    omega
  · exact ⟨k', hm, rfl⟩
  · simp only [Prod.mk.injEq] at h2
    omega

/-- A consumer's partners are the outputs that meet it (a private helper). -/
private theorem splitLinks_consumer {s : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel (8 * s + 3, 0) b) :
    ∃ k, OutputMeets l G k s ∧ b = (2 * k, 1) := by
  rw [hL] at h
  rcases h with ((⟨k', -, h1, -⟩ | ⟨k', s', -, h1, -⟩) | (⟨k', -, -, h2⟩ | ⟨k', s', hm, rfl, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h2
    omega
  · simp only [Prod.mk.injEq] at h2
    have hss : s' = s := by omega
    exact ⟨k', hss ▸ hm, rfl⟩

end Links

/-- The labels of the class of each index (a private helper). -/
private def splitLabels (k₀ s₀ : Nat) : SplitIndex l c G → List Nat
  | none => [2 * k₀, 1, 8 * s₀ + 3]
  | some (Sum.inl q) => [2 * q.1.1, 8 * q.1.2 + 3]
  | some (Sum.inr s) => [8 * s.1 + 3]

/-- **The classes at a split test** (a private helper): one class for each index, distinct, and no
other, with the shapes and entries of `splitCensusAt`. -/
private theorem split_classes (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hG : IsSplit B G) (hA : MatchesBoth Asel) :
    ∃ cls : SplitIndex l c G → Classes Asel (caseStars l) (splitTest c G),
      (∀ d, ∃ i, d = cls i) ∧ (∀ i i', cls i = cls i' → i = i') ∧
      (∀ k s, MatchedPair l c G k s →
        OnStars (cls none) [2 * k, 1, 8 * s + 3] 2 ∧
          ∀ hMGU : HMGU, rayInjectiveExecution hMGU (cls none) = UnorderedAlphaStar.empty) ∧
      (∀ q : LegIndex l c G,
        OnStars (cls (some (Sum.inl q))) [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
          ∀ hMGU : HMGU, ∃ p h σ ρ, l[q.1.1]? = some p ∧ G[q.1.2]? = some h ∧
            PrincipalUnifier p.2 h.2 σ ρ ∧
            rayInjectiveExecution hMGU (cls (some (Sum.inl q))) =
              guardEntry (Term.subst σ p.1)) ∧
      ∀ s : LoneIndex l G,
        OnStars (cls (some (Sum.inr s))) [8 * s.1 + 3] 0 ∧
          ∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧
            rayInjectiveExecution hMGU (cls (some (Sum.inr s))) = consumerEntry h.2 := by
  have h := caseConditions_of_inFragment hf
  have pc : PlainTerm c := InTWith.plainTerm hc
  have gc : Term.Ground c := ground_of_isValue hc
  have plain1 : ∀ {k : Nat} {p : Term signature × Term signature}, l[k]? = some p →
      PlainTerm p.1 := fun hk => (plain_of h _ (List.mem_of_getElem? hk)).1
  have plain2 : ∀ {k : Nat} {p : Term signature × Term signature}, l[k]? = some p →
      PlainTerm p.2 := fun hk => (plain_of h _ (List.mem_of_getElem? hk)).2
  have plainG : ∀ {s : Nat} {g : SortCtx genSignature × Term signature}, G[s]? = some g →
      PlainTerm g.2 := fun hg => plainG_of hG.2.1 _ (List.mem_of_getElem? hg)
  have hL := linkedRefs_splitUnion_iff (l := l) (c := c) (G := G) hA (plain_of h) pc
    (plainG_of hG.2.1)
  have hsym : ∀ {a b}, ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel a b →
      ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs Asel b a :=
    fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
  have hguard : ∀ {k : Nat} {p : Term signature × Term signature}, l[k]? = some p →
      ((caseStars l).disjointUnion (splitTest c G)).rayRef (2 * k) 0 =
        some (LocalisedStellar.siteRay true (rootSite 0) p.1) :=
    fun hk => (rayRef_splitUnion_even _ _).trans (rayRef_caseStars.mpr ⟨_, hk, .inl ⟨rfl, rfl⟩⟩)
  have houtput : ∀ {k : Nat} {p : Term signature × Term signature}, l[k]? = some p →
      ((caseStars l).disjointUnion (splitTest c G)).rayRef (2 * k) 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) p.2) :=
    fun hk => (rayRef_splitUnion_even _ _).trans (rayRef_caseStars.mpr ⟨_, hk, .inr ⟨rfl, rfl⟩⟩)
  have hsat := fun d : Classes Asel (caseStars l) (splitTest c G) => onRaw_sealed d
  -- the matched pair and its fork
  obtain ⟨k₀, s₀, ⟨p₀, g₀, σ₀, hk₀, hs₀, hσ₀, hu₀⟩, hmu⟩ := existsUnique_matchedPair hf hc hG
  have hp₀ : p₀ ∈ l := List.mem_of_getElem? hk₀
  have hv₀ : IsValue genSignature B (Term.subst σ₀ p₀.2) :=
    ((valueFunction_arrowRel hf).1 c _ (functionOf_of_matched hf hc hp₀ hσ₀)).2
  obtain ⟨β₀, hβ₀⟩ : ∃ β, Term.subst σ₀ p₀.2 = Term.subst β g₀.2 := by
    obtain ⟨α, β, e⟩ := hu₀
    exact ⟨β, (Term.subst_of_ground (ground_of_isValue hv₀) α).symm.trans e⟩
  have hm₀ : MatchesAt l c k₀ := ⟨p₀, hk₀, (unifiable_iff_subst gc).mpr ⟨σ₀, hσ₀⟩⟩
  have hmeet₀ : OutputMeets l G k₀ s₀ := ⟨p₀, g₀, hk₀, hs₀, ⟨σ₀, β₀, hβ₀⟩⟩
  obtain ⟨clF, hOnF, hEF, huniqF⟩ := exists_forkClassAtLinks
    (R := (caseStars l).disjointUnion (splitTest c G)) (A := Asel)
    (a := 2 * k₀) (b := 1) (c := 8 * s₀ + 3) (by omega) (by omega) (by omega)
    ((hL _ _).mpr (.inl (.inl ⟨k₀, hm₀, rfl, rfl⟩)))
    ((hL _ _).mpr (.inl (.inr ⟨k₀, s₀, hmeet₀, rfl, rfl⟩)))
    (fun k p x hx => ⟨fun hk => (split_rays hx).1 (by omega), (split_rays hx).2.1,
      (split_rays hx).2.2 s₀⟩)
    (hguard hk₀) (houtput hk₀) rayRef_splitUnion_point (rayRef_splitUnion_consumer hs₀)
    ⟨σ₀, Term.var, β₀, by
      rw [underlying_siteRay _ _ (plain1 hk₀), underlying_siteRay _ _ pc, Term.subst_var]
      show Term.app _ (fun _ => Term.subst σ₀ p₀.1) = _
      rw [hσ₀], by
      rw [underlying_siteRay _ _ (plain2 hk₀), underlying_siteRay _ _ (plainG hs₀)]
      show Term.app _ (fun _ => Term.subst σ₀ p₀.2) = Term.app _ (fun _ => Term.subst β₀ g₀.2)
      rw [hβ₀]⟩
  -- the legs
  have hleg : ∀ q : LegIndex l c G, ∃ cl : Classes Asel (caseStars l) (splitTest c G),
      OnStars cl [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
      (∀ hMGU : HMGU, ∃ p h σ ρ, l[q.1.1]? = some p ∧ G[q.1.2]? = some h ∧
        PrincipalUnifier p.2 h.2 σ ρ ∧
          rayInjectiveExecution hMGU cl = guardEntry (Term.subst σ p.1)) ∧
      ∀ (d : Classes Asel (caseStars l) (splitTest c G))
        (u w : Fin d.onRaw.presentation.graph.vertexCount)
        (a : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = 2 * q.1.1 →
        d.onRaw.presentation.map.vertex w = 8 * q.1.2 + 3 →
        SameUndirectedLink (⟨u, 1⟩ : RayPort d.onRaw.presentation.graph) ⟨w, 0⟩
          (d.onRaw.presentation.leftPort a) (d.onRaw.presentation.rightPort a) → d = cl := by
    rintro ⟨⟨j, s⟩, hnm, ⟨p, g, hj, hs, hu⟩⟩
    obtain ⟨cl, hOn, hE, huniq⟩ := exists_legClassAt
      (R := (caseStars l).disjointUnion (splitTest c G)) (A := Asel)
      (i := 2 * j) (j := 8 * s + 3) (qL := 1) (qF := 0) (by omega) (by decide)
      ((hL _ _).mpr (.inl (.inr ⟨j, s, ⟨p, g, hj, hs, hu⟩, rfl, rfl⟩)))
      (fun b hb => hnm (splitLinks_guard hL hb).1)
      (fun k pp x hx => ⟨fun hk => ((split_rays hx).1 (by omega)).symm,
        fun hk => (split_rays hx).2.2 s hk⟩)
      (bL := false) (plain2 hj) (plainG hs) (houtput hj) (rayRef_splitUnion_consumer hs)
      (hguard hj) hu
    exact ⟨cl, hOn, fun hMGU => let ⟨σ, ρ, hP, hE'⟩ := hE hMGU; ⟨p, g, σ, ρ, hj, hs, hP, hE'⟩,
      huniq⟩
  -- the lone consumers
  have hlone : ∀ s : LoneIndex l G, ∃ cl : Classes Asel (caseStars l) (splitTest c G),
      OnStars cl [8 * s.1 + 3] 0 ∧
      (∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧ rayInjectiveExecution hMGU cl = consumerEntry h.2) ∧
      ∀ d : Classes Asel (caseStars l) (splitTest c G),
        (∃ u, d.onRaw.presentation.map.vertex u = 8 * s.1 + 3) → d = cl := by
    rintro ⟨s, hslt, hno⟩
    obtain ⟨g, hg⟩ : ∃ g, G[s]? = some g := ⟨G[s], List.getElem?_eq_getElem hslt⟩
    have hocc : (((caseStars l).disjointUnion (splitTest c G)) (8 * s + 3)).isSome := by
      rw [splitUnion_consumer_star hg]
      rfl
    have key : ∀ x y, SplitLink l c G x y → x.1 ≠ 8 * s + 3 ∧ y.1 ≠ 8 * s + 3 := by
      rintro x y (⟨k, -, rfl, rfl⟩ | ⟨k, s', hm, rfl, rfl⟩)
      · exact ⟨fun h1 => by simp only at h1; omega, fun h1 => by simp only at h1; omega⟩
      · refine ⟨fun h1 => by simp only at h1; omega, fun h1 => hno k ?_⟩
        have hss : s' = s := by simp only at h1; omega
        exact hss ▸ hm
    obtain ⟨cl, hOn, hE, huniq⟩ := exists_isolatedClass (A := Asel) ⟨8 * s + 3, hocc⟩
      fun a b hab => by
        rcases (hL a b).mp hab with h1 | h1
        · exact key a b h1
        · exact (key b a h1).symm
    refine ⟨cl, hOn, fun hMGU => ⟨g, hg, ?_⟩, huniq⟩
    rw [hE hMGU]
    have hstar : ((caseStars l).disjointUnion (splitTest c G)).starAt ⟨8 * s + 3, hocc⟩ =
        unaryStar (LocalisedStellar.siteRay true (rootSite 1) g.2) :=
      Option.get_of_eq_some _ (splitUnion_consumer_star hg)
    rw [hstar]
    rfl
  let cls : SplitIndex l c G → Classes Asel (caseStars l) (splitTest c G) := fun i =>
    match i with
    | none => clF
    | some (Sum.inl q) => Classical.choose (hleg q)
    | some (Sum.inr s) => Classical.choose (hlone s)
  -- every class with a vertex at a star of the arrow is one of these
  have hstar : ∀ (d : Classes Asel (caseStars l) (splitTest c G))
      (u : Fin d.onRaw.presentation.graph.vertexCount) (k : Nat), k < l.length →
      d.onRaw.presentation.map.vertex u = 2 * k → ∃ i, d = cls i := by
    intro d u k hkn hu
    obtain ⟨p, hk⟩ : ∃ p, l[k]? = some p := ⟨l[k], List.getElem?_eq_getElem hkn⟩
    by_cases hm : MatchesAt l c k
    · obtain ⟨k', -, hku⟩ := existsUnique_matchesAt h hc
      have hkk : k = k₀ := (hku k hm).trans (hku k₀ hm₀).symm
      rw [hkk] at hu
      obtain ⟨a₀, w₁, q₁, hl₁, ha₁⟩ := exists_edgeAt (hsat d) u (p := 0) (b := (1, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inl ⟨k₀, hm₀, rfl, rfl⟩)))
      rw [hu] at hl₁
      obtain ⟨-, hb₁⟩ := splitLinks_guard hL hl₁
      obtain ⟨hw₁, hq₁⟩ := Prod.mk.inj hb₁
      subst hq₁
      obtain ⟨a₁, w₃, q₃, hl₃, ha₃⟩ := exists_edgeAt (hsat d) u (p := 1)
        (b := (8 * s₀ + 3, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inr ⟨k₀, s₀, hmeet₀, rfl, rfl⟩)))
      rw [hu] at hl₃
      obtain ⟨s, ⟨p', g', hk', hs', -⟩, hb₃⟩ := splitLinks_output hL hl₃
      obtain ⟨hw₃, hq₃⟩ := Prod.mk.inj hb₃
      subst hq₃
      have hpp : p' = p₀ := Option.some.inj (hk'.symm.trans hk₀)
      subst hpp
      obtain ⟨θ, hθ⟩ := d.onRaw_correct
      have e1 := forget_solves_link hθ a₀ ha₁ (by rw [hu]; exact hguard hk₀)
        (by rw [hw₁]; exact rayRef_splitUnion_point)
      have e2 := forget_solves_link hθ a₁ ha₃ (by rw [hu]; exact houtput hk₀)
        (by rw [hw₃]; exact rayRef_splitUnion_consumer hs')
      rw [underlying_siteRay _ _ (plain1 hk₀), underlying_siteRay _ _ pc] at e1
      rw [underlying_siteRay _ _ (plain2 hk₀), underlying_siteRay _ _ (plainG hs')] at e2
      injection e1 with _ e1'
      injection e2 with _ e2'
      have hg' := congrFun e1' ⟨0, LocalisedStellar.arity_site (rootSite 0)⟩
      have ht' := congrFun e2' ⟨0, LocalisedStellar.arity_site (rootSite 1)⟩
      rw [Term.subst_of_ground gc] at hg'
      have hss : s = s₀ := (hmu k₀ s ⟨p', g', _, hk₀, hs', hg',
        ⟨Term.var, _, by rw [Term.subst_var]; exact ht'⟩⟩).2
      subst hss
      exact ⟨none, huniqF d u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₁ ha₃⟩
    · obtain ⟨s, hms⟩ := exists_outputMeets hf hG hk
      obtain ⟨a, w, q, hl, ha⟩ := exists_edgeAt (hsat d) u (p := 1) (b := (8 * s + 3, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inr ⟨k, s, hms, rfl, rfl⟩)))
      rw [hu] at hl
      obtain ⟨s', hms', hb⟩ := splitLinks_output hL hl
      obtain ⟨hw, hq⟩ := Prod.mk.inj hb
      subst hq
      exact ⟨some (Sum.inl ⟨(k, s'), hm, hms'⟩),
        (Classical.choose_spec (hleg ⟨(k, s'), hm, hms'⟩)).2.2 d u w a hu hw ha⟩
  have hsurj : ∀ d, ∃ i, d = cls i := by
    intro d
    let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    rcases occurs_splitUnion (d.onRaw.presentation.map.vertexDefined v₀) with ⟨h1, h2⟩ | h1 |
      ⟨s, hslt, h1⟩
    · exact hstar d v₀ _ h2 (by omega)
    · obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt (hsat d) v₀ (p := 0) (b := (2 * k₀, 0))
        (by rw [h1]; exact hsym ((hL _ _).mpr (.inl (.inl ⟨k₀, hm₀, rfl, rfl⟩))))
      rw [h1] at hlw
      obtain ⟨k, ⟨p, hk, -⟩, hb⟩ := splitLinks_point hL hlw
      obtain ⟨hw, -⟩ := Prod.mk.inj hb
      exact hstar d w k (List.getElem?_eq_some_iff.mp hk).1 hw
    · by_cases hex : ∃ k, OutputMeets l G k s
      · obtain ⟨k, hmk⟩ := hex
        obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt (hsat d) v₀ (p := 0) (b := (2 * k, 1))
          (by rw [h1]; exact hsym ((hL _ _).mpr (.inl (.inr ⟨k, s, hmk, rfl, rfl⟩))))
        rw [h1] at hlw
        obtain ⟨k', ⟨p, g, hk', -, -⟩, hb⟩ := splitLinks_consumer hL hlw
        obtain ⟨hw, -⟩ := Prod.mk.inj hb
        exact hstar d w k' (List.getElem?_eq_some_iff.mp hk').1 hw
      · have hno : ∀ k, ¬ OutputMeets l G k s := fun k hk => hex ⟨k, hk⟩
        exact ⟨some (Sum.inr ⟨s, hslt, hno⟩),
          (Classical.choose_spec (hlone ⟨s, hslt, hno⟩)).2.2 d ⟨v₀, h1⟩⟩
  -- the classes are told apart by their labels
  have hOn : ∀ i, ∃ m, OnStars (cls i) (splitLabels k₀ s₀ i) m := by
    rintro (_ | (q | s))
    · exact ⟨2, hOnF⟩
    · exact ⟨1, (Classical.choose_spec (hleg q)).1⟩
    · exact ⟨0, (Classical.choose_spec (hlone s)).1⟩
  have hinj : ∀ i i', cls i = cls i' → i = i' := by
    intro i i' he
    obtain ⟨m, hm⟩ := hOn i
    obtain ⟨m', hm'⟩ := hOn i'
    have h1 := labels_sub_of_eq hm hm' he
    have h2 := labels_sub_of_eq hm' hm he.symm
    rcases i with _ | (⟨⟨j, s⟩, hq⟩ | ⟨s, hs⟩) <;> rcases i' with _ | (⟨⟨j', s'⟩, hq'⟩ | ⟨s', hs'⟩)
    · rfl
    · have := h1 1 (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have := h1 (2 * k₀) (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have := h2 1 (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have hj := h1 (2 * j) (by simp [splitLabels])
      have hs := h1 (8 * s + 3) (by simp [splitLabels])
      simp [splitLabels] at hj hs
      have ej : j = j' := by omega
      have es : s = s' := by omega
      subst ej
      subst es
      rfl
    · have := h1 (2 * j) (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have := h2 (2 * k₀) (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have := h2 (2 * j') (by simp [splitLabels])
      simp [splitLabels] at this
      omega
    · have := h1 (8 * s + 3) (by simp [splitLabels])
      simp [splitLabels] at this
      have es : s = s' := by omega
      subst es
      rfl
  refine ⟨cls, hsurj, hinj, fun k s hks => ?_, fun q => ?_, fun s => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hmu k s hks
    exact ⟨hOnF, hEF⟩
  · exact ⟨(Classical.choose_spec (hleg q)).1, (Classical.choose_spec (hleg q)).2.1⟩
  · exact ⟨(Classical.choose_spec (hlone s)).1, (Classical.choose_spec (hlone s)).2.1⟩

/-- **The census at the split tests, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `splitCensus`): the matched pair (`existsUnique_matchedPair`), the links
(`linkedRefs_splitUnion_iff`), and the classes: the matched star's fork with the point and its
consumer (`exists_forkClassAtLinks`), each leg (`exists_legClassAt`) and each lone consumer
(`exists_isolatedClass`); a class with the matched star and another consumer is not correct, its
own solution sending `f c` into that consumer's guard (`forget_solves_link`); every class has a
vertex at a star of the arrow or is a lone consumer (`exists_edgeAt`), and the labels tell the
classes apart. #564's hand count is right. Choice: through the class carrier. -/
theorem splitCensus_holds : splitCensus := by
  intro A B l hf c G hc hG
  refine ⟨existsUnique_matchedPair hf hc hG, fun Asel hA => ?_⟩
  have h := caseConditions_of_inFragment hf
  exact ⟨linkedRefs_splitUnion_iff hA (plain_of h) (InTWith.plainTerm hc) (plainG_of hG.2.1),
    split_classes hf hc hG hA⟩

end SplitCensus

/-! ## The census reads the function and the guard partition; class multiplicity -/

section Multiplicity

variable {A B : CaseSort genSignature.Base} {l l' : Cases} {c : Term signature}
  {G : GuardFamily genSignature} {Asel : Bool → Nat → Prop}

/-- **An output meets a guard exactly when the function sends some value of its block into the
guard's instances, proved** (generated; ledger G1.eqc, given S0.*; the statement
`outputMeetsSemantic`): a unifier of the output, of `T_B` under the case's context, and the guard,
of `T_B` under its own, gives a common closed sorted instance `w` (`exists_commonInstance`), which
is `f` of the same instance of the case's guard (`functionOf_of_matched`); conversely `f v` is the
matched output, `f` being a function (`valueFunction_arrowRel`), and a common instance unifies.
Nothing finer than the function and the blocks is read, at sorts with one closed value too. Choice:
through `caseConditions_of_inFragment`. -/
theorem outputMeetsSemantic_holds : outputMeetsSemantic := by
  intro A B l hf G hws k s
  have h := caseConditions_of_inFragment hf
  constructor
  · rintro ⟨p, g, hk, hs, hu⟩
    refine ⟨p, g, hk, hs, ?_⟩
    obtain ⟨Γ, hg, ht⟩ := h.typed p (List.mem_of_getElem? hk)
    obtain ⟨w, -, ⟨θ, hθ, hθt⟩, hgw⟩ :=
      exists_commonInstance ht (hws g (List.mem_of_getElem? hs)) hu
    have hv := isValue_subst_of_closedSorted hθ hg
    refine ⟨Term.subst θ p.1, w, ⟨hv, θ, Term.var, by rw [Term.subst_var]⟩, ?_, hgw⟩
    have hfv := functionOf_of_matched hf hv (List.mem_of_getElem? hk) (σ := θ) rfl
    rwa [hθt] at hfv
  · rintro ⟨p, g, hk, hs, v, w, ⟨hv, hvu⟩, hfw, hgw⟩
    refine ⟨p, g, hk, hs, ?_⟩
    obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hv)).mp hvu
    have hww : w = Term.subst σ p.2 := (valueFunction_arrowRel hf).2.2 v w _ hfw
      (functionOf_of_matched hf hv (List.mem_of_getElem? hk) hσ)
    obtain ⟨θ, -, hθ⟩ := hgw
    exact ⟨σ, θ, hww.symm.trans hθ.symm⟩

/-- A bijection from an index onto the classes (a private helper; #564's `starsBijection`, private
there). -/
private noncomputable def indexBijection {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- **Class multiplicity at a split test: the index of the classes, proved** (generated; ledger
G1.eqc, given S0.*; the statement `splitMultiplicityAt`): the classes of each arrow are in bijection
with its index (`splitCensus_holds`), so a bijection of the classes is one of the indices, and
conversely. Choice: through the class carrier and the bijections. -/
theorem splitMultiplicityAt_holds : splitMultiplicityAt := by
  intro A B Asel hA l l' hf hf' c G hc hG
  obtain ⟨-, cls, hs, hi, -⟩ := (splitCensus_holds A B l hf c G hc hG).2 Asel hA
  obtain ⟨-, cls', hs', hi', -⟩ := (splitCensus_holds A B l' hf' c G hc hG).2 Asel hA
  constructor
  · rintro ⟨f⟩
    exact ⟨((indexBijection cls hs hi).trans f).trans (indexBijection cls' hs' hi').symm⟩
  · rintro ⟨f⟩
    exact ⟨((indexBijection cls hs hi).symm.trans f).trans (indexBijection cls' hs' hi')⟩

/-- **A guard's variant has its block** (support; ledger S0.interface): one guard set gives one
guard partition, a renaming of a guard keeping the closed values it matches (`guardEntry_eq_iff`,
#566's `unifiable_rename_iff`). No choice. -/
theorem guardPartition_eq_of_guardSet (h : guardSet l = guardSet l') :
    guardPartition A l = guardPartition A l' := by
  have key : ∀ {l l' : Cases}, guardSet l = guardSet l' →
      ∀ β, guardPartition A l β → guardPartition A l' β := by
    rintro l l' h β ⟨p, hp, rfl⟩
    obtain ⟨p', hp', he⟩ := Eq.mp (congrFun h _) ⟨p, hp, rfl⟩
    obtain ⟨ρ, hρ⟩ := guardEntry_eq_iff.mp he
    refine ⟨p', hp', funext fun v => ?_⟩
    rw [← hρ]
    have hr := fun hv : IsValue genSignature A v =>
      ContextualSufficiencyKernels.unifiable_rename_iff (g := p.1) (ground_of_isValue hv) ρ
    exact propext ⟨fun ⟨hv, hu⟩ => ⟨hv, (hr hv).mpr hu⟩, fun ⟨hv, hu⟩ => ⟨hv, (hr hv).mp hu⟩⟩
  funext β
  exact propext ⟨key h β, key h.symm β⟩

/-- **Two stars of an arrow with one block are one** (support; ledger S0.interface): blocks are
nonempty (`exists_value_of_mem`), and two stars at two positions have non-unifiable guards, so no
common closed instance. Choice: through `caseConditions_of_inFragment`. -/
theorem eq_of_blockOf_eq (hf : InFragment A B l) {j j' : Nat}
    {p p' : Term signature × Term signature} (hj : l[j]? = some p) (hj' : l[j']? = some p')
    (h : blockOf A p.1 = blockOf A p'.1) : j = j' := by
  obtain ⟨v, hv, σ, hσ⟩ := exists_value_of_mem hf (List.mem_of_getElem? hj)
  have hb : blockOf A p.1 v := ⟨hv, (unifiable_iff_subst (ground_of_isValue hv)).mpr ⟨σ, hσ⟩⟩
  rw [h] at hb
  obtain ⟨σ', hσ'⟩ := (unifiable_iff_subst (ground_of_isValue hv)).mp hb.2
  exact Classical.byContradiction fun hne =>
    (caseConditions_of_inFragment hf).disjoint j j' p p' hj hj' hne ⟨σ, σ', hσ.trans hσ'.symm⟩

/-- **One guard partition gives a bijection of the stars keeping their blocks** (support; ledger
S0.interface): each star's block is a block of the other arrow, at one star only
(`eq_of_blockOf_eq`). Choice: the stars are chosen. -/
theorem exists_blockBijection (hf : InFragment A B l) (hf' : InFragment A B l')
    (hP : guardPartition A l = guardPartition A l') :
    ∃ π : IndexBijection (Fin l.length) (Fin l'.length),
      ∀ j : Fin l.length, blockOf A (l[(j : Nat)]).1 = blockOf A (l'[(π.forward j : Nat)]).1 := by
  have across : ∀ {l l' : Cases}, guardPartition A l = guardPartition A l' →
      ∀ j : Fin l.length, ∃ j' : Fin l'.length,
        blockOf A (l[(j : Nat)]).1 = blockOf A (l'[(j' : Nat)]).1 := by
    intro l l' hP j
    have hmem : guardPartition A l' (blockOf A (l[(j : Nat)]).1) := by
      rw [← hP]
      exact ⟨l[(j : Nat)], List.getElem_mem j.isLt, rfl⟩
    obtain ⟨p', hp', he⟩ := hmem
    obtain ⟨j', hj'lt, hj'⟩ := List.mem_iff_getElem.mp hp'
    exact ⟨⟨j', hj'lt⟩, he.trans (by rw [← hj'])⟩
  let fwd := fun j => Classical.choose (across hP j)
  let bwd := fun j' => Classical.choose (across hP.symm j')
  have hfwd : ∀ j : Fin l.length, blockOf A (l[(j : Nat)]).1 = blockOf A (l'[(fwd j : Nat)]).1 :=
    fun j => Classical.choose_spec (across hP j)
  have hbwd : ∀ j' : Fin l'.length,
      blockOf A (l'[(j' : Nat)]).1 = blockOf A (l[(bwd j' : Nat)]).1 :=
    fun j' => Classical.choose_spec (across hP.symm j')
  refine ⟨⟨fwd, bwd, fun j => Fin.ext ?_, fun j' => Fin.ext ?_⟩, hfwd⟩
  · exact eq_of_blockOf_eq hf (List.getElem?_eq_getElem (bwd (fwd j)).isLt)
      (List.getElem?_eq_getElem j.isLt) ((hbwd (fwd j)).symm.trans (hfwd j).symm)
  · exact eq_of_blockOf_eq hf' (List.getElem?_eq_getElem (fwd (bwd j')).isLt)
      (List.getElem?_eq_getElem j'.isLt) ((hfwd (bwd j')).symm.trans (hbwd j').symm)

/-- A bijection of `Option (α ⊕ γ)` from two (a private helper). -/
private def optionSumBijection {α β γ δ : Type} (f : IndexBijection α β)
    (g : IndexBijection γ δ) : IndexBijection (Option (α ⊕ γ)) (Option (β ⊕ δ)) where
  forward
    | none => none
    | some (.inl a) => some (.inl (f.forward a))
    | some (.inr c) => some (.inr (g.forward c))
  backward
    | none => none
    | some (.inl b) => some (.inl (f.backward b))
    | some (.inr d) => some (.inr (g.backward d))
  leftInv := by
    rintro (_ | (a | c))
    · rfl
    · exact congrArg (some ∘ Sum.inl) (f.leftInv a)
    · exact congrArg (some ∘ Sum.inr) (g.leftInv c)
  rightInv := by
    rintro (_ | (b | d))
    · rfl
    · exact congrArg (some ∘ Sum.inl) (f.rightInv b)
    · exact congrArg (some ∘ Sum.inr) (g.rightInv d)

/-- **A bijection of the stars keeping their blocks, under one function, is one of the indices at
a split test** (support; ledger S0.exec): it keeps the matched star, a star's matching being its
block's holding `c`, and which consumers each output meets (`outputMeetsSemantic_holds`); the lone
consumers are the same. Choice: through `outputMeetsSemantic_holds`. -/
theorem splitIndex_nonempty (hf : InFragment A B l) (hf' : InFragment A B l')
    (hfun : functionOf A B l = functionOf A B l')
    (π : IndexBijection (Fin l.length) (Fin l'.length))
    (hπ : ∀ j : Fin l.length, blockOf A (l[(j : Nat)]).1 = blockOf A (l'[(π.forward j : Nat)]).1)
    (hc : IsValue genSignature A c) (hG : IsSplit B G) :
    Nonempty (IndexBijection (SplitIndex l c G) (SplitIndex l' c G)) := by
  have hmat : ∀ {l : Cases} (j : Fin l.length), MatchesAt l c j ↔ blockOf A (l[(j : Nat)]).1 c := by
    intro l j
    constructor
    · rintro ⟨p, hp, hu⟩
      rw [List.getElem?_eq_getElem j.isLt] at hp
      obtain rfl := Option.some.inj hp
      exact ⟨hc, hu⟩
    · rintro ⟨-, hu⟩
      exact ⟨_, List.getElem?_eq_getElem j.isLt, hu⟩
  have hsem : ∀ {l : Cases}, InFragment A B l → ∀ (j : Fin l.length) (s : Nat),
      OutputMeets l G j s ↔ ∃ h, G[s]? = some h ∧ ∃ v w, blockOf A (l[(j : Nat)]).1 v ∧
        functionOf A B l v w ∧ InstanceSet genSignature h.1 h.2 w := by
    intro l hf j s
    rw [outputMeetsSemantic_holds A B l hf G hG.2.1 j s]
    constructor
    · rintro ⟨p, h, hp, hs, rest⟩
      rw [List.getElem?_eq_getElem j.isLt] at hp
      obtain rfl := Option.some.inj hp
      exact ⟨h, hs, rest⟩
    · rintro ⟨h, hs, rest⟩
      exact ⟨_, h, List.getElem?_eq_getElem j.isLt, hs, rest⟩
  have hm : ∀ j : Fin l.length, MatchesAt l c j ↔ MatchesAt l' c (π.forward j) := fun j => by
    rw [hmat, hmat, hπ j]
  have ho : ∀ (j : Fin l.length) (s : Nat), OutputMeets l G j s ↔
      OutputMeets l' G (π.forward j) s := fun j s => by
    rw [hsem hf, hsem hf', hπ j, hfun]
  have hlt : ∀ {l : Cases} {j s : Nat}, OutputMeets l G j s → j < l.length :=
    fun ⟨_, _, hk, _, _⟩ => (List.getElem?_eq_some_iff.mp hk).1
  have hm' : ∀ j' : Fin l'.length, MatchesAt l' c j' ↔ MatchesAt l c (π.backward j') :=
    fun j' => by rw [hm (π.backward j'), π.rightInv]
  have ho' : ∀ (j' : Fin l'.length) (s : Nat), OutputMeets l' G j' s ↔
      OutputMeets l G (π.backward j') s := fun j' s => by
    rw [ho (π.backward j') s, π.rightInv]
  let legF : IndexBijection (LegIndex l c G) (LegIndex l' c G) :=
    { forward := fun q => ⟨((π.forward ⟨q.1.1, hlt q.2.2⟩ : Nat), q.1.2),
        fun h' => q.2.1 ((hm _).mpr h'), (ho _ _).mp q.2.2⟩
      backward := fun q => ⟨((π.backward ⟨q.1.1, hlt q.2.2⟩ : Nat), q.1.2),
        fun h' => q.2.1 ((hm' _).mpr h'), (ho' _ _).mp q.2.2⟩
      leftInv := fun q => Subtype.ext (Prod.ext (by simp [π.leftInv]) rfl)
      rightInv := fun q => Subtype.ext (Prod.ext (by simp [π.rightInv]) rfl) }
  have hlone : ∀ s, (∀ k, ¬ OutputMeets l G k s) ↔ (∀ k, ¬ OutputMeets l' G k s) := fun s =>
    ⟨fun h k hk => h _ ((ho' ⟨k, hlt hk⟩ s).mp hk),
      fun h k hk => h _ ((ho ⟨k, hlt hk⟩ s).mp hk)⟩
  let loneF : IndexBijection (LoneIndex l G) (LoneIndex l' G) :=
    { forward := fun s => ⟨s.1, s.2.1, (hlone s.1).mp s.2.2⟩
      backward := fun s => ⟨s.1, s.2.1, (hlone s.1).mpr s.2.2⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  exact ⟨optionSumBijection legF loneF⟩

/-- **Class multiplicity over the closed points with every co-point: the guarded partition and the
stated maps that refine it, proved** (generated; ledger G1.eqc, given S0.*; the statement
`splitMultiplicityStated`): one guarded partition gives a bijection of the stars keeping their
blocks (`exists_blockBijection`), so one star count, and at `∅` and `ε` the kernel is the star count
(#564's `multiplicityKernel_holds`); at a split test it gives a bijection of the indices
(`splitIndex_nonempty`), so of the classes (`splitMultiplicityAt_holds`). The guard set fixes the
guard partition (`guardPartition_eq_of_guardSet`), and the sharing the function and the guard set
(#566's `functionOf_eq_of_sharing`, `guardSet_eq_of_sharing`). Choice: through the class carrier and
the bijections. -/
theorem splitMultiplicityStated_holds : splitMultiplicityStated := by
  intro A B Asel hA
  have hpart : FragmentContract A B (guardedPartition A B) (ClosedTestClass A B)
      (AgreeMultiplicity Asel) := by
    intro l l' hf hf' hI X hX
    have hfun : functionOf A B l = functionOf A B l' := congrArg Prod.fst hI
    have hP : guardPartition A l = guardPartition A l' := congrArg Prod.snd hI
    obtain ⟨π, hπ⟩ := exists_blockBijection hf hf' hP
    rcases hX with hT | ⟨c, G, hc, hG, rfl⟩
    · exact (multiplicityKernel_holds A B Asel hA l l' hf hf' X hT).mpr (IndexBijection.eq_of_fin π)
    · exact (splitMultiplicityAt_holds A B Asel hA l l' hf hf' c G hc hG).mpr
        (splitIndex_nonempty hf hf' hfun π hπ hc hG)
  have hinc : RefinesOn A B (guardedIncidence A B)
      (fun l l' => guardedPartition A B l = guardedPartition A B l') := by
    intro l l' _ _ h
    have h1 : functionOf A B l = functionOf A B l' := congrArg Prod.fst h
    have h2 : guardSet l = guardSet l' := congrArg Prod.snd h
    exact Prod.ext h1 (guardPartition_eq_of_guardSet h2)
  have hsh : RefinesOn A B sharing
      (fun l l' => guardedPartition A B l = guardedPartition A B l') := fun l l' hf hf' h =>
    Prod.ext (functionOf_eq_of_sharing hf hf' h)
      (guardPartition_eq_of_guardSet (guardSet_eq_of_sharing h))
  exact ⟨hpart, fun l l' hf hf' h => hpart l l' hf hf' (hinc l l' hf hf' h),
    fun l l' hf hf' h => hpart l l' hf hf' (hsh l l' hf hf' h), hinc, hsh⟩

end Multiplicity

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
