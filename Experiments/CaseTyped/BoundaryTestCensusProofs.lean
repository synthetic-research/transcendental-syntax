import Experiments.CaseTyped.BoundaryTestCensus
import Experiments.CaseTyped.ConstantSplitCensusProofs
import Experiments.CaseTyped.InternalCompleteness

/-!
# R_c⁺: the constant and its split against a test with both boundary polarities, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.BoundaryTestCensus`, after the review of #557 (review 6177802951), items 3 and 4: the
census of #546's constant `x ↦ v : 2 → T` and its ground split against the two separate unary stars
`[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, at `g = v` and at `ε`, under B1.5's own execution and observations;
the tests' admissibility by B18's typing rule; and B1.5's contract on the sequent's tests and on the
raw domain. No statement of `CaseTyped.BoundaryTestCensus`, or of any other module, is changed here,
and every declaration is in the namespace `BoundaryTestCensus`. **Nine statements are proved, as
stated, and none was found false: the census and the observations (`boundaryTestCensus_holds`,
`boundaryObservations_holds`), the review's prediction holding as stated; the admissibility
(`outputCoPoint_holds`, `boundaryTestAdmissible_holds`, `testKinds_holds`); and the four contract
statements. The single two-ray star's statement, `singleStarCensus`, is not proved here: the
proofs reached the brief's size limit, and its census is argued by hand in the specification.**

**What it proves.**
- *The rays, the stars and the links of the four unions* (`rayRef_boundaryTest`,
  `rayRef_constBoundary`, `rayRef_splitBoundary`, `occurs_constBoundary`, `occurs_splitBoundary`,
  `linkedRefs_constBoundary_iff`, `linkedRefs_splitBoundary_iff`): for a selection of both boundary
  sites' colours, the constant's `+i(x)` meets the point and its `−o(v)` the consumer; the split's
  first star the same, its second star's `−o(v)` the consumer too, and its `+i(inr ⋆)` nothing.
  The consumer's ray has two partners in the split's union.
- *Every diagram is correct* (`diagramsCorrect_constBoundary`, `diagramsCorrect_splitBoundary`): one
  substitution per star solves every link, the constant's guard going to `inl ⋆` and the consumer's
  guard to `v`.
- *Diagrams found by saturation, and embeddings that are isomorphisms*, for any links
  (`exists_edgeAt`, `sourceDiagram_eq_of_embedding`, `exists_edge_of_linkedRefs`,
  `linkedRefs_of_linkable`): a saturated diagram has an edge at every port whose reference is
  linked, to a partner (#185's criterion, `rayInjectiveSaturated_iff_not_linkable`); an embedding of
  a diagram with no linkable free port into a ray-injective diagram on the same raw constellation is
  an isomorphism (the library's sealed-boundary argument, `incidence_complete_embedding_is_iso`).
  No hypothesis of at most one partner per ray, which the library's census lemmas take
  (`ClassLinearity`, `ExecutionLinkPaths`) and the split's union lacks.
- *The fork and the leg* (`exists_forkClass`, `exists_legClass`): the star `0` with its two rays
  linked to the stars `1` and `3`, closed, so saturated, with entry `[]`
  (`rayInjectiveExecution_ofClosed`); and one link from the ray `1` of a star `i` to a star `j`,
  whose free ray, at `(i, 0)`, has no partner, saturated by #185's criterion, whose entry is that
  ray (`rayInjectiveExecution_ground_eq`). Every class with a vertex at the centre is the fork, or
  the leg: saturation puts the edges there, so the diagram embeds in the class's representative.
- *The census and the observations* (`constBoundary_class`, `splitBoundary_classes`,
  `boundaryTestCensusAt_of`, `boundaryObservationsAt_of`, `roots_eq_empty`): every class of the
  constant's union has a vertex at its star, and every class of the split's at its first or second
  star, a vertex at a test star having an edge to one; so the constant has one class and the split
  two. With every ray coloured, `Roots` is `[]`, the constant's one entry: `⊥R` holds for it.
- *Admissibility by B18's typing rule* (`sequentTest_iff`, `caseType_inputPoint`, `coPoints_empty`,
  `testUniverse_consumer`, `coPoints_consumer_iff`, `inputPoint_eq_union`, `outputCoPoint_holds`,
  `boundaryTestAdmissible_holds`, `testKinds_holds`): `[+o(v)]` is a co-point of `T` exactly when
  `v` is `T`'s only closed value, the co-points being the tests of the closed points
  (`coPoints_iff_testsOf_basis`): a closed point `[−o(w)]`, `w ≠ v`, meets no guard of it and has no
  shadow class against it (Lemma B's count, `shadowClassCount_of_testLists`). So `P_v` is a test of
  `⊢ 2^⊥, T` exactly then, its decomposition `P ⊎ (Q ⊎ ∅)` forcing `Q = [+o(v)]`. Input
  evaluation, `[−i(inl ⋆)] = [−i(inl ⋆)] ⊎ (∅ ⊎ ∅)`, and `P_ε` are tests at every `T`; the raw empty
  test is none, `∅` being no member of `⟦2⟧` (`typeMembers_holds`); the single two-ray star is none,
  its ray at the output site being untyped at `⟦2⟧`'s location.
- *B1.5's contract* (`typedContractFailsAt_of`, `boundaryTestContractFails_holds`,
  `epsilonTestContractFails_holds`, `inputEvaluationContractFails_holds`,
  `rawDomainContractFails_holds`): with the tests' admissibility proved, the census's separation
  refutes the contract over the sequent's tests, through `P_v` at a type with one closed value and
  through `P_ε` at every type, for `⊥1` and `⊥R` in both readings and class multiplicity; through
  the input point at every type, #557's conditional with its hypothesis discharged; and over the raw
  domain, #557's conditionals at `Adm := fun _ => True`.

**Where `HMGU` enters.** Only where an entry is read, as in #557.

**Source contract.** The statements are `CaseTyped.BoundaryTestCensus`', from the review of #557
(review 6177802951), items 3 and 4; its source contract is theirs. The library facts used: from the
main library, `rayInjectiveSaturated_iff_not_linkable`, `rayInjectiveSaturated_of_not_linkable`,
`incidence_complete_embedding_is_iso`, `new_left_edge_forces_free_port`,
`new_right_edge_forces_free_port` and `portAvailable_of_ray`
(`TranscendentalSyntax.RayInjectiveSaturation`, ll. 954, 930, 317, 435, 467 and 965);
`RayInjectiveCorrectSaturatedDiagram.ofClosed` and `rayInjectiveExecution_ofClosed`
(`TranscendentalSyntax.Execution`, ll. 403 and 689); `RayInjectiveCorrectSaturatedDiagram.onRaw` and
its lemmas (`TranscendentalSyntax.ExecutionConstellation`, l. 170);
`RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect`
(`TranscendentalSyntax.ExecutionLinkPaths`, l. 279); `rayInjectiveExecution_ground_eq` and
`DiagramOver.freeRayValue_eq` (`TranscendentalSyntax.ExecutionOneVariable`, ll. 429 and 245);
`RawConstellation.rayRef_disjointUnion` and `RawConstellation.exists_ray_of_rayRef`
(`TranscendentalSyntax.LinearAssociativity`, ll. 939 and 107). From #557
(`CaseTyped.ConstantSplitCensusProofs`): `dual_siteRay_iff_at`, `not_dual_sameSign`,
`not_dual_of_site_ne`, `not_dual_of_ground_ne`, `rayRef_splitArrow`, `genValues_two`,
`ne_of_onStars`, `not_singleClass_of_two`, `not_singleEntry_of_two`, `rootRays_eq_nil`,
`not_agreeMultiplicity`, `not_contract_of_witnesses` and `exists_constSplit_reps`, and the proved
statements `inputPointContractFails_holds` and `rawEmptyTestContractFails_holds`. From R00:
`oneRay_rayRef`, `value_of_rayRef`, `subst_underlying_siteRay`, `unifiable_X`, `siteRay_inj` and
`siteRay_not_plain` (`LocalisedStellar.Core`) and `subst_eq_self_of_ground`
(`LocalisedStellar.TestFrames`). From R_c⁺: `twoRayStar_rayRef` and `twoRayStar_isSome`
(`CaseTyped.HubChains`), `occurs_groundSplit` (`CaseTyped.Realisation`), `inlTerm_ne_inrTerm`
(`CaseTyped.Exactness`), `ground_of_isValue` (`CaseTyped.Grounding`), `InTWith.plainTerm`,
`isValue_iff_inT_none` and `sortInhabited_gen` (`CaseTyped.Sorts`); for the typing rule,
`arrowSequentTests_holds`, `caseType_of_basisPoints`, `discardStar_coPoints` and `not_dualC_self`
(`CaseTyped.Roles`), `coPoints_iff_testsOf_basis`, `psh_point_empty`, `psh_point_familyConsumers`,
`testLists_familyConsumers`, `noMinusRayAt_familyConsumers`, `rayRef_familyConsumers` and
`typed_empty` (`CaseTyped.CoPoints`), `shadowClassCount_of_testLists` and `pSh_iff_of_count`
(`CaseTyped.ConsumerTests`), `typeMembers_holds` (`CaseTyped.InternalCompleteness`) and
`hasSiteRay_of_erasedEquivalent` (`CaseTyped.PointTests`).

**What is not claimed.** Anything beyond the statements proved: these two arrows, these tests and
the selections named. No general theorem from the census; that `P_v` is admissible at a type with
two closed values (it is not); that a test with both polarities is a closing observation (the
split's second class keeps a free ray); no new interface; no universal property at the finer
observation; no closure of C3 or of B1.5; nothing about HoTT, dependent or identity types; nothing
at N.

**Choices made here.**
- *The classes are found by saturation and embeddings*, not by the components of the links: the
  split's union has a ray with two partners, outside the library's census lemmas. Each class named
  is built directly, the fork and the leg, and every class is shown to be one of them.
- *The census is proved for any consumer's guard `g` that unifies with `v` and that a substitution
  sends to `v`*, and read at `g = v` and `g = X`.

**Choice.** The class carrier depends on `Classical.choice`, through the library's correctness
(`SourceDiagram.correct2022`), and so do the entries and the representatives on the raw
constellation (`RayInjectiveCorrectSaturatedDiagram.onRaw`, through `Classical.choose`);
`exists_edgeAt` and `sourceDiagram_eq_of_embedding` decide by contradiction, and so does
`coPoints_consumer_iff`, through Lemma B's count; `testKinds_holds` uses it through
`typeMembers_holds`, and `roots_eq_empty` through #557's `rootRays_eq_nil`. As the axiom probe
reports, 20 of the 37 public declarations here use it: the nine `_holds` theorems,
`exists_edgeAt`, `sourceDiagram_eq_of_embedding`, `exists_forkClass`, `exists_legClass`,
`constBoundary_class`, `splitBoundary_classes`, `boundaryTestCensusAt_of`, `roots_eq_empty`,
`boundaryObservationsAt_of`, `coPoints_consumer_iff` and `typedContractFailsAt_of`, with two
matchers of `exists_forkClass` and `exists_legClass`. The other 17 rest on `propext` and
`Quot.sound` at most: the rays, stars and links, the correctness of every diagram,
`exists_edge_of_linkedRefs`, `linkedRefs_of_linkable`, `empty_ne_unmatchedInputStar`,
`sequentTest_iff`, `caseType_inputPoint`, `coPoints_empty`, `testUniverse_consumer` and
`inputPoint_eq_union`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`boundaryTestCensus_holds`, `boundaryObservations_holds` and the four contracts'
`…ContractFails_holds` (G1.eqc, given S0.* and L.hMGU); `outputCoPoint_holds` (G0.copoints, given
S0.*); `boundaryTestAdmissible_holds` and `testKinds_holds` (G0.roles, given S0.*). Support, proved:
`linkedRefs_constBoundary_iff` and `linkedRefs_splitBoundary_iff` (S0.duality); the rays, stars,
correctness, saturation, embedding, fork, leg and census lemmas (S0.exec); `sequentTest_iff`,
`caseType_inputPoint`, `coPoints_empty`, `testUniverse_consumer` and `inputPoint_eq_union`
(S0.sequent); `coPoints_consumer_iff` (G0.copoints); `typedContractFailsAt_of` (S0.interface). The
private helpers have no rows.

**Imports.** `CaseTyped.BoundaryTestCensus`, for the statements;
`CaseTyped.ConstantSplitCensusProofs`, for #557's lemmas and proved statements, and through it the
main library's execution facts above; `CaseTyped.InternalCompleteness`, for `typeMembers_holds`, and
through it the regime's co-points, Lemma B's count, the roles and the point tests.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace BoundaryTestCensus

open ConstantSplitCensus

/-! ## The payloads -/

private theorem plainTerm_X : PlainTerm X := .var 0

private theorem plainTerm_inl : PlainTerm (inlTerm unitTerm) :=
  InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) (τ := Fixtures.two) (.inl .unit)

private theorem plainTerm_inr : PlainTerm (inrTerm unitTerm) :=
  InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) (τ := Fixtures.two) (.inr .unit)

private theorem ground_inl : Term.Ground (inlTerm unitTerm) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)

private theorem ground_inr : Term.Ground (inrTerm unitTerm) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inr .unit)

/-! ## The rays of the tests and of the unions -/

section Rays

variable {v g : Term signature}

/-- **The rays of `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`** (support; ledger S0.exec): the point's at `(0, 0)`
and the consumer's at `(1, 0)`. No choice. -/
theorem rayRef_boundaryTest {j p : Nat} {x : Term signature}
    (h : (boundaryTest g).rayRef j p = some x) :
    (j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) ∨
      (j = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) g) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rw [ite_eq_right hj, RawConstellation.rayRef_disjointUnion] at h
    by_cases hj' : j / 2 % 2 = 0
    · rw [ite_eq_left hj'] at h
      obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
      exact .inr ⟨by omega, rfl, rfl⟩
    · rw [ite_eq_right hj'] at h
      simp [RawConstellation.rayRef, emptyTest, emptyConstellation] at h

/-- **The rays of `Φ ⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))`** (a private helper): `Φ`'s at even stars, the
point's at `(1, 0)` and the consumer's at `(3, 0)`. -/
private theorem rayRef_union_boundaryTest {Φ : RawConstellation signature} {k p : Nat}
    {x : Term signature} (h : (Φ.disjointUnion (boundaryTest g)).rayRef k p = some x) :
    (k % 2 = 0 ∧ Φ.rayRef (k / 2) p = some x) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) ∨
      (k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) g) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [ite_eq_right hk] at h
    rcases rayRef_boundaryTest h with ⟨h0, hp, hx⟩ | ⟨h1, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
    · exact .inr (.inr ⟨by omega, hp, hx⟩)

/-- **The rays of `x ↦ v` against `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`** (support; ledger S0.exec): the
constant's `+i(x)` at `(0, 0)` and `−o(v)` at `(0, 1)`, the point's `−i(inl ⋆)` at `(1, 0)` and the
consumer's `+o(g)` at `(3, 0)`. No choice. -/
theorem rayRef_constBoundary {k p : Nat} {x : Term signature}
    (h : ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
    (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) ∨
    (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) ∨
    (k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) g) := by
  rcases rayRef_union_boundaryTest h with ⟨hk, h⟩ | h | h
  · obtain ⟨h0, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩ := twoRayStar_rayRef h
    · exact .inl ⟨by omega, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The rays of the split against `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`** (support; ledger S0.exec): the
split's `+i(inl ⋆)` and `−o(v)` at `0`, and `+i(inr ⋆)` and `−o(v)` at `2`, the point's `−i(inl ⋆)`
at `(1, 0)` and the consumer's `+o(g)` at `(3, 0)`. No choice. -/
theorem rayRef_splitBoundary {k p : Nat} {x : Term signature}
    (h : ((splitArrow v).disjointUnion (boundaryTest g)).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm unitTerm)) ∨
    (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) ∨
    (k = 2 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)) ∨
    (k = 2 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v) ∨
    (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) ∨
    (k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) g) := by
  rcases rayRef_union_boundaryTest h with ⟨hk, h⟩ | h | h
  · rcases rayRef_splitArrow h with ⟨h0, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩ | ⟨h1, ⟨hp, hx⟩ | ⟨hp, hx⟩⟩
    · exact .inl ⟨by omega, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
    · exact .inr (.inr (.inl ⟨by omega, hp, hx⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, hp, hx⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- **The stars of `Φ ⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))`** (a private helper): `Φ`'s at even indices,
and the two test stars at `1` and `3`. -/
private theorem occurs_union_boundaryTest {Φ : RawConstellation signature} {k : Nat}
    (h : ((Φ.disjointUnion (boundaryTest g)) k).isSome) :
    (k % 2 = 0 ∧ (Φ (k / 2)).isSome) ∨ k = 1 ∨ k = 3 := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [ite_eq_right hk] at h
    change ((inputPoint.disjointUnion ((consumer (rootSite 1) g).disjointUnion emptyTest))
      (k / 2)).isSome at h
    unfold RawConstellation.disjointUnion at h
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_cons, List.length_nil] at this
      exact .inr (.inl (by omega))
    · rw [ite_eq_right hk'] at h
      by_cases hk'' : k / 2 / 2 % 2 = 0
      · rw [ite_eq_left hk''] at h
        have := RawConstellation.ofList_isSome_iff.mp h
        simp only [List.length_cons, List.length_nil] at this
        exact .inr (.inr (by omega))
      · rw [ite_eq_right hk''] at h
        simp [emptyTest, emptyConstellation] at h

/-- **The stars of `x ↦ v ⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))` are at `0`, `1` and `3`** (support;
ledger S0.exec). No choice. -/
theorem occurs_constBoundary {k : Nat}
    (h : (((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)) k).isSome) :
    k = 0 ∨ k = 1 ∨ k = 3 := by
  rcases occurs_union_boundaryTest h with ⟨hk, h⟩ | h | h
  · have := twoRayStar_isSome h
    exact .inl (by omega)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **The stars of the split `⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))` are at `0`, `1`, `2` and `3`**
(support; ledger S0.exec). No choice. -/
theorem occurs_splitBoundary {k : Nat}
    (h : (((splitArrow v).disjointUnion (boundaryTest g)) k).isSome) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  rcases occurs_union_boundaryTest h with ⟨hk, h⟩ | h | h
  · have := occurs_groundSplit.mp h
    rw [genValues_two] at this
    change k / 2 < 2 at this
    omega
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

end Rays

/-! ## Which rays are linked -/

section Links

variable {A : Bool → Nat → Prop} {v g : Term signature}

/-- **The selection matches the output site in both polarities** (a private helper): an arrow's
`−o(v)` and a consumer's `+o(g)` are dual when `v` and `g` unify. -/
private theorem dual_output (hA : MatchesBoth A) (hv : PlainTerm v) (hg : PlainTerm g)
    (hu : LocalisedStellar.Unifiable v g) :
    Dual A (LocalisedStellar.siteRay false (rootSite 1) v)
      (LocalisedStellar.siteRay true (rootSite 1) g) :=
  (dual_siteRay_iff_at hv hg).mpr ⟨hA.2.2, hA.2.1, rfl, rfl, hu⟩

/-- **The selection matches the input site in both polarities** (a private helper): an arrow's guard
`+i(t)` and the point's `−i(inl ⋆)` are dual when `t` unifies with `inl ⋆`. -/
private theorem dual_input (hA : MatchesBoth A) {t : Term signature} (ht : PlainTerm t)
    (hu : LocalisedStellar.Unifiable t (inlTerm unitTerm)) :
    Dual A (LocalisedStellar.siteRay true (rootSite 0) t)
      (LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm)) :=
  (dual_siteRay_iff_at ht plainTerm_inl).mpr ⟨hA.1.1, hA.1.2, rfl, rfl, hu⟩

/-- **In `x ↦ v ⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))`, the constant's guard and the point are linked,
and its output and the consumer, and nothing else** (support; ledger S0.duality), for a selection of
both boundary sites' colours, when `v` and `g` unify. No choice. -/
theorem linkedRefs_constBoundary_iff (hA : MatchesBoth A) (hv : PlainTerm v) (hg : PlainTerm g)
    (hu : LocalisedStellar.Unifiable v g) (a b : Nat × Nat) :
    ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
        (a = (0, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (0, 1)) := by
  have hi := dual_input hA plainTerm_X (LocalisedStellar.unifiable_X _)
  have ho := dual_output hA hv hg hu
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k, p⟩ := a
    obtain ⟨j, q⟩ := b
    have p0 := plainTerm_X
    have p1 := plainTerm_inl
    have s01 : rootSite 0 ≠ rootSite 1 := by decide
    have s10 : rootSite 1 ≠ rootSite 0 := by decide
    rcases rayRef_constBoundary hx with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases rayRef_constBoundary hy with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr (.inl ⟨rfl, rfl⟩)
        | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
        | exact absurd hd (not_dual_sameSign (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_site_ne (by assumption) (by assumption) (by assumption))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, _, rfl, rfl, hi⟩
    · exact ⟨_, _, rfl, rfl, hi.symm⟩
    · exact ⟨_, _, rfl, rfl, ho⟩
    · exact ⟨_, _, rfl, rfl, ho.symm⟩

/-- **In the split `⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))`, its first guard and the point are linked, and
each of its outputs with the consumer, and nothing else** (support; ledger S0.duality), for a
selection of both boundary sites' colours, when `v` and `g` unify: the second guard, `inr ⋆`, meets
no ray, and the consumer's ray has two partners. No choice. -/
theorem linkedRefs_splitBoundary_iff (hA : MatchesBoth A) (hv : PlainTerm v) (hg : PlainTerm g)
    (hu : LocalisedStellar.Unifiable v g) (a b : Nat × Nat) :
    ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A a b ↔
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
        (a = (0, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (0, 1)) ∨
        (a = (2, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (2, 1)) := by
  have hi := dual_input hA plainTerm_inl ⟨fun x => .var x, fun x => .var x, rfl⟩
  have ho := dual_output hA hv hg hu
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k, p⟩ := a
    obtain ⟨j, q⟩ := b
    have p1 := plainTerm_inl
    have p2 := plainTerm_inr
    have s01 : rootSite 0 ≠ rootSite 1 := by decide
    have s10 : rootSite 1 ≠ rootSite 0 := by decide
    have g12 : inlTerm unitTerm ≠ inrTerm unitTerm := inlTerm_ne_inrTerm
    have g21 : inrTerm unitTerm ≠ inlTerm unitTerm := fun h => inlTerm_ne_inrTerm h.symm
    have gl := ground_inl
    have gr := ground_inr
    rcases rayRef_splitBoundary hx with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;>
      rcases rayRef_splitBoundary hy with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr (.inl ⟨rfl, rfl⟩)
        | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        | exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
        | exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
        | exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
        | exact absurd hd (not_dual_sameSign (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_site_ne (by assumption) (by assumption) (by assumption))
        | exact absurd hd (not_dual_of_ground_ne (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, _, rfl, rfl, hi⟩
    · exact ⟨_, _, rfl, rfl, hi.symm⟩
    · exact ⟨_, _, rfl, rfl, ho⟩
    · exact ⟨_, _, rfl, rfl, ho.symm⟩
    · exact ⟨_, _, rfl, rfl, ho⟩
    · exact ⟨_, _, rfl, rfl, ho.symm⟩

end Links

/-! ## Every diagram is correct

One substitution per star solves every link (`RawConstellation.LinksSolvedBySubstitutions`): the
constant's guard `x` goes to `inl ⋆`, the consumer's guard `g` to `v`, and nothing else moves. -/

section Correct

variable {A : Bool → Nat → Prop} {v g : Term signature}

/-- Two site rays at one site are solved when their payloads are (a private helper). -/
private theorem solves_siteRay {θ θ' : Nat → Term signature} {b b' : Bool} {ℓ : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    (h : Term.subst θ t = Term.subst θ' s) :
    Term.subst θ (Term.underlying (LocalisedStellar.siteRay b ℓ t)) =
      Term.subst θ' (Term.underlying (LocalisedStellar.siteRay b' ℓ s)) := by
  rw [LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
    LocalisedStellar.subst_underlying_siteRay _ _ _ hs, h]

/-- The constant's union's substitutions (a private helper): `x := inl ⋆` at the constant's star,
`θ` at the consumer, nothing elsewhere. -/
private def constSubst (θ : Nat → Term signature) : Nat → Nat → Term signature
  | 0 => fun _ => inlTerm unitTerm
  | 3 => θ
  | _ => Term.var

/-- The split's union's substitutions (a private helper): `θ` at the consumer, nothing elsewhere. -/
private def splitSubst (θ : Nat → Term signature) : Nat → Nat → Term signature
  | 3 => θ
  | _ => Term.var

/-- **Every diagram of `x ↦ v ⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))` is correct** (support; ledger
S0.exec), when `θ` sends the consumer's guard `g` to the closed `v`: one substitution per star
solves every link (`RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect`). No choice. -/
theorem diagramsCorrect_constBoundary (hA : MatchesBoth A) (hv : Term.Ground v)
    (pv : PlainTerm v) (hg : PlainTerm g) (hu : LocalisedStellar.Unifiable v g)
    {θ : Nat → Term signature} (hθ : Term.subst θ g = v) :
    ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).DiagramsCorrect A := by
  refine RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect (κ := constSubst θ) ?_
  intro i j s s' hd
  rcases (linkedRefs_constBoundary_iff hA pv hg hu (i, s.index.val) (j, s'.index.val)).mp
      ⟨_, _, s.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : i = 0 := congrArg Prod.fst h1
    obtain rfl : j = 1 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay plainTerm_X plainTerm_inl
      (LocalisedStellar.subst_eq_self_of_ground ground_inl _).symm
  · obtain rfl : i = 1 := congrArg Prod.fst h1
    obtain rfl : j = 0 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay plainTerm_inl plainTerm_X
      (LocalisedStellar.subst_eq_self_of_ground ground_inl _)
  · obtain rfl : i = 0 := congrArg Prod.fst h1
    obtain rfl : j = 3 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay pv hg ((LocalisedStellar.subst_eq_self_of_ground hv _).trans hθ.symm)
  · obtain rfl : i = 3 := congrArg Prod.fst h1
    obtain rfl : j = 0 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay hg pv (hθ.trans (LocalisedStellar.subst_eq_self_of_ground hv _).symm)

/-- **Every diagram of the split `⊎ ([−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅))` is correct** (support; ledger
S0.exec), when `θ` sends the consumer's guard `g` to the closed `v`. No choice. -/
theorem diagramsCorrect_splitBoundary (hA : MatchesBoth A) (hv : Term.Ground v)
    (pv : PlainTerm v) (hg : PlainTerm g) (hu : LocalisedStellar.Unifiable v g)
    {θ : Nat → Term signature} (hθ : Term.subst θ g = v) :
    ((splitArrow v).disjointUnion (boundaryTest g)).DiagramsCorrect A := by
  refine RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect (κ := splitSubst θ) ?_
  intro i j s s' hd
  have eo : Term.subst Term.var v = Term.subst θ g :=
    (LocalisedStellar.subst_eq_self_of_ground hv _).trans hθ.symm
  rcases (linkedRefs_splitBoundary_iff hA pv hg hu (i, s.index.val) (j, s'.index.val)).mp
      ⟨_, _, s.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : i = 0 := congrArg Prod.fst h1
    obtain rfl : j = 1 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay plainTerm_inl plainTerm_inl rfl
  · obtain rfl : i = 1 := congrArg Prod.fst h1
    obtain rfl : j = 0 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay plainTerm_inl plainTerm_inl rfl
  · obtain rfl : i = 0 := congrArg Prod.fst h1
    obtain rfl : j = 3 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay pv hg eo
  · obtain rfl : i = 3 := congrArg Prod.fst h1
    obtain rfl : j = 0 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay hg pv eo.symm
  · obtain rfl : i = 2 := congrArg Prod.fst h1
    obtain rfl : j = 3 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay pv hg eo
  · obtain rfl : i = 3 := congrArg Prod.fst h1
    obtain rfl : j = 2 := congrArg Prod.fst h2
    rw [LocalisedStellar.value_of_rayRef s h1 rfl, LocalisedStellar.value_of_rayRef s' h2 rfl]
    exact solves_siteRay hg pv eo.symm

end Correct

/-! ## Diagrams found by saturation, and embeddings that are isomorphisms

Two facts about the library's ray-injective diagrams presented on one raw constellation, for any
links. A saturated diagram uses every port that a link could use, so at a linked reference it has
an edge, whose other end is at a partner (`exists_edgeAt`). An embedding of a diagram none of whose
free ports is linkable into a ray-injective diagram is an isomorphism
(`sourceDiagram_eq_of_embedding`), the library's sealed-boundary argument
(`incidence_complete_embedding_is_iso`). With them, a class is found from one of its vertices, and
no hypothesis of at most one partner per ray is needed. -/

section Saturation

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- **A linked reference gives a dependency edge** (support; ledger S0.exec). No choice. -/
theorem exists_edge_of_linkedRefs {i p j q : Nat} (h : R.LinkedRefs A (i, p) (j, q)) :
    ∃ e : DependencyEdge R A, e.source = i ∧ e.target = j ∧ e.left.index.val = p ∧
      e.right.index.val = q := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact ⟨⟨i, j, r, s, hd⟩, rfl, rfl, hr, hs⟩

/-- **A saturated diagram has an edge at every linked port, to a partner** (support; ledger
S0.exec): if the reference of the port `(u, p)` of a diagram presented on `R` is linked, and no free
port of the diagram is linkable, some edge `a` joins `(u, p)` to a port `(w, q)` whose reference is
linked to `(u, p)`'s, in one orientation or the other. Choice: through `Classical.byContradiction`.
-/
theorem exists_edgeAt {ε : PresentedDiagram R A}
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver ε) p →
      ¬ (presentedDiagramOver ε).Linkable p)
    (u : Fin ε.presentation.graph.vertexCount) {p : Nat} {b : Nat × Nat}
    (hl : R.LinkedRefs A (ε.presentation.map.vertex u, p) b) :
    ∃ (a : Fin ε.presentation.graph.edgeCount) (w : Fin ε.presentation.graph.vertexCount) (q : Nat),
      R.LinkedRefs A (ε.presentation.map.vertex u, p) (ε.presentation.map.vertex w, q) ∧
        SameUndirectedLink (⟨u, p⟩ : RayPort ε.presentation.graph) ⟨w, q⟩
          (ε.presentation.leftPort a) (ε.presentation.rightPort a) := by
  obtain ⟨x, y, hx, hy, hd⟩ := hl
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  have hinc : PortIncident (presentedDiagramOver ε) ⟨u, p⟩ := Classical.byContradiction fun hni =>
    hsat _ hni ⟨true, ⟨_, _, r, s, hd⟩, rfl, hr⟩
  obtain ⟨a, ha | ha⟩ := hinc
  · have hsrc : ε.presentation.graph.source a = u := congrArg RayPort.vertex ha
    have hpos : (ε.presentation.map.edge a).left.index.val = p := congrArg RayPort.position ha
    refine ⟨a, ε.presentation.graph.target a, (ε.presentation.map.edge a).right.index.val,
      ⟨_, _, ?_, ?_, (ε.presentation.map.edge a).dual⟩, .inl ⟨ha.symm, rfl⟩⟩
    · show R.rayRef (ε.presentation.map.vertex u) p = _
      rw [← hpos, ← hsrc, ← ε.presentation.map.preservesSource a]
      exact (ε.presentation.map.edge a).left.rayRef_eq
    · show R.rayRef (ε.presentation.map.vertex (ε.presentation.graph.target a)) _ = _
      rw [← ε.presentation.map.preservesTarget a]
      exact (ε.presentation.map.edge a).right.rayRef_eq
  · have htgt : ε.presentation.graph.target a = u := congrArg RayPort.vertex ha
    have hpos : (ε.presentation.map.edge a).right.index.val = p := congrArg RayPort.position ha
    refine ⟨a, ε.presentation.graph.source a, (ε.presentation.map.edge a).left.index.val,
      ⟨_, _, ?_, ?_, (ε.presentation.map.edge a).dual.symm⟩, .inr ⟨ha.symm, rfl⟩⟩
    · show R.rayRef (ε.presentation.map.vertex u) p = _
      rw [← hpos, ← htgt, ← ε.presentation.map.preservesTarget a]
      exact (ε.presentation.map.edge a).right.rayRef_eq
    · show R.rayRef (ε.presentation.map.vertex (ε.presentation.graph.source a)) _ = _
      rw [← ε.presentation.map.preservesSource a]
      exact (ε.presentation.map.edge a).left.rayRef_eq

/-- **An embedding of a diagram with no linkable free port into a ray-injective diagram is an
isomorphism** (support; ledger S0.exec), for two diagrams presented on one raw constellation: a new
edge at an old vertex would leave through a free port of the old diagram
(`new_left_edge_forces_free_port`, `new_right_edge_forces_free_port`), which the new edge's link
makes linkable; so the embedding is complete at its vertices, and an isomorphism
(`incidence_complete_embedding_is_iso`). The argument of `rayInjectiveSaturated_of_not_linkable`,
read for one embedding. Choice: through `Classical.byContradiction`. -/
theorem sourceDiagram_eq_of_embedding {δ ε : PresentedDiagram R A}
    (f : DiagramEmbedding (presentedDiagramOver δ) (presentedDiagramOver ε))
    (hi : DiagramRayInjective (presentedDiagramOver ε))
    (hseal : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p) :
    sourceDiagramOf (presentedDiagramOver δ) = sourceDiagramOf (presentedDiagramOver ε) := by
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f
    (fun v e hsrc => Classical.byContradiction fun hnot => by
      have hnew : ∀ t, f.edge.forward t ≠ e := fun t ht => hnot ⟨t, ht⟩
      refine hseal _ (new_left_edge_forces_free_port f hi v e hsrc hnew).2
        ⟨true, ε.presentation.map.edge e, ?_, rfl⟩
      show (ε.presentation.map.edge e).source = δ.presentation.map.vertex v
      rw [ε.presentation.map.preservesSource e]
      exact (congrArg ε.presentation.map.vertex hsrc).trans (f.starLabel v).symm)
    (fun v e hdst => Classical.byContradiction fun hnot => by
      have hnew : ∀ t, f.edge.forward t ≠ e := fun t ht => hnot ⟨t, ht⟩
      refine hseal _ (new_right_edge_forces_free_port f hi v e hdst hnew).2
        ⟨false, ε.presentation.map.edge e, ?_, rfl⟩
      show (ε.presentation.map.edge e).target = δ.presentation.map.vertex v
      rw [ε.presentation.map.preservesTarget e]
      exact (congrArg ε.presentation.map.vertex hdst).trans (f.starLabel v).symm)
  exact sourceDiagram_eq_of_iso iso

/-- **A class's representative on `R` uses every linkable port** (a private helper): saturation of
`d.onRaw`, by #185's criterion (`rayInjectiveSaturated_iff_not_linkable`). -/
private theorem onRaw_sealed (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∀ p, ¬ PortIncident (presentedDiagramOver d.onRaw) p →
      ¬ (presentedDiagramOver d.onRaw).Linkable p :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

end Saturation

/-! ## The fork: one star with two leaves

The diagram of the arrow's first star at `0`, linked at its ray `0` to the point at `1` and at its
ray `1` to the consumer at `3`: three vertices and two edges. Over any raw constellation with these
two links. -/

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

/-- The fork's labels: the centre `0` and the leaves `1` and `3`. -/
private def forkLabel : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3

private theorem forkLabel_injective {i j : Fin 3} (h : forkLabel i = forkLabel j) : i = j := by
  match i, j, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, h => simp [forkLabel] at h
  | ⟨0, _⟩, ⟨2, _⟩, h => simp [forkLabel] at h
  | ⟨1, _⟩, ⟨0, _⟩, h => simp [forkLabel] at h
  | ⟨1, _⟩, ⟨2, _⟩, h => simp [forkLabel] at h
  | ⟨2, _⟩, ⟨0, _⟩, h => simp [forkLabel] at h
  | ⟨2, _⟩, ⟨1, _⟩, h => simp [forkLabel] at h

/-- The fork's edges: the first link, then the second. -/
private def forkEdge (e₀ e₁ : DependencyEdge R A) : Fin 2 → DependencyEdge R A
  | ⟨0, _⟩ => e₀
  | ⟨1, _⟩ => e₁

private theorem forkEdge_left (e₀ e₁ : DependencyEdge R A) (h₀l : e₀.left.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (e : Fin 2) : (forkEdge e₀ e₁ e).left.index.val = e.val := by
  match e with
  | ⟨0, _⟩ => exact h₀l
  | ⟨1, _⟩ => exact h₁l

/-- **The fork, presented on `R`** (a private helper): the centre `0`, linked by `e₀` from its ray
`0` to the star `1`, and by `e₁` from its ray `1` to the star `3`. -/
private def forkPresented (e₀ e₁ : DependencyEdge R A) (h₀s : e₀.source = 0)
    (h₀t : e₀.target = 1) (h₁s : e₁.source = 0) (h₁t : e₁.target = 3) : PresentedDiagram R A where
  presentation :=
    { graph := forkGraph
      map :=
        { vertex := forkLabel
          vertexDefined := fun k => match k with
            | ⟨0, _⟩ => by
                show (R 0).isSome = true
                rw [← h₀s, e₀.left.found]
                rfl
            | ⟨1, _⟩ => by
                show (R 1).isSome = true
                rw [← h₀t, e₀.right.found]
                rfl
            | ⟨2, _⟩ => by
                show (R 3).isSome = true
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

variable {e₀ e₁ : DependencyEdge R A} {h₀s : e₀.source = 0} {h₀t : e₀.target = 1}
  {h₁s : e₁.source = 0} {h₁t : e₁.target = 3}

/-- The fork is ray-injective: its centre's two edges leave from two positions (a private
helper). -/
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

/-- The fork uses every port of its three stars, when the centre has two rays and each leaf one (a
private helper). -/
private theorem fork_closed (h₀l : e₀.left.index.val = 0) (h₀r : e₀.right.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (h₁r : e₁.right.index.val = 0)
    (hrays : ∀ k p x, R.rayRef k p = some x →
      (k = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0)) :
    DiagramClosed (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)) := by
  have key : ∀ (k : Fin 3) (pp : Nat) (x : Term signature), R.rayRef (forkLabel k) pp = some x →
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
  have hrr : R.rayRef (forkLabel pv) pp = some r.value := by
    have h := r.rayRef_eq
    rw [show r.index.val = pp from hr] at h
    exact h
  exact hni (key pv pp _ hrr)

/-- The fork's vertices in another diagram (a private helper): the centre to `u`, the leaves to `w₁`
and `w₃`. -/
private def forkVertices {n : Nat} (u w₁ w₃ : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w₁
  | ⟨2, _⟩ => w₃

/-- The fork's edges in another diagram (a private helper). -/
private def forkEdges {m : Nat} (a₀ a₁ : Fin m) : Fin 2 → Fin m
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

/-- **The fork's embedding into a diagram with the same three stars and two links** (a private
helper): its centre to `u`, its leaves to `w₁` and `w₃`, its edges to `a₀` and `a₁`. -/
private def forkEmbedding (h₀l : e₀.left.index.val = 0) (h₀r : e₀.right.index.val = 0)
    (h₁l : e₁.left.index.val = 1) (h₁r : e₁.right.index.val = 0) {ε : PresentedDiagram R A}
    (u w₁ w₃ : Fin ε.presentation.graph.vertexCount)
    (a₀ a₁ : Fin ε.presentation.graph.edgeCount)
    (hu : ε.presentation.map.vertex u = 0) (hw₁ : ε.presentation.map.vertex w₁ = 1)
    (hw₃ : ε.presentation.map.vertex w₃ = 3)
    (ha₀ : SameUndirectedLink (⟨u, 0⟩ : RayPort ε.presentation.graph) ⟨w₁, 0⟩
      (ε.presentation.leftPort a₀) (ε.presentation.rightPort a₀))
    (ha₁ : SameUndirectedLink (⟨u, 1⟩ : RayPort ε.presentation.graph) ⟨w₃, 0⟩
      (ε.presentation.leftPort a₁) (ε.presentation.rightPort a₁)) :
    DiagramEmbedding (presentedDiagramOver (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t))
      (presentedDiagramOver ε) :=
  have hl : ∀ k : Fin 3, ε.presentation.map.vertex (forkVertices u w₁ w₃ k) = forkLabel k :=
    fun k => match k with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hw₁
      | ⟨2, _⟩ => hw₃
  have hne : a₀ ≠ a₁ := fun h => by
    rw [h] at ha₀
    have h01 : (⟨u, 0⟩ : RayPort ε.presentation.graph) ≠ ⟨u, 1⟩ :=
      fun e => Nat.zero_ne_one (congrArg RayPort.position e)
    have hu3 : (⟨u, 0⟩ : RayPort ε.presentation.graph) ≠ ⟨w₃, 0⟩ := fun e =>
      absurd (hu.symm.trans ((congrArg ε.presentation.map.vertex (congrArg RayPort.vertex e)).trans
        hw₃)) (by decide)
    rcases ha₀ with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rcases ha₁ with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact h01 (h0.trans h1.symm)
    · exact hu3 (h0.trans h3.symm)
    · exact hu3 (h0.trans h3.symm)
    · exact h01 (h0.trans h1.symm)
  { vertex :=
      { forward := forkVertices u w₁ w₃
        injective := fun i j h => forkLabel_injective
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

/-- **The fork's class, and every class with a vertex at its centre** (support; ledger S0.exec):
when `R`'s reference `(0, 0)` is linked to `(1, 0)` and nothing else, `(0, 1)` to `(3, 0)` and
nothing else, the star `0` has rays at `0` and `1` only, the stars `1` and `3` at `0` only, and
every diagram of `R` is correct, the fork is a correct saturated class: closed, so saturated
(`RayInjectiveCorrectSaturatedDiagram.ofClosed`), on the stars `0`, `1` and `3` with two edges,
and its entry is the empty star `[]` (`rayInjectiveExecution_ofClosed`). Every class with a vertex
at the star `0` is it: saturation puts an edge at each of that vertex's two rays, to the partners'
stars (`exists_edgeAt`), so the fork embeds in the class's representative, and the embedding is an
isomorphism (`sourceDiagram_eq_of_embedding`). Other links of `R`, a ray of `3` with several
partners among them, change nothing. Choice: through the class carrier and the classification. -/
theorem exists_forkClass (hL0 : ∀ b, R.LinkedRefs A (0, 0) b ↔ b = (1, 0))
    (hL1 : ∀ b, R.LinkedRefs A (0, 1) b ↔ b = (3, 0))
    (hrays : ∀ k p x, R.rayRef k p = some x →
      (k = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0))
    (hcorr : R.DiagramsCorrect A) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars c [0, 1, 3] 2 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU c = UnorderedAlphaStar.empty) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = 0) → d = c := by
  obtain ⟨e₀, h₀s, h₀t, h₀l, h₀r⟩ := exists_edge_of_linkedRefs ((hL0 _).mpr rfl)
  obtain ⟨e₁, h₁s, h₁t, h₁l, h₁r⟩ := exists_edge_of_linkedRefs ((hL1 _).mpr rfl)
  have hi := fork_rayInjective (h₀s := h₀s) (h₀t := h₀t) (h₁s := h₁s) (h₁t := h₁t) h₀l h₁l
  have hcl := fork_closed (h₀s := h₀s) (h₀t := h₀t) (h₁s := h₁s) (h₁t := h₁t) h₀l h₀r h₁l h₁r
    hrays
  have hc := hcorr (forkPresented e₀ e₁ h₀s h₀t h₁s h₁t)
  refine ⟨RayInjectiveCorrectSaturatedDiagram.ofClosed _ hi hcl hc,
    ⟨_, rfl, rfl, rfl, fun k => ?_⟩, fun hMGU => rayInjectiveExecution_ofClosed hMGU _ hi hcl hc,
    fun d ⟨u, hu⟩ => ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  · have hsat := onRaw_sealed d
    obtain ⟨a₀, w₁, q₁, hl₀, ha₀⟩ := exists_edgeAt hsat u (p := 0) (b := (1, 0))
      (by rw [hu]; exact (hL0 _).mpr rfl)
    obtain ⟨a₁, w₃, q₃, hl₁, ha₁⟩ := exists_edgeAt hsat u (p := 1) (b := (3, 0))
      (by rw [hu]; exact (hL1 _).mpr rfl)
    rw [hu] at hl₀ hl₁
    obtain ⟨hw₁, rfl⟩ := Prod.mk.inj ((hL0 _).mp hl₀)
    obtain ⟨hw₃, rfl⟩ := Prod.mk.inj ((hL1 _).mp hl₁)
    have h := sourceDiagram_eq_of_embedding
      (forkEmbedding h₀l h₀r h₁l h₁r u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₀ ha₁) d.onRaw_rayInjective
      fun p hni hl => hcl ⟨p, hl.portAvailable, hni⟩
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

end Fork

/-! ## One link, with a free ray

The diagram of one link from the ray `1` of a star `i` to the ray `0` of a star `j`, whose other
ray, `0` of `i`, has no partner: two vertices and one edge, with one free ray. -/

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

private theorem legLabel_getElem {i j : Nat} (k : Fin 2) : [i, j][k.val]? = some (legLabel i j k) :=
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **The diagram of one link `e`, presented on `R`** (a private helper). -/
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

/-- **A linkable port of a diagram presented on `R` is at a linked reference** (support; ledger
S0.exec). No choice. -/
theorem linkedRefs_of_linkable {δ : PresentedDiagram R A} {p : RayPort δ.presentation.graph}
    (h : (presentedDiagramOver δ).Linkable p) :
    ∃ b, R.LinkedRefs A (δ.presentation.map.vertex p.vertex, p.position) b := by
  obtain ⟨out, d, h1, h2⟩ := h
  cases out with
  | true =>
      have h1' : d.source = δ.presentation.map.vertex p.vertex := h1
      have h2' : d.left.index.val = p.position := h2
      refine ⟨(d.target, d.right.index.val), _, _, ?_, d.right.rayRef_eq, d.dual⟩
      show R.rayRef (δ.presentation.map.vertex p.vertex) p.position = _
      rw [← h1', ← h2']
      exact d.left.rayRef_eq
  | false =>
      have h1' : d.target = δ.presentation.map.vertex p.vertex := h1
      have h2' : d.right.index.val = p.position := h2
      refine ⟨(d.source, d.left.index.val), _, _, ?_, d.left.rayRef_eq, d.dual.symm⟩
      show R.rayRef (δ.presentation.map.vertex p.vertex) p.position = _
      rw [← h1', ← h2']
      exact d.right.rayRef_eq

/-- The leg's vertices in another diagram (a private helper). -/
private def legVertices {n : Nat} (u w : Fin n) : Fin 2 → Fin n
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w

/-- **The leg's embedding into a diagram with the same link** (a private helper): its source to
`u`, its target to `w`, its edge to `a`. -/
private def legEmbedding {i j : Nat} (hij : i ≠ j) {e : DependencyEdge R A}
    (hs : e.source = i) (htg : e.target = j) (hl : e.left.index.val = 1)
    (hrr : e.right.index.val = 0) {ε : PresentedDiagram R A}
    (u w : Fin ε.presentation.graph.vertexCount) (a : Fin ε.presentation.graph.edgeCount)
    (hu : ε.presentation.map.vertex u = i) (hw : ε.presentation.map.vertex w = j)
    (ha : SameUndirectedLink (⟨u, 1⟩ : RayPort ε.presentation.graph) ⟨w, 0⟩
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

/-- **The leg's class, and every class with a vertex at its source** (support; ledger S0.exec): when
`R`'s reference `(i, 1)` is linked to `(j, 0)` and nothing else, `(i, 0)` to nothing, the star `i`
has rays at `0` and `1` only, the star `j` at `0` only, the ray at `(i, 0)` is a site ray with a
closed payload, and every diagram of `R` is correct, the diagram of the link is a correct saturated
class, on the stars `i` and `j` with one edge, saturated since its one free port, at `(i, 0)`, is
linkable to nothing (`rayInjectiveSaturated_of_not_linkable`), and its entry is that ray alone
(`rayInjectiveExecution_ground_eq`). Every class with a vertex at the star `i` is it, by the same
embedding argument as the fork's. Choice: through the class carrier and the classification. -/
theorem exists_legClass {i j : Nat} (hij : i ≠ j) (hL : ∀ b, R.LinkedRefs A (i, 1) b ↔ b = (j, 0))
    (hfree : ∀ b, ¬ R.LinkedRefs A (i, 0) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = 0 ∨ p = 1) ∧ (k = j → p = 0))
    {s : Bool} {ℓ : StableSite} {t : Term signature} (ht : Term.Ground t)
    (hr : R.rayRef i 0 = some (LocalisedStellar.siteRay s ℓ t)) (hcorr : R.DiagramsCorrect A) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars c [i, j] 1 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU c =
        Quotient.mk _ (unaryStar (LocalisedStellar.siteRay s ℓ t))) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = i) → d = c := by
  obtain ⟨e, hs, htg, hl, hrr⟩ := exists_edge_of_linkedRefs ((hL _).mpr rfl)
  let D := legPresented e
  let δ := presentedDiagramOver D
  have hi : DiagramRayInjective δ := fun _ f g _ _ => legGraph_edge_eq f g
  have hlab : ∀ k : Fin 2, D.presentation.map.vertex k = legLabel i j k := fun k => match k with
    | ⟨0, _⟩ => hs
    | ⟨1, _⟩ => htg
  have hports : ∀ p : RayPort legGraph, PortIncident δ p ↔ p = ⟨0, 1⟩ ∨ p = ⟨1, 0⟩ := by
    intro p
    have hl' : δ.diagram.presentation.leftPort (0 : Fin 1) = (⟨0, 1⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hl
    have hr' : δ.diagram.presentation.rightPort (0 : Fin 1) = (⟨1, 0⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hrr
    constructor
    · rintro ⟨f, hf | hf⟩
      · rw [legGraph_edge_eq f 0, hl'] at hf
        exact .inl hf.symm
      · rw [legGraph_edge_eq f 0, hr'] at hf
        exact .inr hf.symm
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 1), .inl hl'⟩
      · exact ⟨(0 : Fin 1), .inr hr'⟩
  -- the ports of the leg's stars, at their references
  have hpos : ∀ (k : Fin 2) (q : Nat) (x : Term signature),
      R.rayRef (legLabel i j k) q = some x →
        (legLabel i j k = i ∧ k.val = 0 ∧ (q = 0 ∨ q = 1)) ∨ (k.val = 1 ∧ q = 0) :=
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
    rcases hpos pv pp x hx' with ⟨hli, hv0, rfl | rfl⟩ | ⟨hv1, rfl⟩
    · rw [hli] at hx'
      exact hfree b ⟨x, y, hx', hy, hd⟩
    · exact hni ((hports _).mpr (.inl (congrArg (fun k => (⟨k, 1⟩ : RayPort legGraph))
        (Fin.ext hv0))))
    · exact hni ((hports _).mpr (.inr (congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph))
        (Fin.ext hv1))))
  have hsat := rayInjectiveSaturated_of_not_linkable δ hi hseal
  let c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A :=
    ⟨⟨sourceDiagramOf δ, hi⟩, hsat, hcorr D⟩
  -- the one free port, at `(i, 0)`
  obtain ⟨r0, hr0, hr0v⟩ := RawConstellation.exists_ray_of_rayRef hr
  have hfreeP : FreePort δ (⟨0, 0⟩ : RayPort legGraph) := by
    refine ⟨portAvailable_of_ray δ (⟨0, 0⟩ : RayPort legGraph) (r0.castOcc hs.symm) hr0,
      fun h => ?_⟩
    rcases (hports _).mp h with h | h
    · exact Nat.zero_ne_one (congrArg RayPort.position h)
    · exact Nat.zero_ne_one (congrArg (fun p => p.vertex.val) h)
  have honly : ∀ p : RayPort legGraph, FreePort δ p → p = ⟨0, 0⟩ := by
    rintro ⟨pv, pp⟩ ⟨hav, hni⟩
    obtain ⟨r', hr'⟩ := δ.rawRayAtAvailablePort ⟨pv, pp⟩ hav
    have hx : R.rayRef (legLabel i j pv) pp = some r'.value := by
      have h := r'.rayRef_eq
      rw [show r'.index.val = pp from hr'] at h
      exact hray pv pp _ h
    rcases hpos pv pp _ hx with ⟨-, hv0, rfl | rfl⟩ | ⟨hv1, rfl⟩
    · exact congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph)) (Fin.ext hv0)
    · exact absurd ((hports _).mpr (.inl (congrArg (fun k => (⟨k, 1⟩ : RayPort legGraph))
        (Fin.ext hv0)))) hni
    · exact absurd ((hports _).mpr (.inr (congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph))
        (Fin.ext hv1)))) hni
  let ord : IndexBijection (Fin 1) {p : RayPort δ.graph // FreePort δ p} :=
    { forward := fun _ => ⟨(⟨0, 0⟩ : RayPort legGraph), hfreeP⟩
      backward := fun _ => 0
      leftInv := fun k => Fin.ext (by
        have hk : k.val < 1 := k.isLt
        show 0 = k.val
        omega)
      rightInv := fun p => Subtype.ext (honly p.val p.property).symm }
  refine ⟨c, ⟨δ, rfl, rfl, rfl, fun k => ?_⟩, fun hMGU => ?_, fun d ⟨u, hu⟩ => ?_⟩
  · show [i, j][k.val]? = some (D.presentation.map.vertex k)
    rw [hlab k]
    exact legLabel_getElem k
  · exact rayInjectiveExecution_ground_eq hMGU δ rfl
      (fun _ => LocalisedStellar.siteRay s ℓ t)
      (fun _ x ⟨_, hx⟩ => Term.ground_iff_forall_not_hasVar.mp ht x hx) ord
      (fun _ => (DiagramOver.freeRayValue_eq δ ⟨(⟨0, 0⟩ : RayPort legGraph), hfreeP⟩
        (r0.castOcc hs.symm) hr0).trans hr0v)
  · have hsatd := onRaw_sealed d
    obtain ⟨a, w, q, hla, ha⟩ := exists_edgeAt hsatd u (p := 1) (b := (j, 0))
      (by rw [hu]; exact (hL _).mpr rfl)
    rw [hu] at hla
    obtain ⟨hw, rfl⟩ := Prod.mk.inj ((hL _).mp hla)
    have h := sourceDiagram_eq_of_embedding (legEmbedding hij hs htg hl hrr u w a hu hw ha)
      d.onRaw_rayInjective hseal
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

end Leg

/-! ## The census at the two separate unary stars -/

section Census

variable {A : Bool → Nat → Prop} {v g : Term signature}

/-- **The constant's union: one class, closed, with entry `[]`** (support; ledger S0.exec), for a
selection of both boundary sites' colours, a closed `v`, and a consumer's guard `g` that `θ` sends
to `v`. Its two links make it the fork (`exists_forkClass`); every class has a vertex at the
constant's star, since a vertex at a test star has an edge, by saturation, whose other end is at
that star's one partner, the constant's (`exists_edgeAt`). Choice: through the class carrier. -/
theorem constBoundary_class (hA : MatchesBoth A) (hv : Term.Ground v) (pv : PlainTerm v)
    (hg : PlainTerm g) (hu : LocalisedStellar.Unifiable v g) {θ : Nat → Term signature}
    (hθ : Term.subst θ g = v) :
    ∃ c : Classes A (CoproductContexts.constArrow v) (boundaryTest g),
      (∀ d, d = c) ∧ OnStars c [0, 1, 3] 2 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c = UnorderedAlphaStar.empty := by
  have hL := linkedRefs_constBoundary_iff hA pv hg hu
  have hL0 : ∀ b, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A
      (0, 0) b ↔ b = (1, 0) := fun b => by rw [hL]; simp
  have hL1 : ∀ b, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A
      (0, 1) b ↔ b = (3, 0) := fun b => by rw [hL]; simp
  have hL10 : ∀ b, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A
      (1, 0) b ↔ b = (0, 0) := fun b => by rw [hL]; simp
  have hL30 : ∀ b, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).LinkedRefs A
      (3, 0) b ↔ b = (0, 1) := fun b => by rw [hL]; simp
  have hrays : ∀ k p x, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).rayRef
      k p = some x → (k = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0) := by
    intro k p x h
    rcases rayRef_constBoundary h with
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp
  obtain ⟨c, hOn, hE, hall⟩ := exists_forkClass hL0 hL1 hrays
    (diagramsCorrect_constBoundary hA hv pv hg hu hθ)
  refine ⟨c, fun d => hall d ?_, hOn, hE⟩
  have hsat := onRaw_sealed d
  let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  rcases occurs_constBoundary (d.onRaw.presentation.map.vertexDefined v₀) with h | h | h
  · exact ⟨v₀, h⟩
  · obtain ⟨-, w, q, hl, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (0, 0))
      (by rw [h]; exact (hL10 _).mpr rfl)
    rw [h] at hl
    exact ⟨w, (Prod.mk.inj ((hL10 _).mp hl)).1⟩
  · obtain ⟨-, w, q, hl, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (0, 1))
      (by rw [h]; exact (hL30 _).mpr rfl)
    rw [h] at hl
    exact ⟨w, (Prod.mk.inj ((hL30 _).mp hl)).1⟩

/-- **The split's union: the fork on its first star and the leg of its second star** (support;
ledger S0.exec), with the hypotheses of `constBoundary_class`: two classes, distinct, and no other:
the fork on the stars `0`, `1` and `3`, closed, with entry `[]` (`exists_forkClass`), and the leg
from the second star at `2` to the consumer at `3`, whose free ray `+i(inr ⋆)` is its entry
(`exists_legClass`). Every class has a vertex at `0` or at `2`: a vertex at the point has an edge
to `0`, and a vertex at the consumer an edge to `0` or to `2`, the consumer's ray having two
partners. Choice: through the class carrier. -/
theorem splitBoundary_classes (hA : MatchesBoth A) (hv : Term.Ground v) (pv : PlainTerm v)
    (hg : PlainTerm g) (hu : LocalisedStellar.Unifiable v g) {θ : Nat → Term signature}
    (hθ : Term.subst θ g = v) :
    ∃ c₁ c₂ : Classes A (splitArrow v) (boundaryTest g),
      c₁ ≠ c₂ ∧ (∀ d, d = c₁ ∨ d = c₂) ∧ OnStars c₁ [0, 1, 3] 2 ∧ OnStars c₂ [2, 3] 1 ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU c₁ = UnorderedAlphaStar.empty ∧
          rayInjectiveExecution hMGU c₂ = unmatchedInputStar := by
  have hL := linkedRefs_splitBoundary_iff hA pv hg hu
  have hL0 : ∀ b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (0, 0) b ↔
      b = (1, 0) := fun b => by rw [hL]; simp
  have hL1 : ∀ b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (0, 1) b ↔
      b = (3, 0) := fun b => by rw [hL]; simp
  have hL2 : ∀ b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (2, 1) b ↔
      b = (3, 0) := fun b => by rw [hL]; simp
  have hL20 : ∀ b, ¬ ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (2, 0) b :=
    fun b h => by rw [hL] at h; simp at h
  have hL10 : ∀ b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (1, 0) b ↔
      b = (0, 0) := fun b => by rw [hL]; simp
  have hL30 : ∀ b, ((splitArrow v).disjointUnion (boundaryTest g)).LinkedRefs A (3, 0) b ↔
      b = (0, 1) ∨ b = (2, 1) := fun b => by rw [hL]; simp
  have hrays : ∀ k p x, ((splitArrow v).disjointUnion (boundaryTest g)).rayRef k p = some x →
      (k = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0) := by
    intro k p x h
    rcases rayRef_splitBoundary h with
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ <;> simp
  have hrays' : ∀ k p x, ((splitArrow v).disjointUnion (boundaryTest g)).rayRef k p = some x →
      (k = 2 → p = 0 ∨ p = 1) ∧ (k = 3 → p = 0) := by
    intro k p x h
    rcases rayRef_splitBoundary h with
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ <;> simp
  have hcorr := diagramsCorrect_splitBoundary hA hv pv hg hu hθ
  obtain ⟨c₁, hOn₁, hE₁, hall₁⟩ := exists_forkClass hL0 hL1 hrays hcorr
  obtain ⟨c₂, hOn₂, hE₂, hall₂⟩ := exists_legClass (i := 2) (j := 3) (by decide) hL2 hL20 hrays'
    ground_inr rfl hcorr
  refine ⟨c₁, c₂, ne_of_onStars hOn₁ hOn₂ (by decide), fun d => ?_, hOn₁, hOn₂,
    fun hMGU => ⟨hE₁ hMGU, hE₂ hMGU⟩⟩
  have hsat := onRaw_sealed d
  let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  rcases occurs_splitBoundary (d.onRaw.presentation.map.vertexDefined v₀) with h | h | h | h
  · exact .inl (hall₁ d ⟨v₀, h⟩)
  · obtain ⟨-, w, q, hl, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (0, 0))
      (by rw [h]; exact (hL10 _).mpr rfl)
    rw [h] at hl
    exact .inl (hall₁ d ⟨w, (Prod.mk.inj ((hL10 _).mp hl)).1⟩)
  · exact .inr (hall₂ d ⟨v₀, h⟩)
  · obtain ⟨-, w, q, hl, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (0, 1))
      (by rw [h]; exact (hL30 _).mpr (.inl rfl))
    rw [h] at hl
    rcases (hL30 _).mp hl with hw | hw
    · exact .inl (hall₁ d ⟨w, (Prod.mk.inj hw).1⟩)
    · exact .inr (hall₂ d ⟨w, (Prod.mk.inj hw).1⟩)

/-- **The empty star and the unmatched input ray are distinct entries** (support; ledger S0.exec):
no ray against one (`UnorderedAlphaStar.size`). No choice. -/
theorem empty_ne_unmatchedInputStar :
    (UnorderedAlphaStar.empty : UnorderedAlphaStar signature) ≠ unmatchedInputStar := fun h => by
  have h' := congrArg UnorderedAlphaStar.size h
  change 0 = 1 at h'
  omega

/-- **The census at `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, for a consumer's guard that `θ` sends to `v`**
(support; ledger S0.exec): `boundaryTestCensusAt v g`, from the links
(`linkedRefs_constBoundary_iff`, `linkedRefs_splitBoundary_iff`) and the classes
(`constBoundary_class`, `splitBoundary_classes`). Choice: through the class carrier. -/
theorem boundaryTestCensusAt_of (hv : Term.Ground v) (pv : PlainTerm v) (hg : PlainTerm g)
    (hu : LocalisedStellar.Unifiable v g) {θ : Nat → Term signature} (hθ : Term.subst θ g = v) :
    boundaryTestCensusAt v g := by
  intro A hA
  obtain ⟨c, hall, hOn, hE⟩ := constBoundary_class hA hv pv hg hu hθ
  obtain ⟨c₁, c₂, hne, hall₂, hOn₁, hOn₂, hE₂⟩ := splitBoundary_classes hA hv pv hg hu hθ
  refine ⟨linkedRefs_constBoundary_iff hA pv hg hu, linkedRefs_splitBoundary_iff hA pv hg hu,
    ⟨c, hall, hOn, c.property.1, c.property.2, hE⟩,
    ⟨c₁, c₂, hne, hall₂, hOn₁, hOn₂, c₁.property.1, c₁.property.2, c₂.property.1,
      c₂.property.2, hE₂⟩,
    fun hMGU => ⟨fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩, empty_ne_unmatchedInputStar⟩
  · rintro ⟨d, rfl⟩
    rw [hall d]
    exact hE hMGU
  · rintro rfl
    exact ⟨c, hE hMGU⟩
  · rintro ⟨d, rfl⟩
    rcases hall₂ d with rfl | rfl
    · exact .inl (hE₂ hMGU).1
    · exact .inr (hE₂ hMGU).2
  · rintro (rfl | rfl)
    · exact ⟨c₁, (hE₂ hMGU).1⟩
    · exact ⟨c₂, (hE₂ hMGU).2⟩

/-- **The census at the two separate unary stars, proved** (generated; ledger G1.eqc, given S0.*
and L.hMGU; the statement `boundaryTestCensus`): at `g = v`, with no substitution, and at `g = X`,
with `X := v` (`boundaryTestCensusAt_of`). The review's prediction holds as stated. -/
theorem boundaryTestCensus_holds : boundaryTestCensus := by
  intro T v hv
  have gv : Term.Ground v := ground_of_isValue hv
  have pv : PlainTerm v := InTWith.plainTerm hv
  exact ⟨boundaryTestCensusAt_of gv pv pv ⟨Term.var, Term.var, rfl⟩
      (LocalisedStellar.subst_eq_self_of_ground gv Term.var),
    boundaryTestCensusAt_of gv pv plainTerm_X (LocalisedStellar.unifiable_X v).symm
      (θ := fun _ => v) rfl⟩

/-! ## The observations at the two separate unary stars -/

/-- **With every ray coloured, the star of uncoloured rays is `[]`** (support; ledger S0.exec):
`Roots(Φ)` of ES2022 Def 5.1, at every bound (#557's `rootRays_eq_nil`). Choice: through #557's
lemma. -/
theorem roots_eq_empty {R : RawConstellation signature}
    (h : ∀ i p x, R.rayRef i p = some x → x.hasColour = true) (N : Nat) :
    R.roots N = UnorderedAlphaStar.empty := by
  unfold RawConstellation.roots
  exact Quotient.sound (RawStar.variant_empty
    (by simp only [rootRays_eq_nil h N, List.length_nil]))

/-- **The observations at `[−i(inl ⋆)] ⊎ ([+o(g)] ⊎ ∅)`, for a consumer's guard that `θ` sends to
`v`** (support; ledger S0.exec): `boundaryObservationsAt v g`, from the census
(`constBoundary_class`, `splitBoundary_classes`). One class gives `⊥1` counting classes and on sets
of entries; its entry `[]` is `Roots`, every ray being coloured (`roots_eq_empty`), so `⊥R` in both
readings. Two classes with distinct entries rule out `⊥1` in both readings
(`not_singleClass_of_two`, `not_singleEntry_of_two`), so `⊥R` in both, and class multiplicity
disagrees (`not_agreeMultiplicity`). The classes are listed, so `⊥fin` holds for both. Choice:
through the class carrier. -/
theorem boundaryObservationsAt_of (hv : Term.Ground v) (pv : PlainTerm v) (hg : PlainTerm g)
    (hu : LocalisedStellar.Unifiable v g) {θ : Nat → Term signature} (hθ : Term.subst θ g = v) :
    boundaryObservationsAt v g := by
  intro A hA
  obtain ⟨c, hall, -, hE⟩ := constBoundary_class hA hv pv hg hu hθ
  obtain ⟨c₁, c₂, hne, hall₂, -, -, hE₂⟩ := splitBoundary_classes hA hv pv hg hu hθ
  have hone : OrthogonalOneClasses A (CoproductContexts.constArrow v) (boundaryTest g) :=
    ⟨c, hall⟩
  have hcol : ∀ i p x, ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).rayRef
      i p = some x → x.hasColour = true := fun i p x h => by
    rcases rayRef_constBoundary h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rfl
  have hsupp : ((CoproductContexts.constArrow v).disjointUnion (boundaryTest g)).SupportBelow 4 :=
    fun i hi => by rcases occurs_constBoundary hi with rfl | rfl | rfl <;> decide
  have hrootsC : ∀ hMGU : HMGU,
      OrthogonalRootsClasses hMGU A (CoproductContexts.constArrow v) (boundaryTest g) :=
    fun hMGU => ⟨4, hsupp, c, hall, (hE hMGU).trans (roots_eq_empty hcol 4).symm⟩
  have hnotOne : ∀ hMGU : HMGU, ¬ OrthogonalOne hMGU A (splitArrow v) (boundaryTest g) :=
    fun hMGU => not_singleEntry_of_two ⟨c₁, (hE₂ hMGU).1⟩ ⟨c₂, (hE₂ hMGU).2⟩
      empty_ne_unmatchedInputStar
  refine ⟨hone, not_singleClass_of_two hne, not_agreeMultiplicity hall hne,
    ⟨[c], fun d => List.mem_singleton.mpr (hall d)⟩, ⟨[c₁, c₂], fun d => ?_⟩, fun hMGU =>
      ⟨OrthogonalOneClasses.orthogonalOne hMGU A hone, hnotOne hMGU,
        OrthogonalRootsClasses.orthogonalRoots hMGU A (hrootsC hMGU),
        fun h => hnotOne hMGU (OrthogonalRoots.orthogonalOne hMGU A h), hrootsC hMGU,
        fun h => hnotOne hMGU (OrthogonalRoots.orthogonalOne hMGU A
          (OrthogonalRootsClasses.orthogonalRoots hMGU A h))⟩⟩
  rcases hall₂ d with rfl | rfl <;> simp

/-- **The observations at the two separate unary stars, proved** (generated; ledger G1.eqc, given
S0.* and L.hMGU; the statement `boundaryObservations`): at `g = v` and at `g = X`
(`boundaryObservationsAt_of`). The review's prediction holds: `⊥1` in both readings, class
multiplicity and `⊥R` separate the two; `⊥fin` does not. -/
theorem boundaryObservations_holds : boundaryObservations := by
  intro T v hv
  have gv : Term.Ground v := ground_of_isValue hv
  have pv : PlainTerm v := InTWith.plainTerm hv
  exact ⟨boundaryObservationsAt_of gv pv pv ⟨Term.var, Term.var, rfl⟩
      (LocalisedStellar.subst_eq_self_of_ground gv Term.var),
    boundaryObservationsAt_of gv pv plainTerm_X (LocalisedStellar.unifiable_X v).symm
      (θ := fun _ => v) rfl⟩

end Census

/-! ## Admissibility by B18's typing rule

The tests of `⊢ 2^⊥, T` are the unions `P ⊎ (Q ⊎ ∅)` of a member `P` of `⟦2⟧` at the input and a
co-point `Q` of `T` at the output (`arrowSequentTests_holds`). -/

section Admissibility

/-- **B18's sequent tests at the arrows' typing** (support; ledger S0.sequent):
`arrowSequentTests_holds` at `arrowTyping 2 T`. No choice. -/
theorem sequentTest_iff (T : CaseSort genSignature.Base) (X : RawConstellation signature) :
    SequentTest T X ↔ ∃ P Q, caseType Fixtures.two (rootSite 0) P ∧ coPoints T (rootSite 1) Q ∧
      X = P.disjointUnion (Q.disjointUnion (emptyConstellation signature)) :=
  arrowSequentTests_holds genSignature (arrowTyping Fixtures.two T) 0 1 Fixtures.two T
    (fun _ => sortInhabited_gen _) rfl rfl X

/-- **The closed input point is a member of `⟦2⟧` at the input** (support; ledger S0.sequent): a
closed point of the basis (`caseType_of_basisPoints`). No choice. -/
theorem caseType_inputPoint : caseType Fixtures.two (rootSite 0) inputPoint :=
  caseType_of_basisPoints ⟨inlTerm unitTerm, .inl .unit, rfl⟩

/-- **`∅` is a co-point of every type** (support; ledger S0.sequent): every closed point passes it
(`psh_point_empty`), and it is an interface test. No choice. -/
theorem coPoints_empty (T : CaseSort genSignature.Base) :
    coPoints T (rootSite 1) (emptyConstellation signature) := by
  refine (coPoints_iff_testsOf_basis _).mpr ⟨⟨⟨typed_empty, 0, fun _ h => by cases h⟩,
    fun _ _ _ _ _ _ h => by cases h⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact psh_point_empty (isValue_iff_inT_none.mp hw)

/-- **The consumer `[+o(v)]` is an interface test at `{o : T}`**, for a closed value `v` of `T`
(support; ledger S0.sequent): typed, with one star, and its one ray is linked with no ray of it. No
choice. -/
theorem testUniverse_consumer {T : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature T v) :
    TestUniverse (Location.single (rootSite 1) T) (consumer (rootSite 1) v) := by
  refine ⟨⟨fun k s hs => ?_, 1, fun n hn => ?_⟩, fun k p j q x y hx hy => ?_⟩
  · cases k with
    | zero =>
        cases hs
        exact ⟨fun _ => none, fun _ => .inl ⟨true, rootSite 1, v, rfl, rfl,
          .inl ⟨T, by simp [Location.single], isValue_iff_inT_none.mp hv⟩⟩⟩
    | succ k => cases hs
  · have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hx
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.oneRay_rayRef hy
    exact not_dualC_self

/-- **`[+o(v)]` is a co-point of `T` exactly when `v` is `T`'s only closed value** (support; ledger
G0.copoints): the co-points are the tests of the closed points (`coPoints_iff_testsOf_basis`). A
closed point `[−o(w)]` with `w ≠ v` meets no guard of `[+o(v)]`, so by Lemma B's count it has no
shadow class (`shadowClassCount_of_testLists`), and fails it (`pSh_iff_of_count`); the closed point
`[−o(v)]` passes it (`psh_point_familyConsumers`). Choice: through `Classical.byContradiction` and
Lemma B's count. -/
theorem coPoints_consumer_iff {T : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature T v) :
    coPoints T (rootSite 1) (consumer (rootSite 1) v) ↔ ∀ w, IsValue genSignature T w → w = v := by
  have hfam : consumer (rootSite 1) v =
      familyConsumers (rootSite 1) [((fun _ => none : SortCtx genSignature), v)] := rfl
  have hws : WellSortedFamily genSignature T [((fun _ => none : SortCtx genSignature), v)] :=
    fun g hg => by
      rw [List.mem_singleton] at hg
      subst hg
      exact isValue_iff_inT_none.mp hv
  have hdisj : DisjointFamily genSignature [((fun _ => none : SortCtx genSignature), v)] :=
    List.pairwise_singleton _ _
  constructor
  · intro hc w hw
    have hp := ((coPoints_iff_testsOf_basis _).mp hc).2 _ ⟨w, hw, rfl⟩
    rw [hfam] at hp
    have hU := hp.1.core
    refine Classical.byContradiction fun hne => ?_
    have hcount := (shadowClassCount_of_testLists hU noMinusRayAt_familyConsumers
      testLists_familyConsumers).2 ⟨by simp, fun j q g hg hu => hne ?_⟩
    · exact absurd ((pSh_iff_of_count hU hcount).mp hp) (by simp)
    · obtain ⟨-, hj, hx⟩ := rayRef_familyConsumers hg
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hx
      obtain ⟨α, β, e⟩ := hu
      rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hw),
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at e
      exact e
  · intro hall
    refine (coPoints_iff_testsOf_basis _).mpr ⟨testUniverse_consumer hv, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hall w hw, hfam]
    exact psh_point_familyConsumers (isValue_iff_inT_none.mp hv) hws hdisj
      (List.mem_singleton_self _) ⟨Term.var, Term.var, rfl⟩

/-- **`[+o(v)]` is a co-point exactly at a type with one closed value, proved** (generated; ledger
G0.copoints, given S0.*; the statement `outputCoPoint`): `coPoints_consumer_iff`. -/
theorem outputCoPoint_holds : outputCoPoint := fun _ _ hv => coPoints_consumer_iff hv

/-- **`P_v` is a test of the sequent exactly at a type with one closed value, proved** (generated;
ledger G0.roles, given S0.*; the statement `boundaryTestAdmissible`): by `arrowSequentTests`, a
decomposition `P ⊎ (Q ⊎ ∅)` of `P_v` has `Q = [+o(v)]`, read at the odd indices of the odd indices;
and `[+o(v)]` is a co-point exactly then (`coPoints_consumer_iff`), the input point being a member
of `⟦2⟧` (`caseType_inputPoint`). Choice: through `coPoints_consumer_iff`. -/
theorem boundaryTestAdmissible_holds : boundaryTestAdmissible := by
  intro T v hv
  rw [sequentTest_iff]
  constructor
  · rintro ⟨P, Q, -, hQ, heq⟩
    have hQ' : Q = consumer (rootSite 1) v := funext fun j => by
      have h := congrFun heq (2 * (2 * j) + 1)
      simp only [boundaryTest, RawConstellation.disjointUnion_odd,
        RawConstellation.disjointUnion_even] at h
      exact h.symm
    rw [hQ'] at hQ
    exact (coPoints_consumer_iff hv).mp hQ
  · intro hall
    exact ⟨inputPoint, consumer (rootSite 1) v, caseType_inputPoint,
      (coPoints_consumer_iff hv).mpr hall, rfl⟩

/-- A one-star constellation has no star past `0` (a private helper). -/
private theorem ofList_singleton_succ (s : RawStar signature) (k : Nat) :
    RawConstellation.ofList [s] (k + 1) = none := rfl

/-- **The input point alone is the input point with the empty co-point** (support; ledger
S0.sequent): `[−i(inl ⋆)] = [−i(inl ⋆)] ⊎ (∅ ⊎ ∅)`, star by star. No choice. -/
theorem inputPoint_eq_union :
    inputPoint = inputPoint.disjointUnion
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
  funext k
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · rw [RawConstellation.disjointUnion_even]
    cases m with
    | zero => rfl
    | succ m => exact (ofList_singleton_succ _ _).trans (ofList_singleton_succ _ _).symm
  · rw [RawConstellation.disjointUnion_odd]
    show RawConstellation.ofList _ (2 * m + 1) = _
    rw [ofList_singleton_succ]
    unfold RawConstellation.disjointUnion
    split <;> rfl

/-- **The kinds of test, by B18's typing rule, proved** (generated; ledger G0.roles, given S0.*; the
statement `testKinds`): the input point is `[−i(inl ⋆)] ⊎ (∅ ⊎ ∅)` (`inputPoint_eq_union`), with the
empty co-point (`coPoints_empty`); `P_ε` is `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`, `ε` a co-point of every type
(`discardStar_coPoints`); the raw empty test's input part would be `∅`, which is no member of `⟦2⟧`,
since a member is `~E` a point (`typeMembers_holds`) and `~E` keeps site rays
(`hasSiteRay_of_erasedEquivalent`); and the single two-ray star's input part would hold its star,
whose ray at the output site is not typed at `⟦2⟧`'s location. Choice: through
`typeMembers_holds`. -/
theorem testKinds_holds : testKinds := by
  intro T
  refine ⟨?_, ?_, ?_, fun v => ?_⟩
  · rw [sequentTest_iff]
    exact ⟨inputPoint, emptyConstellation signature, caseType_inputPoint, coPoints_empty T,
      inputPoint_eq_union⟩
  · rw [sequentTest_iff]
    exact ⟨inputPoint, discardStar (rootSite 1), caseType_inputPoint,
      discardStar_coPoints (sortInhabited_gen T), rfl⟩
  · rw [sequentTest_iff]
    rintro ⟨P, Q, hP, -, heq⟩
    have hP' : P = emptyConstellation signature := funext fun j => by
      have h := congrFun heq (2 * j)
      simp only [RawConstellation.disjointUnion_even] at h
      exact h.symm
    subst hP'
    obtain ⟨-, Γ, t, -, hE⟩ := (typeMembers_holds Fixtures.two (rootSite 0) _).mp hP
    obtain ⟨k, p, u, h⟩ := hasSiteRay_of_erasedEquivalent hE.symm ⟨0, 0, t, rfl⟩
    cases h
  · rw [sequentTest_iff]
    rintro ⟨P, Q, hP, -, heq⟩
    have hP0 : P 0 = some (listStar [LocalisedStellar.siteRay false (rootSite 0) (inlTerm unitTerm),
        LocalisedStellar.siteRay true (rootSite 1) v]) := by
      have h := congrFun heq 0
      rw [show (0 : Nat) = 2 * 0 from rfl, RawConstellation.disjointUnion_even] at h
      exact h.symm
    obtain ⟨Γ, hΓ⟩ := hP.1.1 0 _ hP0
    rcases hΓ ⟨1, Nat.one_lt_two⟩ with ⟨b, ℓ, t, he, hs, -⟩ | hpad
    · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact absurd (show rootSite 1 = rootSite 0 from hs) (by decide)
    · exact LocalisedStellar.siteRay_not_plain hpad.1

end Admissibility

/-! ## B1.5's contract on the sequent's tests and on the raw domain -/

section Contract

/-- **The contract fails on the sequent's tests, from an admissible test that separates the two**
(support; ledger S0.interface): the constant and its split are case-defined arrows `2 → T` with one
function (#557's `exists_constSplit_reps`), and an admissible test at which they differ in each of
the five observations refutes the contract for each, over the sequent's tests (#557's
`not_contract_of_witnesses`). Choice: through `CaseHom.toFun` and the observations. -/
theorem typedContractFailsAt_of {T : CaseSort genSignature.Base} {v : Term signature}
    {X : RawConstellation signature} {A : Bool → Nat → Prop} (hv : IsValue genSignature T v)
    (hX : SequentTest T X)
    (h1 : OrthogonalOneClasses A (CoproductContexts.constArrow v) X)
    (h1' : ¬ OrthogonalOneClasses A (splitArrow v) X)
    (h2 : ∀ hMGU : HMGU, OrthogonalOne hMGU A (CoproductContexts.constArrow v) X ∧
      ¬ OrthogonalOne hMGU A (splitArrow v) X)
    (h3 : ¬ AgreeMultiplicity A (CoproductContexts.constArrow v) (splitArrow v) X)
    (h4 : ∀ hMGU : HMGU, OrthogonalRoots hMGU A (CoproductContexts.constArrow v) X ∧
      ¬ OrthogonalRoots hMGU A (splitArrow v) X)
    (h5 : ∀ hMGU : HMGU, OrthogonalRootsClasses hMGU A (CoproductContexts.constArrow v) X ∧
      ¬ OrthogonalRootsClasses hMGU A (splitArrow v) X) :
    TypedContractFailsAt T v X A := by
  obtain ⟨f, g, hf, hg, hfun⟩ := exists_constSplit_reps hv
  have n1 : ¬ AgreeOneClasses A f.1 g.1 X := fun h => by
    rw [hf, hg] at h
    exact h1' (h.mp h1)
  have n2 : ∀ hMGU : HMGU, ¬ AgreeOne hMGU A f.1 g.1 X := fun hMGU h => by
    rw [hf, hg] at h
    exact (h2 hMGU).2 (h.mp (h2 hMGU).1)
  have n3 : ¬ AgreeMultiplicity A f.1 g.1 X := by
    rw [hf, hg]
    exact h3
  have n4 : ∀ hMGU : HMGU, ¬ AgreeRoots hMGU A f.1 g.1 X := fun hMGU h => by
    rw [hf, hg] at h
    exact (h4 hMGU).2 (h.mp (h4 hMGU).1)
  have n5 : ∀ hMGU : HMGU, ¬ AgreeRootsClasses hMGU A f.1 g.1 X := fun hMGU h => by
    rw [hf, hg] at h
    exact (h5 hMGU).2 (h.mp (h5 hMGU).1)
  exact ⟨⟨f, g, hf, hg, hfun, n1, n2, n3, n4, n5⟩, fun I hI =>
    ⟨not_contract_of_witnesses hI hX hfun n1,
      fun hMGU => not_contract_of_witnesses hI hX hfun (n2 hMGU),
      not_contract_of_witnesses hI hX hfun n3,
      fun hMGU => not_contract_of_witnesses hI hX hfun (n4 hMGU),
      fun hMGU => not_contract_of_witnesses hI hX hfun (n5 hMGU)⟩⟩

/-- **The contract's failure at an admissible boundary test, from the observations** (a private
helper). -/
private theorem typedContractFailsAt_boundary {T : CaseSort genSignature.Base}
    {v g : Term signature} {A : Bool → Nat → Prop} (hv : IsValue genSignature T v)
    (hA : MatchesBoth A)
    (hX : SequentTest T (boundaryTest g)) (hO : boundaryObservationsAt v g) :
    TypedContractFailsAt T v (boundaryTest g) A := by
  obtain ⟨h1, h1', h3, -, -, h⟩ := hO A hA
  exact typedContractFailsAt_of hv hX h1 h1' (fun hMGU => ⟨(h hMGU).1, (h hMGU).2.1⟩) h3
    (fun hMGU => ⟨(h hMGU).2.2.1, (h hMGU).2.2.2.1⟩)
    (fun hMGU => ⟨(h hMGU).2.2.2.2.1, (h hMGU).2.2.2.2.2⟩)

/-- **At a type with one closed value, the contract fails on the sequent's tests through `P_v`,
proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement
`boundaryTestContractFails`): `P_v` is a test of the sequent there (`boundaryTestAdmissible_holds`),
and the observations separate the two arrows at it (`boundaryObservations_holds`). -/
theorem boundaryTestContractFails_holds : boundaryTestContractFails := by
  intro T v hv hone A hA
  have hX := (boundaryTestAdmissible_holds T v hv).mpr hone
  exact ⟨hX, typedContractFailsAt_boundary hv hA hX (boundaryObservations_holds T v hv).1⟩

/-- **At every type, the contract fails on the sequent's tests through `P_ε`, proved** (generated;
ledger G1.eqc, given S0.* and L.hMGU; the statement `epsilonTestContractFails`): `P_ε` is a test of
the sequent (`testKinds_holds`), and the observations separate the two arrows at it
(`boundaryObservations_holds`). -/
theorem epsilonTestContractFails_holds : epsilonTestContractFails := by
  intro T v hv A hA
  have hX := (testKinds_holds T).2.1
  exact ⟨hX, typedContractFailsAt_boundary hv hA hX (boundaryObservations_holds T v hv).2⟩

/-- **Input evaluation is a test of the sequent, and #557's conditional holds on the sequent's
tests, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement
`inputEvaluationContractFails`): #557's `inputPointContractFails_holds` at
`Adm := SequentTest T`, whose hypothesis `testKinds_holds` discharges. -/
theorem inputEvaluationContractFails_holds : inputEvaluationContractFails := by
  intro T v hv A hA
  have hX := (testKinds_holds T).1
  exact ⟨hX, fun I hI => (inputPointContractFails_holds T v hv A hA).2 (SequentTest T) hX I hI⟩

/-- **The raw domain, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement
`rawDomainContractFails`): #557's `inputPointContractFails_holds` and
`rawEmptyTestContractFails_holds` at `Adm := fun _ => True`. -/
theorem rawDomainContractFails_holds : rawDomainContractFails := by
  intro T v hv A
  exact ⟨fun hA {_} I hI =>
      (inputPointContractFails_holds T v hv A hA).2 (fun _ => True) trivial I hI,
    fun I hI => (rawEmptyTestContractFails_holds T v hv A).2 (fun _ => True) trivial I hI⟩

end Contract

end BoundaryTestCensus

end TranscendentalSyntax.MLL.CaseTyped
