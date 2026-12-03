import Experiments.CaseTyped.ContextualSufficiency
import Experiments.CaseTyped.BoundaryTestCensusProofs

/-!
# R_c⁺: positive B1.5, interfaces of case-defined arrows over the sequent's tests, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.ContextualSufficiency`, after the review of #557 (review 6177802951), item 5: positive
B1.5 for the case-defined arrows presented by lists of two-ray stars, over B18's sequent tests with
a closed input point and the co-point `∅` or `ε`. No statement of `CaseTyped.ContextualSufficiency`,
or of any other module, is changed here, and every declaration is in the namespace
`ContextualSufficiency`. **Six statements are proved, as stated, and none was found false: the
fragment's characterisation, the tests' admissibility, the pole's constancy, the general census of
the classes and of the entries against `∅` and `ε`, and the kernel of class multiplicity. The
other seven of the module's statements are proved in `CaseTyped.ContextualSufficiencyKernels`, the
step after this one; their hand arguments are in their docstrings.**

**What it proves.**
- *The fragment* (`caseConditions_of_inFragment`, `inFragment_of_caseConditions`,
  `fragmentCharacterised_holds`): a list of two-ray stars is a case-defined arrow `A → B` exactly
  when its cases are typed and determinate, with pairwise non-unifiable guards that cover `V_A`:
  R_c-shapedness with determinacy (`rcShaped_of_arrowShape`), and membership as exhaustiveness
  (`memberIffExhaustive_holds`). So exactly one star matches each closed value
  (`existsUnique_matchesAt`).
- *The tests and the pole* (`testClassAdmissible_holds`, `poleConstant_holds`): `[−i(c)] ⊎ (Q ⊎ ∅)`
  is a test of `⊢ A^⊥, B` by `arrowSequentTests`, for `Q` the co-point `∅` or `ε`; every arrow of
  the fragment passes it under `P_sh`, being a member.
- *The rays and the links of the unions* (`rayRef_caseStars`, `rayRef_union`, `rayKind_union`,
  `occurs_union`, `linkedRefs_union_iff`): the guard of a star with the point exactly when they
  unify, and, with `ε`, every output with the consumer; nothing else.
- *Classes around one star, over any raw constellation* (`exists_isolatedClass`,
  `exists_boundLegClass`, `exists_matchedLegClass`, `exists_forkClassAt`): a star with no link
  alone; a leg, one link from a star to a one-ray star whose ray's payload is a variable, or a
  closed term matched by the star's; and a fork, both rays of a star each linked to a one-ray star.
  Each is a correct saturated class, equal to every class with a vertex at its centre, by #561's
  embedding argument (`exists_edgeAt`, `sourceDiagram_eq_of_embedding`) for any stars and
  positions, with the correctness of the one diagram from one substitution per vertex, where
  #561's ask every diagram correct, which fails here: the consumer `ε` meets outputs that no one
  substitution per star solves at once. The entries come from principal solutions
  (`rayInjectiveExecution_of_actualisation`): the leg to a variable keeps its free ray, a principal
  solution binding the variable to the linked payload; the leg to a matched closed payload
  instantiates its free ray by the matcher, every solution agreeing with it on the guard's
  variables; the fork is closed, with entry `[]`.
- *The census* (`classCensus_holds`, `entryCensus_holds`): one class per star, the matched star's
  leg to the point or fork, each unmatched star alone or its leg to the consumer; every class has a
  vertex at a star of the arrow, a test star's ray being linked to one; and the labels of the
  representatives tell the classes apart. The entries are the matched output `[−o(f c)]`, or `[]`
  with `ε`, and each unmatched star whole, or its guard ray with `ε`.
- *Class multiplicity* (`multiplicityKernel_holds`): the classes being in bijection with the stars,
  two arrows have equally many classes at a test exactly when they have equally many stars.

**Where `HMGU` enters.** Only where an entry is read: the entries of the legs and of the census.

**Source contract.** The statements are `CaseTyped.ContextualSufficiency`'s, from the review of
#557 (review 6177802951), item 5; its source contract is theirs. The facts used: from #561
(`CaseTyped.BoundaryTestCensusProofs`): `exists_edge_of_linkedRefs`, `exists_edgeAt`,
`sourceDiagram_eq_of_embedding`, `linkedRefs_of_linkable` and `coPoints_empty` (ll. 528, 541, 584,
921 and 1341); from #557 (`CaseTyped.ConstantSplitCensusProofs`): `dual_siteRay_iff_at`,
`not_dual_sameSign`, `not_dual_of_site_ne`, `onStars_of_single` and `exists_singleClass_of_isolated`
(ll. 174, 192, 199, 527 and 772). From the main library: `rayInjectiveSaturated_of_not_linkable`,
`rayInjectiveSaturated_iff_not_linkable` and `portAvailable_of_ray`
(`TranscendentalSyntax.RayInjectiveSaturation`, ll. 930, 954 and 965);
`RayInjectiveCorrectSaturatedDiagram.ofClosed`, `rayInjectiveExecution_ofClosed`,
`OutputEquivalent.variant`, `outputRawStar` and `rayInjectiveExecution_eq`
(`TranscendentalSyntax.Execution`, ll. 403, 689, 165, 470 and 668); `PresentedDiagram.single` and
`rayInjectiveExecution_of_single` (`TranscendentalSyntax.ExecutionIdempotence`, ll. 85 and 246);
`ScopedTerm.subst_fromTerm_fromTerm` (`TranscendentalSyntax.ExecutionLinkPaths`, l. 252);
`DiagramOver.freeRayTerm_eq_freeRayValue`, `DiagramOver.freeRayValue_eq` and
`ScopedTerm.subst_fromTerm_of_ground` (`TranscendentalSyntax.ExecutionOneVariable`, ll. 232, 245
and 363); `DiagramOver.principalProblemSolution_exists_of_singleMGU`
(`TranscendentalSyntax.FinitePrincipalMGUExistence`, l. 117); `IndexBijection.eq_of_fin`
(`TranscendentalSyntax.CyclicCovers`, l. 80). From R00: `arity_site`, `siteRay_inj`, `unifiable_X`,
`oneRay_rayRef` and `value_of_rayRef` (`LocalisedStellar.Core`, ll. 488, 491, 514, 660 and 731) and
`subst_eq_self_of_ground` (`LocalisedStellar.TestFrames`, l. 112). From R_c⁺:
`memberIffExhaustive_holds` and `exists_occurs_of_rcShaped` (`CaseTyped.InternalCompleteness`,
ll. 1847 and 1664); `isAlternative_input`, `inputSite_arrow_iff`, `arrowLocation_sites`,
`arrowLocation_sortAt_input`, `arrowLocation_sortAt_output` and `rcShaped_of_arrowShape`
(`CaseTyped.ArrowPlacement`, ll. 416, 191, 203, 209, 215 and 825); `inT_of_rayTyped`
(`CaseTyped.Constellations`, l. 222); `instanceSet_of_unifiable` and `isValue_genValue`
(`CaseTyped.CoPoints`, ll. 134 and 186);
`arrowSequentTests_holds`, `caseType_of_basisPoints` and `discardStar_coPoints` (`CaseTyped.Roles`,
ll. 707, 592 and 610); `InTWith.exists_of_hasVar` and `ground_of_isValue` (`CaseTyped.Grounding`,
ll. 510 and 561); `InTWith.plainTerm` and `sortInhabited_gen` (`CaseTyped.Sorts`, ll. 410 and 961).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the test class with `∅` and `ε`, and selections of both boundary sites' colours. Not proved here,
and so not claimed beyond their hand arguments: the observations' census (`⊥1`, `⊥fin`, `⊥R`), their
kernels, the kernels of entry support, and the refinements among the stated maps. No universal
property at the finer observation; no closure of B1.5 or of C3; nothing about HoTT, dependent or
identity types; nothing at N.

**Choices made here.**
- *The classes are found by saturation and embeddings*, #561's method, not by the components of the
  links: with `ε` the consumer's ray has one partner per star.
- *Correctness is asked of the one diagram*, from one substitution per vertex
  (`correct_of_vertexSubst`), since no one substitution per star solves every link with `ε`.
- *The entries come from principal solutions given or found*: the leg to a variable's is written
  down, the matched leg's is the one `hMGU` gives, read through its agreement with the matcher.
- *The classes are told apart by their labels*, an isomorphism of representatives keeping them.

**Choice.** The class carrier depends on `Classical.choice`, through the library's correctness
(`SourceDiagram.correct2022`), and so do the entries and the representatives on the raw
constellation (`RayInjectiveCorrectSaturatedDiagram.onRaw`). As the axiom probe reports, it is in
twelve of the module's 29 public declarations: `caseConditions_of_inFragment`,
`inFragment_of_caseConditions` and `fragmentCharacterised_holds`, through
`exists_occurs_of_rcShaped` and `memberIffExhaustive_holds`; `existsUnique_matchesAt`, by
contradiction; and `rayInjectiveExecution_of_actualisation`, the four classes around one star,
`classCensus_holds`, `entryCensus_holds` and `multiplicityKernel_holds`, through the carrier; and in
three auxiliary declarations of the classes around one star. The rays, the stars, the links, the
arrow shape, `testClassAdmissible_holds` and `poleConstant_holds` rest on `propext` and `Quot.sound`
at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`fragmentCharacterised_holds` (G0.exhaustive, given S0.*); `testClassAdmissible_holds` and
`poleConstant_holds` (G0.roles, given S0.*); `classCensus_holds` and `multiplicityKernel_holds`
(G1.eqc, given S0.*); `entryCensus_holds` (G1.eqc, given S0.* and L.hMGU). Support, proved: the
rays and stars, the arrow shape and the fragment's two directions (S0.sequent); the colours, the
match, the classes around one star and the entry from a principal solution (S0.exec); the links
(S0.duality). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiency`, for the statements;
`CaseTyped.BoundaryTestCensusProofs`, for #561's and #557's lemmas, and through it the main
library's execution facts above, `CaseTyped.InternalCompleteness` and the regime's co-points, roles
and arrow placement.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiency

open ConstantSplitCensus BoundaryTestCensus

/-! ## Terms and site rays -/

private theorem plainTerm_X : PlainTerm X := .var 0

/-- A site ray has the variables of its payload (a private helper). -/
private theorem hasVar_siteRay_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (LocalisedStellar.siteRay b ℓ t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, LocalisedStellar.arity_site ℓ⟩, h⟩⟩

/-- A closed term is unified with a pattern by matching it (a private helper). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-! ## The rays of a presentation and of its union with a test -/

section Rays

variable {l : Cases} {c : Term signature} {e : Bool}

/-- **The stars of a presentation** (support; ledger S0.sequent): the `k`-th case's. No choice. -/
theorem caseStars_apply (l : Cases) (k : Nat) :
    caseStars l k = l[k]?.map fun p => groundStar p.1 p.2 :=
  List.getElem?_map

/-- **The star at `k`, by its case** (support; ledger S0.sequent). No choice. -/
theorem caseStars_eq_some {k : Nat} {s : RawStar signature} :
    caseStars l k = some s ↔ ∃ q, l[k]? = some q ∧ s = groundStar q.1 q.2 := by
  rw [caseStars_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩, fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩⟩

/-- **A presentation has a star at each index of its list** (support; ledger S0.sequent). No
choice. -/
theorem occurs_caseStars {k : Nat} : Occurs (caseStars l) k ↔ k < l.length := by
  unfold Occurs
  rw [caseStars_apply, Option.isSome_map, Option.isSome_iff_ne_none, Ne, List.getElem?_eq_none_iff,
    Nat.not_le]

/-- **The rays of a presentation** (support; ledger S0.sequent): the `k`-th case's guard `+i(g)` at
`0` and output `−o(t)` at `1`, and no other ray. No choice. -/
theorem rayRef_caseStars {k p : Nat} {x : Term signature} :
    (caseStars l).rayRef k p = some x ↔ ∃ q, l[k]? = some q ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) q.2)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨q, hq, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar q.1 q.2).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (caseStars_eq_some.mpr ⟨q, hq, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (caseStars_eq_some.mpr ⟨q, hq, rfl⟩)]
      rfl

/-- **The rays of `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.sequent): the point's at `(0, 0)` and,
with `ε`, the consumer's at `(1, 0)`. No choice. -/
theorem rayRef_inputTest {j p : Nat} {x : Term signature}
    (h : (inputTest c e).rayRef j p = some x) :
    (j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ j = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  unfold inputTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rw [ite_eq_right hj, RawConstellation.rayRef_disjointUnion] at h
    by_cases hj' : j / 2 % 2 = 0
    · rw [ite_eq_left hj'] at h
      cases e with
      | false => simp [coPointAt, RawConstellation.rayRef, emptyConstellation] at h
      | true =>
          change (LocalisedStellar.oneRay true (rootSite 1) X).rayRef _ _ = some x at h
          obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
          exact .inr ⟨rfl, by omega, rfl, rfl⟩
    · rw [ite_eq_right hj'] at h
      simp [RawConstellation.rayRef, emptyConstellation] at h

/-- **The rays of a presentation's union with `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.sequent):
the presentation's at even stars, the point's at `(1, 0)` and, with `ε`, the consumer's at
`(3, 0)`. No choice. -/
theorem rayRef_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    (k % 2 = 0 ∧ (caseStars l).rayRef (k / 2) p = some x) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [ite_eq_right hk] at h
    rcases rayRef_inputTest h with ⟨h0, hp, hx⟩ | ⟨he, h1, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
    · exact .inr (.inr ⟨he, by omega, hp, hx⟩)

/-- **The rays of the union, by kind** (support; ledger S0.sequent): a guard `+i(gₖ)` at `(2k, 0)`,
an output `−o(tₖ)` at `(2k, 1)`, the point `−i(c)` at `(1, 0)`, or, with `ε`, the consumer `+o(x)`
at `(3, 0)`. No choice. -/
theorem rayKind_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
      (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 1 ∧
        x = LocalisedStellar.siteRay false (rootSite 1) q.2) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  rcases rayRef_union h with ⟨hk, h⟩ | h | h
  · obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_caseStars.mp h
    · exact .inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The union's rays at a star of the presentation** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_even (k p : Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).rayRef (2 * k) p = (caseStars l).rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  congr 1
  omega

/-- **The union's point** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_point :
    ((caseStars l).disjointUnion (inputTest c e)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false (rootSite 0) c) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold inputTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  rfl

/-- **The union's consumer, with `ε`** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_consumer :
    ((caseStars l).disjointUnion (inputTest c true)).rayRef 3 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) X) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold inputTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
    RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  rfl

/-- **The stars of the union** (support; ledger S0.sequent): the presentation's at even indices
below twice its length, the point at `1` and, with `ε`, the consumer at `3`. No choice. -/
theorem occurs_union {k : Nat} (h : (((caseStars l).disjointUnion (inputTest c e)) k).isSome) :
    (k % 2 = 0 ∧ k / 2 < l.length) ∨ k = 1 ∨ (e = true ∧ k = 3) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, occurs_caseStars.mp h⟩
  · rw [ite_eq_right hk] at h
    unfold inputTest RawConstellation.disjointUnion at h
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_cons, List.length_nil] at this
      exact .inr (.inl (by omega))
    · rw [ite_eq_right hk'] at h
      by_cases hk'' : k / 2 / 2 % 2 = 0
      · rw [ite_eq_left hk''] at h
        cases e with
        | false => simp [coPointAt, emptyConstellation] at h
        | true =>
            have := RawConstellation.ofList_isSome_iff.mp h
            simp only [List.length_cons, List.length_nil] at this
            exact .inr (.inr ⟨rfl, by omega⟩)
      · rw [ite_eq_right hk''] at h
        simp [emptyConstellation] at h

/-- **Every ray of the union is a site ray, so coloured** (support; ledger S0.exec). No choice. -/
theorem hasColour_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    x.hasColour = true := by
  rcases rayKind_union h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;> rfl

/-- **The union's support is below `2n + 4`** (support; ledger S0.sequent). No choice. -/
theorem supportBelow_union : ((caseStars l).disjointUnion (inputTest c e)).SupportBelow
    (2 * l.length + 4) := fun k hk => by
  rcases occurs_union hk with ⟨h1, h2⟩ | rfl | ⟨-, rfl⟩ <;> omega

end Rays

/-! ## Which rays are linked -/

section Links

variable {l : Cases} {c : Term signature} {e : Bool} {A : Bool → Nat → Prop}

/-- **In a presentation's union with `[−i(c)] ⊎ (Q ⊎ ∅)`, the links are the census links**
(support; ledger S0.duality), for a selection of both boundary sites' colours, plain cases and a
plain `c`: a guard with the point when it unifies with `c`, and, with `ε`, every output with the
consumer; nothing else, two rays of one sign, or at two sites, never being linked. No choice. -/
theorem linkedRefs_union_iff (hA : MatchesBoth A)
    (hl : ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2) (pc : PlainTerm c) (a b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a := by
  have plain1 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.1 := fun hq =>
    (hl _ (List.mem_of_getElem? hq)).1
  have plain2 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.2 := fun hq =>
    (hl _ (List.mem_of_getElem? hq)).2
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k₁, p₁⟩ := a
    obtain ⟨k₂, p₂⟩ := b
    rcases rayKind_union hx with ⟨j, q, hq, rfl, rfl, rfl⟩ | ⟨j, q, hq, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨he, rfl, rfl, rfl⟩ <;>
      rcases rayKind_union hy with ⟨j', q', hq', rfl, rfl, rfl⟩ | ⟨j', q', hq', rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨he', rfl, rfl, rfl⟩
    -- a guard
    · exact absurd hd (not_dual_sameSign (plain1 hq) (plain1 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plain2 hq') s01)
    · exact .inl (.inl ⟨j, ⟨q, hq, ((dual_siteRay_iff_at (plain1 hq) pc).mp hd).2.2.2.2⟩,
        rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) plainTerm_X s01)
    -- an output
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) (plain1 hq') s01.symm)
    · exact absurd hd (not_dual_sameSign (plain2 hq) (plain2 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) pc s01.symm)
    · exact .inl (.inr ⟨he', j, (List.getElem?_eq_some_iff.mp hq).1, rfl, rfl⟩)
    -- the point
    · exact .inr (.inl ⟨j', ⟨q', hq', ((dual_siteRay_iff_at (plain1 hq') pc).mp hd.symm
        ).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne pc (plain2 hq') s01)
    · exact absurd hd (not_dual_sameSign pc pc)
    · exact absurd hd (not_dual_of_site_ne pc plainTerm_X s01)
    -- the consumer
    · exact absurd hd (not_dual_of_site_ne plainTerm_X (plain1 hq') s01.symm)
    · exact .inr (.inr ⟨he, j', (List.getElem?_eq_some_iff.mp hq').1, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne plainTerm_X pc s01.symm)
    · exact absurd hd (not_dual_sameSign plainTerm_X plainTerm_X)
  · have guard : ∀ {j q}, l[j]? = some q → LocalisedStellar.Unifiable q.1 c →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A (2 * j, 0) (1, 0) :=
      fun hq hu => ⟨_, _, (rayRef_union_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inl ⟨rfl, rfl⟩⟩), rayRef_union_point,
        (dual_siteRay_iff_at (plain1 hq) pc).mpr ⟨hA.1.1, hA.1.2, rfl, rfl, hu⟩⟩
    have output : ∀ {j}, j < l.length → e = true →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A (2 * j, 1) (3, 0) := by
      rintro j hj rfl
      obtain ⟨q, hq⟩ : ∃ q, l[j]? = some q := ⟨l[j], List.getElem?_eq_getElem hj⟩
      exact ⟨_, _, (rayRef_union_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inr ⟨rfl, rfl⟩⟩), rayRef_union_consumer,
        (dual_siteRay_iff_at (plain2 hq) plainTerm_X).mpr
          ⟨hA.2.2, hA.2.1, rfl, rfl, (LocalisedStellar.unifiable_X _).symm⟩⟩
    have symm : ∀ {a b}, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A a b →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A b a :=
      fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
    unfold CensusLink
    rintro ((⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨he, j, hj, rfl, rfl⟩) |
      (⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨he, j, hj, rfl, rfl⟩))
    · exact guard hq hu
    · exact output hj he
    · exact symm (guard hq hu)
    · exact symm (output hj he)

end Links

/-! ## The fragment: its conditions -/

section Fragment

variable {A B : CaseSort genSignature.Base} {l : Cases}

/-- **The ray at position `p` of `[+i(g), −o(t)]`** (a private helper). -/
private theorem groundStar_ray (g t : Term signature) (p : Fin (groundStar g t).1) :
    ((groundStar g t).2 p = LocalisedStellar.siteRay true (rootSite 0) g ∧ p.val = 0) ∨
      ((groundStar g t).2 p = LocalisedStellar.siteRay false (rootSite 1) t ∧ p.val = 1) := by
  show ((if p.val = 0 then _ else _) = _ ∧ _) ∨ ((if p.val = 0 then _ else _) = _ ∧ _)
  have hp : p.val < 2 := p.isLt
  by_cases h : p.val = 0
  · rw [ite_eq_left h]
    exact .inl ⟨rfl, h⟩
  · rw [ite_eq_right h]
    exact .inr ⟨rfl, by omega⟩

/-- **A case-defined arrow presented by a list meets the conditions** (support; ledger S0.sequent):
it has a star (`exists_occurs_of_rcShaped`); each star is typed, so each guard is in `T_A` and each
output in `T_B` (`inT_of_rayTyped`); determinacy puts every variable of the output in the input
payload, the guard; two stars are alternatives of the split at the input, so their guards do not
unify (`SplitsWellShaped.disjoint`); and membership is exhaustiveness (`memberIffExhaustive_holds`),
an instance being a unifier. Choice: through `exists_occurs_of_rcShaped`. -/
theorem caseConditions_of_inFragment (hf : InFragment A B l) : CaseConditions A B l := by
  have hadm := hf.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hadm.toRcShaped
    intro hl
    rw [hl] at hk
    exact absurd (occurs_caseStars.mp hk) (by simp)
  · intro p hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨Γ, hΓ⟩ := hadm.typed k _ (caseStars_eq_some.mpr ⟨p, hk, rfl⟩)
    exact ⟨Γ, inT_of_rayTyped (arrowLocation_sortAt_input.trans rfl) (hΓ ⟨0, Nat.zero_lt_two⟩),
      inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) (hΓ ⟨1, Nat.one_lt_two⟩)⟩
  · intro p hp x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    have hs := caseStars_eq_some.mpr ⟨p, hk, rfl⟩
    obtain ⟨Γ, hΓ⟩ := hadm.typed k _ hs
    have ht := inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) (hΓ ⟨1, Nat.one_lt_two⟩)
    obtain ⟨τ, hτ, -⟩ := InTWith.exists_of_hasVar ht hx
    obtain ⟨q, ℓ, π, hℓ, hq, hπ⟩ := hadm.determinate k _ hs Γ hΓ x τ ⟨1, Nat.one_lt_two⟩ hτ
      (hasVar_siteRay_iff.mpr hx)
    rcases groundStar_ray p.1 p.2 q with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hq
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hq
      exact hπ
    · exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
  · intro k k' p p' hk hk' hne
    have ho : Occurs (caseStars l) k := occurs_caseStars.mpr (List.getElem?_eq_some_iff.mp hk).1
    have ho' : Occurs (caseStars l) k' :=
      occurs_caseStars.mpr (List.getElem?_eq_some_iff.mp hk').1
    exact hadm.splits.disjoint k k' (rootSite 0)
      (isAlternative_input (show arrowTyping A B 0 = some A from rfl) hadm.toRcShaped ho ho'
        hne.symm)
      (isAlternative_input (show arrowTyping A B 0 = some A from rfl) hadm.toRcShaped ho' ho hne)
      hne 0 0 p.1 p'.1 (rayRef_caseStars.mpr ⟨p, hk, .inl ⟨rfl, rfl⟩⟩)
      (rayRef_caseStars.mpr ⟨p', hk', .inl ⟨rfl, rfl⟩⟩)
  · intro a ha
    obtain ⟨k, s, Γ, q, π, hs, -, hq, θ, -, hθ⟩ :=
      (memberIffExhaustive_holds _ 0 1 A B rfl rfl _ hadm).mp hf.2 a ha
    obtain ⟨p, hk, rfl⟩ := caseStars_eq_some.mp hs
    refine ⟨p, List.mem_of_getElem? hk, (unifiable_iff_subst (ground_of_isValue ha)).mpr ⟨θ, ?_⟩⟩
    rcases groundStar_ray p.1 p.2 q with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hq
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hq
      exact hθ
    · exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)

/-- **A presentation has the arrow shape** (support; ledger S0.sequent): each star holds one `+` ray
at the input and one `−` ray at the output, and nothing else. No choice. -/
theorem arrowShape_caseStars : ArrowShape (rootSite 0) (rootSite 1) (caseStars l) where
  sign h := by
    obtain ⟨q, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨q, hq, -⟩ := caseStars_eq_some.mp hs
    exact ⟨0, q.1, rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨q, hq, -⟩ := caseStars_eq_some.mp hs
    exact ⟨1, q.2, rayRef_caseStars.mpr ⟨q, hq, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨q, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_caseStars.mp h <;>
      obtain ⟨q', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_caseStars.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The rays of `[+i(g), −o(t)]` are typed** under a context that puts `g` in `T_A` and `t` in
`T_B` (a private helper). -/
private theorem rayTyped_case {Γ : SortCtx genSignature} {g t : Term signature}
    (hg : InT genSignature Γ A g) (ht : InT genSignature Γ B t) (j : Fin (groundStar g t).1) :
    RayTyped genSignature (arrowLocation (arrowTyping A B) 0 1) Γ ((groundStar g t).2 j) := by
  rcases groundStar_ray g t j with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
  · exact .inl ⟨true, rootSite 0, g, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans rfl, hg⟩⟩
  · exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans rfl, ht⟩⟩

/-- **A presentation that meets the conditions is a case-defined arrow** (support; ledger
S0.sequent): it is arrow-shaped, typed, finite, with a star and disjoint guards, so R_c-shaped
(`rcShaped_of_arrowShape`); determinate, every variable of a ray being one of the guard; and
exhaustive, a unifier of a typed guard with a closed value giving a typed instance
(`instanceSet_of_unifiable`), so a member (`memberIffExhaustive_holds`). No choice beyond the
lemmas'. -/
theorem inFragment_of_caseConditions (h : CaseConditions A B l) : InFragment A B l := by
  have hT : Typed genSignature (arrowLocation (arrowTyping A B) 0 1) (caseStars l) := by
    intro k s hs
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    obtain ⟨Γ, hg, ht⟩ := h.typed q (List.mem_of_getElem? hq)
    exact ⟨Γ, rayTyped_case hg ht⟩
  have hshape : RcShaped (arrowTyping A B) (arrowPlacement 0 1) (caseStars l) := by
    refine rcShaped_of_arrowShape (show arrowTyping A B 0 = some A from rfl) rfl
      arrowShape_caseStars hT ⟨l.length, fun k hk => occurs_caseStars.mp hk⟩
      ⟨0, occurs_caseStars.mpr (List.length_pos_iff.mpr h.nonempty)⟩ ?_
    intro k k' p p' π π' hne hk hk'
    obtain ⟨q, hq, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp hk
    · obtain ⟨q', hq', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_caseStars.mp hk'
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        exact h.disjoint k k' q q' hq hq' hne
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  have hdet : Determinate (arrowLocation (arrowTyping A B) 0 1) (arrowPlacement 0 1)
      (caseStars l) := by
    intro k s hs Γ _ x τ j _ hx
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    refine ⟨⟨0, Nat.zero_lt_two⟩, rootSite 0, q.1, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    rcases groundStar_ray q.1 q.2 j with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hx
    · exact hasVar_siteRay_iff.mp hx
    · exact h.determinate q (List.mem_of_getElem? hq) x (hasVar_siteRay_iff.mp hx)
  have hadm : RcAdmissible (arrowTyping A B) (arrowPlacement 0 1) (caseStars l) :=
    { hshape with determinate := hdet }
  refine ⟨hadm, (memberIffExhaustive_holds _ 0 1 A B rfl rfl _ hadm).mpr fun a ha => ?_⟩
  obtain ⟨p, hp, hu⟩ := h.exhaustive a ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨Γ, hg, ht⟩ := h.typed p hp
  exact ⟨k, _, Γ, ⟨0, Nat.zero_lt_two⟩, p.1, caseStars_eq_some.mpr ⟨p, hk, rfl⟩,
    rayTyped_case hg ht,
    rfl, instanceSet_of_unifiable isValue_genValue hg ha hu.symm⟩

/-- **The fragment is the presentations that meet the conditions, proved** (generated; ledger
G0.exhaustive, given S0.*; the statement `fragmentCharacterised`): `caseConditions_of_inFragment`
and `inFragment_of_caseConditions`. -/
theorem fragmentCharacterised_holds : fragmentCharacterised :=
  fun _ _ _ => ⟨caseConditions_of_inFragment, inFragment_of_caseConditions⟩

/-- **Exactly one star matches each closed value** (support; ledger S0.exec): the guards are
exhaustive and pairwise non-unifiable, a closed value that two guards match unifying them. No
choice. -/
theorem existsUnique_matchesAt (h : CaseConditions A B l) {c : Term signature}
    (hc : IsValue genSignature A c) :
    ∃ k, MatchesAt l c k ∧ ∀ k', MatchesAt l c k' → k' = k := by
  obtain ⟨p, hp, hu⟩ := h.exhaustive c hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  refine ⟨k, ⟨p, hk, hu⟩, fun k' ⟨p', hk', hu'⟩ => Classical.byContradiction fun hne => ?_⟩
  obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hc)).mp hu
  obtain ⟨σ', hσ'⟩ := (unifiable_iff_subst (ground_of_isValue hc)).mp hu'
  exact h.disjoint k' k p' p hk' hk hne ⟨σ', σ, hσ'.trans hσ.symm⟩

end Fragment

/-! ## The tests and the pole -/

section Tests

/-- **Every test of the class is a test of the sequent, proved** (generated; ledger G0.roles, given
S0.*; the statement `testClassAdmissible`): by `arrowSequentTests`, the point `[−i(c)]` being a
closed point of `⟦A⟧`'s basis (`caseType_of_basisPoints`), `∅` a co-point of every type (#561's
`coPoints_empty`) and `ε` one too (`discardStar_coPoints`). No choice. -/
theorem testClassAdmissible_holds : testClassAdmissible := by
  rintro A B _ ⟨c, e, hc, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) c, coPointAt e, caseType_of_basisPoints ⟨c, hc, rfl⟩, ?_, rfl⟩
  cases e with
  | false => exact coPoints_empty B
  | true => exact discardStar_coPoints (sortInhabited_gen B)

/-- **The regime's pole separates nothing on the fragment over the class, proved** (generated;
ledger G0.roles, given S0.*; the statement `poleConstant`): an arrow of the fragment is a member of
`⊢ A^⊥, B`, so it passes every test of the sequent under `P_sh`, and every test of the class is one
(`testClassAdmissible_holds`). No choice beyond the lemmas'. -/
theorem poleConstant_holds : poleConstant :=
  fun A B _ hf X hX => hf.2.2 X (testClassAdmissible_holds A B X hX)

end Tests

/-! ## Scoped terms: substitutions that agree with a term substitution

A substitution on the scoped terms of a diagram, read on one vertex's variables, against a term
substitution: agreement on a term's variables gives the image (`subst_fromTerm_agree`), and an image
that is a term substitution's gives the agreement (`agree_of_subst_fromTerm`), matching. -/

section Scoped

/-- An agreement on a term's variables gives its image (a private helper). -/
private theorem subst_fromTerm_agree {V : Type} {η : V → Nat → ScopedTerm signature V} {v w : V}
    {σ : Nat → Term signature} {t : Term signature}
    (h : ∀ x, t.HasVar x → η v x = ScopedTerm.fromTerm w (σ x)) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v t) = ScopedTerm.fromTerm w (Term.subst σ t) := by
  induction t with
  | var y => exact h y rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst η (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (Term.subst σ (args i)))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

/-- A substitution that fixes a vertex's variables fixes its terms (a private helper). -/
private theorem subst_fromTerm_of_var {V : Type} {η : V → Nat → ScopedTerm signature V} {v : V}
    (h : ∀ x, η v x = .var v x) (t : Term signature) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v t) = ScopedTerm.fromTerm v t :=
  (subst_fromTerm_agree (σ := Term.var) fun x _ => h x).trans (by rw [Term.subst_var])

/-- An image that is a term substitution's gives the agreement on the term's variables, matching
(a private helper). -/
private theorem agree_of_subst_fromTerm {V : Type} {η : V → Nat → ScopedTerm signature V}
    {v w : V} {σ : Nat → Term signature} {g : Term signature}
    (h : ScopedTerm.subst η (ScopedTerm.fromTerm v g) = ScopedTerm.fromTerm w (Term.subst σ g)) :
    ∀ x, g.HasVar x → η v x = ScopedTerm.fromTerm w (σ x) := by
  induction g with
  | var y =>
      intro x hx
      cases hx
      exact h
  | app head args ih =>
      rintro x ⟨i, hx⟩
      have h' : ScopedTerm.app head (fun i => ScopedTerm.subst η (ScopedTerm.fromTerm v (args i))) =
          ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (Term.subst σ (args i))) := h
      injection h' with _ hargs
      exact ih i (congrFun hargs i) x hx

/-- A substitution across scopes of a term at one vertex (a private helper; the main library's
`substAcross_fromTerm` in `ExecutionOneVariable` is private). -/
private theorem substAcross_fromTerm {V W : Type} (v : V) (w : W) (t : Term signature) :
    ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm w t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- The colour-erased site ray `±ℓ(t)` (a private helper). -/
private theorem underlying_siteRay (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.underlying (LocalisedStellar.siteRay b ℓ t) = Term.app (.plain ℓ.colour) fun _ => t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]

/-- **The entry of a class from a principal solution whose outputs sit at one vertex** (support;
ledger S0.exec): for a representative `δ`, a principal solution `u` and an order `ord` of the free
ports, if `u` sends each free port's ray to the term `s i` at the vertex `o`, the entry is the star
`s`. The argument of the main library's `rayInjectiveExecution_oneVariable`, with the output given.
Choice: through `rayInjectiveExecution`. -/
theorem rayInjectiveExecution_of_actualisation (hMGU : HMGU) {Ψ : Constellation signature}
    {A : Bool → Nat → Prop} {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (δ : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d.val.val) (u : δ.PrincipalProblemSolution)
    (o : Fin δ.graph.vertexCount) {n : Nat} (s : Fin n → Term signature)
    (ord : IndexBijection (Fin n) {p : RayPort δ.graph // FreePort δ p})
    (hout : ∀ i, u.actualisation (ord.forward i) = ScopedTerm.fromTerm o (s i)) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨n, s⟩ := by
  let P : d.Presentation := ⟨δ, hδ, u⟩
  let g : {p : RayPort δ.graph // FreePort δ p} → ScopedTerm signature (Fin 1) :=
    fun p => ScopedTerm.fromTerm 0 (s (ord.backward p))
  have hact : ∀ p, P.output p = ScopedTerm.fromTerm o (s (ord.backward p)) := fun p => by
    have h := hout (ord.backward p)
    rw [ord.rightInv] at h
    exact h
  have hequiv : OutputEquivalent P.output g := by
    refine ⟨IndexBijection.identity _, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
      ⟨fun _ x => .var o x, fun p => ?_⟩⟩
    · change ScopedTerm.substAcross _ (P.output p) = g p
      rw [hact p]
      exact substAcross_fromTerm _ _ _
    · change ScopedTerm.substAcross _ (g p) = P.output p
      rw [hact p]
      exact substAcross_fromTerm _ _ _
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : outputRawStar ord (ScopeCode.forFin 1) g = ⟨n, s⟩ :=
    congrArg (Sigma.mk n) (funext fun i => by
      show (ScopedTerm.fromTerm (0 : Fin 1) (s (ord.backward (ord.forward i)))).toSource _ = s i
      rw [ord.leftInv]
      exact (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) _).trans
        (by rw [hcode, Term.rename_id]))
  have h := hequiv.variant.outputRawStar_variant δ.freePortOrder ord (ScopeCode.forFin _)
    (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU P).trans (Quotient.sound h)

end Scoped

/-! ## Classes around one star: alone, a leg and a fork

Three diagrams over any raw constellation, each a correct saturated class, with every class that
has a vertex at its centre equal to it (#561's embedding argument, `sourceDiagram_eq_of_embedding`),
and its entry. #561's fork and leg are tied to its stars `0`, `1` and `3`, to the positions `0` and
`1`, to a ground free ray and to the correctness of every diagram; here the stars and positions are
parameters, correctness is asked of the one diagram, given by one substitution per vertex, and the
entries are computed from principal solutions. -/

section Classes

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- Correctness from one substitution per vertex (a private helper). -/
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

/-- A class's representative on `R` uses every linkable port (a private helper; #561's is
private): saturation of `d.onRaw`, by #185's criterion. -/
private theorem onRaw_sealed (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∀ p, ¬ PortIncident (presentedDiagramOver d.onRaw) p →
      ¬ (presentedDiagramOver d.onRaw).Linkable p :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

/-- **A star with no link is a class alone, and every class with a vertex at it is that one**
(support; ledger S0.exec): #557's `exists_singleClass_of_isolated`, with its entry, the star
(`rayInjectiveExecution_of_single`), and every class with a vertex at the star equal to it, the
one-vertex diagram embedding in its representative with no linkable port
(`sourceDiagram_eq_of_embedding`). Choice: through the class carrier and the embedding argument. -/
theorem exists_isolatedClass (o : R.Occurrence)
    (hiso : ∀ a b, R.LinkedRefs A a b → a.1 ≠ o.val ∧ b.1 ≠ o.val) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars c [o.val] 0 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU c = Quotient.mk _ (R.starAt o)) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = o.val) → d = c := by
  obtain ⟨c, hc⟩ := exists_singleClass_of_isolated o hiso
  refine ⟨c, onStars_of_single hc, fun hMGU => rayInjectiveExecution_of_single hMGU hc,
    fun d ⟨u, hu⟩ => ?_⟩
  let f : DiagramEmbedding (presentedDiagramOver (PresentedDiagram.single A o))
      (presentedDiagramOver d.onRaw) :=
    { vertex := ⟨fun _ => u, fun i j _ => Fin.ext (by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        omega)⟩
      edge := ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
      starLabel := fun _ => hu.symm
      rayLink := fun f => Fin.elim0 f }
  have h := sourceDiagram_eq_of_embedding f d.onRaw_rayInjective fun p _ hl => by
    obtain ⟨b, hb⟩ := linkedRefs_of_linkable hl
    exact (hiso _ _ hb).1 rfl
  exact Subtype.ext (Subtype.ext (d.onRaw_class.symm.trans (h.symm.trans hc)))

/-! ### The leg: one link from a star to a one-ray star -/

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

/-- The leg's class, its free port and every class with a vertex at its source (a private helper):
for a link `e` from `(i, qL)` to the one-ray star `j`, whose source star has its other ray at `qF`,
linked to nothing, the diagram of `e` is ray-injective and saturated, its one free port is
`(0, qF)`, and, once correct, it is a class on `[i, j]` with one edge, equal to every class with a
vertex at `i`. -/
private theorem legCore {i j qL qF : Nat} (hij : i ≠ j) (hq : qL ≠ qF)
    (hL : ∀ b, R.LinkedRefs A (i, qL) b ↔ b = (j, 0)) (hfree : ∀ b, ¬ R.LinkedRefs A (i, qF) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = qL ∨ p = qF) ∧ (k = j → p = 0))
    {z : Term signature} (hz : R.rayRef i qF = some z) {e : DependencyEdge R A}
    (hs : e.source = i) (htg : e.target = j) (hl : e.left.index.val = qL)
    (hr : e.right.index.val = 0) :
    ∃ hi : DiagramRayInjective (presentedDiagramOver (legPresented e)),
    ∃ hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (legPresented e)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) A),
    ∃ ord : IndexBijection (Fin 1)
      {p : RayPort (presentedDiagramOver (legPresented e)).graph //
        FreePort (presentedDiagramOver (legPresented e)) p},
      (∀ k, (ord.forward k).val.vertex.val = 0 ∧ (ord.forward k).val.position = qF) ∧
      (presentedDiagramOver (legPresented e)).freeRayValue (ord.forward 0) = z ∧
      ∀ hc : (presentedDiagramOver (legPresented e)).correct2022,
        OnStars (⟨⟨sourceDiagramOf (presentedDiagramOver (legPresented e)), hi⟩, hsat, hc⟩ :
          RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) [i, j] 1 ∧
        ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
          (∃ u, d.onRaw.presentation.map.vertex u = i) →
            d = ⟨⟨sourceDiagramOf (presentedDiagramOver (legPresented e)), hi⟩, hsat, hc⟩ := by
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
  refine ⟨hi, hsat, ord, fun _ => ⟨rfl, rfl⟩,
    (DiagramOver.freeRayValue_eq δ (ord.forward 0) (r0.castOcc hs.symm) hr0).trans hr0v,
    fun hc => ⟨⟨δ, rfl, rfl, rfl, fun k => ?_⟩, fun d ⟨u, hu⟩ => ?_⟩⟩
  · show [i, j][k.val]? = some (D.presentation.map.vertex k)
    rw [hlab k]
    exact legLabel_getElem k
  · have hsatd := onRaw_sealed d
    obtain ⟨a, w, q, hla, ha⟩ := exists_edgeAt hsatd u (p := qL) (b := (j, 0))
      (by rw [hu]; exact (hL _).mpr rfl)
    rw [hu] at hla
    obtain ⟨hw, rfl⟩ := Prod.mk.inj ((hL _).mp hla)
    have h := sourceDiagram_eq_of_embedding (legEmbedding hij hs htg hl hr u w a hu hw ha)
      d.onRaw_rayInjective hseal
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

/-- **The leg to a variable: its class and its entry, the free ray unchanged** (support; ledger
S0.exec): when the reference `(i, qL)`, a site ray `±ℓ(t)` with a plain payload, is linked to
`(j, 0)` and nothing else, the star `j`'s one ray being `∓ℓ(x)`, the star `i`'s other ray `z`, at
`qF`, linked to nothing, the diagram of the link is a correct saturated class on `[i, j]` with one
edge, equal to every class with a vertex at `i`; a principal solution sends `j`'s variable to `t`
and fixes `i`'s, so its entry is `[z]`. With `ε`, the leg of an unmatched star, whose entry is its
guard ray. Choice: through the class carrier and the embedding argument. -/
theorem exists_boundLegClass {i j qL qF : Nat} (hij : i ≠ j) (hq : qL ≠ qF)
    (hL : ∀ b, R.LinkedRefs A (i, qL) b ↔ b = (j, 0)) (hfree : ∀ b, ¬ R.LinkedRefs A (i, qF) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = qL ∨ p = qF) ∧ (k = j → p = 0))
    {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hx : R.rayRef i qL = some (LocalisedStellar.siteRay b ℓ t))
    (hy : R.rayRef j 0 = some (LocalisedStellar.siteRay (!b) ℓ X))
    {z : Term signature} (hz : R.rayRef i qF = some z) :
    ∃ c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars c [i, j] 1 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU c = Quotient.mk _ (unaryStar z)) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = i) → d = c := by
  obtain ⟨e, hs, htg, hl, hr⟩ := exists_edge_of_linkedRefs ((hL _).mpr rfl)
  obtain ⟨hi, hsat, ord, hord, hval, hcore⟩ := legCore hij hq hL hfree hrays hz hs htg hl hr
  have hel : e.left.value = LocalisedStellar.siteRay b ℓ t :=
    LocalisedStellar.value_of_rayRef e.left (a := (i, qL)) (Prod.ext hs hl) hx
  have her : e.right.value = LocalisedStellar.siteRay (!b) ℓ X :=
    LocalisedStellar.value_of_rayRef e.right (a := (j, 0)) (Prod.ext htg hr) hy
  let δ := presentedDiagramOver (legPresented e)
  have hc : δ.correct2022 := correct_of_vertexSubst
    (fun v => if v.val = 1 then (fun x => if x = 0 then t else .var x) else Term.var) fun _ => by
      show Term.subst Term.var (Term.underlying e.left.value) =
        Term.subst (fun x => if x = 0 then t else .var x) (Term.underlying e.right.value)
      rw [hel, her, underlying_siteRay _ _ ht, underlying_siteRay _ _ plainTerm_X, Term.subst_var]
      rfl
  obtain ⟨hon, huniq⟩ := hcore hc
  refine ⟨⟨⟨sourceDiagramOf δ, hi⟩, hsat, hc⟩, hon, fun hMGU => ?_, huniq⟩
  -- the principal solution: `j`'s variable to `t`, every other variable fixed
  let v₀ : Fin δ.graph.vertexCount := ⟨0, Nat.zero_lt_two⟩
  let v₁ : Fin δ.graph.vertexCount := ⟨1, Nat.one_lt_two⟩
  let e₀ : Fin δ.graph.edgeCount := ⟨0, Nat.one_pos⟩
  have heq : ∀ η : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount),
      ScopedEquation.Satisfied η (δ.underlyingEquation e₀) ↔
        ScopedTerm.subst η (ScopedTerm.fromTerm v₀ t) = η v₁ 0 := by
    intro η
    show ScopedTerm.subst η (ScopedTerm.fromTerm v₀ (Term.underlying e.left.value)) =
        ScopedTerm.subst η (ScopedTerm.fromTerm v₁ (Term.underlying e.right.value)) ↔ _
    rw [hel, her, underlying_siteRay _ _ ht, underlying_siteRay _ _ plainTerm_X]
    constructor
    · intro h
      injection h with _ h'
      exact congrFun h' ⟨0, LocalisedStellar.arity_site ℓ⟩
    · intro h
      exact congrArg (ScopedTerm.app _) (funext fun _ => h)
  let η₀ : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount) :=
    fun v x => if v = v₁ ∧ x = 0 then ScopedTerm.fromTerm v₀ t else .var v x
  have hη₀ : ∀ x, η₀ v₀ x = .var v₀ x := fun x =>
    ite_eq_right fun h => Nat.zero_ne_one (congrArg Fin.val h.1)
  let u : δ.PrincipalProblemSolution :=
    { substitution := η₀
      solves := fun f => by
        rw [legGraph_edge_eq f e₀, heq, subst_fromTerm_of_var hη₀]
        exact (ite_eq_left ⟨rfl, rfl⟩).symm
      principal := fun η hη => ⟨η, fun v x => by
        by_cases hvx : v = v₁ ∧ x = 0
        · obtain ⟨hv, hx⟩ := hvx
          subst hv
          subst hx
          show η v₁ 0 = ScopedTerm.subst η (if v₁ = v₁ ∧ 0 = 0 then _ else _)
          rw [ite_eq_left ⟨rfl, rfl⟩]
          exact ((heq η).mp (hη e₀)).symm
        · show η v x = ScopedTerm.subst η (if v = v₁ ∧ x = 0 then _ else _)
          rw [ite_eq_right hvx]
          rfl⟩ }
  refine rayInjectiveExecution_of_actualisation hMGU δ rfl u v₀ (fun _ => z) ord fun k => ?_
  have hk : (ord.forward k).val.vertex = v₀ := Fin.ext (hord k).1
  show ScopedTerm.subst η₀ (δ.freeRayTerm (ord.forward k)) = _
  rw [DiagramOver.freeRayTerm_eq_freeRayValue, hk, subst_fromTerm_of_var hη₀,
    show ord.forward k = ord.forward 0 from congrArg ord.forward (Fin.ext (by
      have := k.isLt
      show k.val = 0
      omega)), hval]

/-- **The leg to a matched closed payload: its class and its entry, the free ray instantiated**
(support; ledger S0.exec): when the reference `(i, qL)`, a site ray `±ℓ(g)` with a plain payload, is
linked to `(j, 0)` and nothing else, the star `j`'s one ray being `∓ℓ(c)` with `c` closed and plain
and `σ` sending `g` to `c`, and the star `i`'s other ray `z`, at `qF`, is linked to nothing and has
its variables among `g`'s, the diagram of the link is a correct saturated class on `[i, j]` with one
edge, equal to every class with a vertex at `i`. Every solution of its equation sends `g`'s
variables to their values under `σ` (`agree_of_subst_fromTerm`), so its entry is `[zσ]`. Against
`∅`, the matched star's class, whose entry is the output `[−o(f c)]`. Choice: through the class
carrier, the embedding argument and the principal solution that `hMGU` gives. -/
theorem exists_matchedLegClass {i j qL qF : Nat} (hij : i ≠ j) (hq : qL ≠ qF)
    (hL : ∀ b, R.LinkedRefs A (i, qL) b ↔ b = (j, 0)) (hfree : ∀ b, ¬ R.LinkedRefs A (i, qF) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = qL ∨ p = qF) ∧ (k = j → p = 0))
    {b : Bool} {ℓ : StableSite} {g c : Term signature} (hg : PlainTerm g) (pc : PlainTerm c)
    (hc : Term.Ground c) (hx : R.rayRef i qL = some (LocalisedStellar.siteRay b ℓ g))
    (hy : R.rayRef j 0 = some (LocalisedStellar.siteRay (!b) ℓ c))
    {σ : Nat → Term signature} (hσ : Term.subst σ g = c)
    {z : Term signature} (hz : R.rayRef i qF = some z) (hzg : ∀ x, z.HasVar x → g.HasVar x) :
    ∃ cl : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars cl [i, j] 1 ∧
      (∀ hMGU : HMGU,
        rayInjectiveExecution hMGU cl = Quotient.mk _ (unaryStar (Term.subst σ z))) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = i) → d = cl := by
  obtain ⟨e, hs, htg, hl, hr⟩ := exists_edge_of_linkedRefs ((hL _).mpr rfl)
  obtain ⟨hi, hsat, ord, hord, hval, hcore⟩ := legCore hij hq hL hfree hrays hz hs htg hl hr
  have hel : e.left.value = LocalisedStellar.siteRay b ℓ g :=
    LocalisedStellar.value_of_rayRef e.left (a := (i, qL)) (Prod.ext hs hl) hx
  have her : e.right.value = LocalisedStellar.siteRay (!b) ℓ c :=
    LocalisedStellar.value_of_rayRef e.right (a := (j, 0)) (Prod.ext htg hr) hy
  let δ := presentedDiagramOver (legPresented e)
  have hcorr : δ.correct2022 := correct_of_vertexSubst
    (fun v => if v.val = 0 then σ else Term.var) fun _ => by
      show Term.subst σ (Term.underlying e.left.value) =
        Term.subst Term.var (Term.underlying e.right.value)
      rw [hel, her, underlying_siteRay _ _ hg, underlying_siteRay _ _ pc, Term.subst_var]
      show Term.app _ (fun _ => Term.subst σ g) = _
      rw [hσ]
  obtain ⟨hon, huniq⟩ := hcore hcorr
  refine ⟨⟨⟨sourceDiagramOf δ, hi⟩, hsat, hcorr⟩, hon, fun hMGU => ?_, huniq⟩
  let v₀ : Fin δ.graph.vertexCount := ⟨0, Nat.zero_lt_two⟩
  let v₁ : Fin δ.graph.vertexCount := ⟨1, Nat.one_lt_two⟩
  let e₀ : Fin δ.graph.edgeCount := ⟨0, Nat.one_pos⟩
  obtain ⟨u⟩ := δ.principalProblemSolution_exists_of_singleMGU hcorr (hMGU _)
  have hmatch : ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v₀ g) =
      ScopedTerm.fromTerm v₁ (Term.subst σ g) := by
    have h := u.solves e₀
    change ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v₀ (Term.underlying e.left.value)) =
      ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v₁ (Term.underlying e.right.value)) at h
    rw [hel, her, underlying_siteRay _ _ hg, underlying_siteRay _ _ pc] at h
    injection h with _ h'
    rw [hσ, ← ScopedTerm.subst_fromTerm_of_ground u.substitution v₁
      (Term.ground_iff_forall_not_hasVar.mp hc)]
    exact congrFun h' ⟨0, LocalisedStellar.arity_site ℓ⟩
  have hagree := agree_of_subst_fromTerm hmatch
  refine rayInjectiveExecution_of_actualisation hMGU δ rfl u v₁ (fun _ => Term.subst σ z) ord
    fun k => ?_
  have hk : (ord.forward k).val.vertex = v₀ := Fin.ext (hord k).1
  show ScopedTerm.subst u.substitution (δ.freeRayTerm (ord.forward k)) = _
  rw [DiagramOver.freeRayTerm_eq_freeRayValue, hk,
    show ord.forward k = ord.forward 0 from congrArg ord.forward (Fin.ext (by
      have := k.isLt
      show k.val = 0
      omega)), hval]
  exact subst_fromTerm_agree fun x hx => hagree x (hzg x hx)

/-! ### The fork: one star with two one-ray leaves -/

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

/-- **The fork: a star whose two rays each meet one one-ray star, closed** (support; ledger
S0.exec): when the reference `(a, 0)` is linked to `(b, 0)` and nothing else, `(a, 1)` to `(c, 0)`
and nothing else, the star `a` has rays at `0` and `1` only, the stars `b` and `c` at `0` only, and
one substitution per star solves the two links, the fork is a correct saturated class: closed, so
saturated, on `[a, b, c]` with two edges, and its entry is the empty star `[]`. Every class with a
vertex at `a` is it (`exists_edgeAt`, `sourceDiagram_eq_of_embedding`). #561's `exists_forkClass`
for any three distinct stars, with the correctness of the fork alone. Against `ε`, the matched
star's class. Choice: through the class carrier and the embedding argument. -/
theorem exists_forkClassAt {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hL0 : ∀ y, R.LinkedRefs A (a, 0) y ↔ y = (b, 0))
    (hL1 : ∀ y, R.LinkedRefs A (a, 1) y ↔ y = (c, 0))
    (hrays : ∀ k p x, R.rayRef k p = some x →
      (k = a → p = 0 ∨ p = 1) ∧ (k = b → p = 0) ∧ (k = c → p = 0))
    {x₀ x₁ y w : Term signature} (hx₀ : R.rayRef a 0 = some x₀) (hx₁ : R.rayRef a 1 = some x₁)
    (hy : R.rayRef b 0 = some y) (hw : R.rayRef c 0 = some w)
    (hsol : ∃ θa θb θc : Nat → Term signature,
      Term.subst θa (Term.underlying x₀) = Term.subst θb (Term.underlying y) ∧
        Term.subst θa (Term.underlying x₁) = Term.subst θc (Term.underlying w)) :
    ∃ cl : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars cl [a, b, c] 2 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU cl = UnorderedAlphaStar.empty) ∧
      ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A,
        (∃ u, d.onRaw.presentation.map.vertex u = a) → d = cl := by
  obtain ⟨e₀, h₀s, h₀t, h₀l, h₀r⟩ := exists_edge_of_linkedRefs ((hL0 _).mpr rfl)
  obtain ⟨e₁, h₁s, h₁t, h₁l, h₁r⟩ := exists_edge_of_linkedRefs ((hL1 _).mpr rfl)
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
    fun d ⟨u, hu⟩ => ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  · have hsat := onRaw_sealed d
    obtain ⟨a₀, w₁, q₁, hl₀, ha₀⟩ := exists_edgeAt hsat u (p := 0) (b := (b, 0))
      (by rw [hu]; exact (hL0 _).mpr rfl)
    obtain ⟨a₁, w₃, q₃, hl₁, ha₁⟩ := exists_edgeAt hsat u (p := 1) (b := (c, 0))
      (by rw [hu]; exact (hL1 _).mpr rfl)
    rw [hu] at hl₀ hl₁
    obtain ⟨hw₁, rfl⟩ := Prod.mk.inj ((hL0 _).mp hl₀)
    obtain ⟨hw₃, rfl⟩ := Prod.mk.inj ((hL1 _).mp hl₁)
    have h := sourceDiagram_eq_of_embedding
      (forkEmbedding hab hac hbc h₀l h₀r h₁l h₁r u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₀ ha₁)
      d.onRaw_rayInjective fun p hni hl => hcl ⟨p, hl.portAvailable, hni⟩
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

/-- The labels of any representative of a class are the stars that `OnStars` names (a private
helper): an isomorphism of representatives keeps the labels. -/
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

end Classes

/-! ## The census: one class per star

For an arrow of the fragment and a test of the class, each star's class is one of the four above:
against `∅`, the matched star's leg to the point and each unmatched star alone; against `ε`, the
matched star's fork with the point and the consumer, and each unmatched star's leg to the consumer.
Every class has a vertex at a star of the arrow, a test star's one ray being linked to one, so these
are all the classes; their labels tell them apart. -/

section Census

variable {A B : CaseSort genSignature.Base} {l : Cases} {c : Term signature} {e : Bool}
  {Asel : Bool → Nat → Prop}

/-- The cases of a presentation that meets the conditions are plain (a private helper). -/
private theorem plain_of (h : CaseConditions A B l) : ∀ p ∈ l, PlainTerm p.1 ∧ PlainTerm p.2 :=
  fun p hp => by
    obtain ⟨Γ, hg, ht⟩ := h.typed p hp
    exact ⟨InTWith.plainTerm hg, InTWith.plainTerm ht⟩

/-- The census links, from either end (private helpers). -/
private theorem census_link_guard
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a)
    {j : Nat} (hj : MatchesAt l c j) (b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel (2 * j, 0) b ↔ b = (1, 0) := by
  rw [hL]
  unfold CensusLink
  constructor
  · rintro ((⟨j', -, h1, rfl⟩ | ⟨-, j', -, h1, -⟩) | (⟨j', -, -, h2⟩ | ⟨-, j', -, -, h2⟩))
    · rfl
    · simp only [Prod.mk.injEq] at h1
      omega
    · simp only [Prod.mk.injEq] at h2
      omega
    · simp only [Prod.mk.injEq] at h2
      omega
  · rintro rfl
    exact .inl (.inl ⟨j, hj, rfl, rfl⟩)

private theorem census_not_link_guard
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a)
    {j : Nat} (hj : ¬ MatchesAt l c j) (b : Nat × Nat) :
    ¬ ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel (2 * j, 0) b := by
  rw [hL]
  unfold CensusLink
  rintro ((⟨j', hj', h1, -⟩ | ⟨-, j', -, h1, -⟩) | (⟨j', -, -, h2⟩ | ⟨-, j', -, -, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    have hjj : j' = j := by omega
    exact hj (hjj ▸ hj')
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h2
    omega
  · simp only [Prod.mk.injEq] at h2
    omega

private theorem census_link_output
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a)
    {j : Nat} (hjn : j < l.length) (b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel (2 * j, 1) b ↔
      e = true ∧ b = (3, 0) := by
  rw [hL]
  unfold CensusLink
  constructor
  · rintro ((⟨j', -, h1, -⟩ | ⟨he, j', -, -, rfl⟩) | (⟨j', -, -, h2⟩ | ⟨-, j', -, -, h2⟩))
    · simp only [Prod.mk.injEq] at h1
      omega
    · exact ⟨he, rfl⟩
    · simp only [Prod.mk.injEq] at h2
      omega
    · simp only [Prod.mk.injEq] at h2
      omega
  · rintro ⟨he, rfl⟩
    exact .inl (.inr ⟨he, j, hjn, rfl, rfl⟩)

private theorem census_link_test
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a)
    {k p x y : Nat} (hk : k = 1 ∨ k = 3)
    (h : ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel (k, p) (x, y)) :
    ∃ j, j < l.length ∧ x = 2 * j := by
  rw [hL] at h
  unfold CensusLink at h
  rcases h with ((⟨j', -, h1, -⟩ | ⟨-, j', -, h1, -⟩) |
    (⟨j', ⟨q, hq, -⟩, h1, -⟩ | ⟨-, j', hj', h1, -⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    exact ⟨j', (List.getElem?_eq_some_iff.mp hq).1, h1.1⟩
  · simp only [Prod.mk.injEq] at h1
    exact ⟨j', hj', h1.1⟩

private theorem census_isolated
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest c false)).LinkedRefs Asel a b ↔
      CensusLink l c false a b ∨ CensusLink l c false b a)
    {j : Nat} (hj : ¬ MatchesAt l c j) (a b : Nat × Nat)
    (h : ((caseStars l).disjointUnion (inputTest c false)).LinkedRefs Asel a b) :
    a.1 ≠ 2 * j ∧ b.1 ≠ 2 * j := by
  rw [hL] at h
  unfold CensusLink at h
  rcases h with ((⟨j', hj', rfl, rfl⟩ | ⟨h, -⟩) | (⟨j', hj', rfl, rfl⟩ | ⟨h, -⟩))
  · refine ⟨fun h1 => hj ?_, fun h1 => by change 1 = 2 * j at h1; omega⟩
    have hjj : j' = j := by change 2 * j' = 2 * j at h1; omega
    exact hjj ▸ hj'
  · cases h
  · refine ⟨fun h1 => by change 1 = 2 * j at h1; omega, fun h1 => hj ?_⟩
    have hjj : j' = j := by change 2 * j' = 2 * j at h1; omega
    exact hjj ▸ hj'
  · cases h

/-- The positions of the union's rays (a private helper). -/
private theorem census_rays {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    (k % 2 = 0 → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0) := by
  rcases rayKind_union h with ⟨j, q, -, rfl, rfl, -⟩ | ⟨j, q, -, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
    ⟨-, rfl, rfl, -⟩
  · exact ⟨fun _ => .inl rfl, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => .inr rfl, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩

/-- **The class of one star against `[−i(c)] ⊎ (Q ⊎ ∅)`** (a private helper): the matched star's
leg to the point (`∅`) or fork (`ε`), with the output `[−o(cσ)]` or `[]` as its entry, whatever the
matcher `σ`; an unmatched star alone (`∅`) or its leg to the consumer (`ε`), with the star or its
guard ray as its entry; in each case equal to every class with a vertex at the star. -/
private theorem census_starClass (h : CaseConditions A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) {j : Nat} {q : Term signature × Term signature}
    (hq : l[j]? = some q) :
    ∃ cl : Classes Asel (caseStars l) (inputTest c e),
      (∀ d : Classes Asel (caseStars l) (inputTest c e),
        (∃ u, d.onRaw.presentation.map.vertex u = 2 * j) → d = cl) ∧
      (MatchesAt l c j → OnStars cl (cond e [2 * j, 1, 3] [2 * j, 1]) (cond e 2 1) ∧
        ∀ σ : Nat → Term signature, Term.subst σ q.1 = c → ∀ hMGU : HMGU,
          rayInjectiveExecution hMGU cl =
            cond e UnorderedAlphaStar.empty (outputEntry (Term.subst σ q.2))) ∧
      (¬ MatchesAt l c j → OnStars cl (cond e [2 * j, 3] [2 * j]) (cond e 1 0) ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU cl = cond e (guardEntry q.1) (starEntry q)) := by
  have pc : PlainTerm c := InTWith.plainTerm hc
  have gc : Term.Ground c := ground_of_isValue hc
  have hL := linkedRefs_union_iff (e := e) hA (plain_of h) pc
  have hqm : q ∈ l := List.mem_of_getElem? hq
  have hjn : j < l.length := (List.getElem?_eq_some_iff.mp hq).1
  have pq1 := (plain_of h q hqm).1
  have pq2 := (plain_of h q hqm).2
  have hx0 : ((caseStars l).disjointUnion (inputTest c e)).rayRef (2 * j) 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) q.1) :=
    (rayRef_union_even _ _).trans (rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩)
  have hx1 : ((caseStars l).disjointUnion (inputTest c e)).rayRef (2 * j) 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) q.2) :=
    (rayRef_union_even _ _).trans (rayRef_caseStars.mpr ⟨q, hq, .inr ⟨rfl, rfl⟩⟩)
  have hzg : ∀ x, (LocalisedStellar.siteRay false (rootSite 1) q.2).HasVar x → q.1.HasVar x :=
    fun x hx => h.determinate q hqm x (hasVar_siteRay_iff.mp hx)
  -- a class whose `OnStars` names the star `2j` has a vertex there
  have hvertex : ∀ (cl : Classes Asel (caseStars l) (inputTest c e)) (L : List Nat) (m : Nat),
      OnStars cl L m → 2 * j ∈ L → ∃ u, cl.onRaw.presentation.map.vertex u = 2 * j :=
    fun cl _ _ hOn hmem => (labels_of_onStars hOn cl.onRaw_class).1 _ hmem
  by_cases hm : MatchesAt l c j
  · have hu : LocalisedStellar.Unifiable q.1 c := by
      obtain ⟨p, hp, hu⟩ := hm
      rw [hq] at hp
      cases hp
      exact hu
    obtain ⟨σ₀, hσ₀⟩ := (unifiable_iff_subst gc).mp hu
    cases e with
    | false =>
        have hfree : ∀ b, ¬ ((caseStars l).disjointUnion (inputTest c false)).LinkedRefs Asel
            (2 * j, 1) b := fun b hb => absurd ((census_link_output hL hjn b).mp hb).1 (by decide)
        have hrays : ∀ k p x, ((caseStars l).disjointUnion (inputTest c false)).rayRef k p =
            some x → (k = 2 * j → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) :=
          fun k p x hx => ⟨fun hk => (census_rays hx).1 (by omega), (census_rays hx).2.1⟩
        have hleg := fun (σ : Nat → Term signature) (hσ : Term.subst σ q.1 = c) =>
          exists_matchedLegClass (i := 2 * j) (j := 1) (qL := 0) (qF := 1) (by omega) (by decide)
            (census_link_guard hL hm) hfree hrays pq1 pc gc hx0 rayRef_union_point hσ hx1 hzg
        obtain ⟨cl, hOn, -, huniq⟩ := hleg σ₀ hσ₀
        refine ⟨cl, huniq, fun _ => ⟨hOn, fun σ hσ hMGU => ?_⟩, fun hn => absurd hm hn⟩
        obtain ⟨cl', hOn', hE', -⟩ := hleg σ hσ
        rw [← huniq cl' (hvertex cl' _ _ hOn' (by simp))]
        exact hE' hMGU
    | true =>
        have hrays : ∀ k p x, ((caseStars l).disjointUnion (inputTest c true)).rayRef k p =
            some x → (k = 2 * j → p = 0 ∨ p = 1) ∧ (k = 1 → p = 0) ∧ (k = 3 → p = 0) :=
          fun k p x hx => ⟨fun hk => (census_rays hx).1 (by omega), (census_rays hx).2⟩
        have hsol : ∃ θa θb θc : Nat → Term signature,
            Term.subst θa (Term.underlying (LocalisedStellar.siteRay true (rootSite 0) q.1)) =
              Term.subst θb (Term.underlying (LocalisedStellar.siteRay false (rootSite 0) c)) ∧
            Term.subst θa (Term.underlying (LocalisedStellar.siteRay false (rootSite 1) q.2)) =
              Term.subst θc (Term.underlying (LocalisedStellar.siteRay true (rootSite 1) X)) := by
          refine ⟨σ₀, Term.var, fun _ => Term.subst σ₀ q.2, ?_, ?_⟩
          · rw [underlying_siteRay _ _ pq1, underlying_siteRay _ _ pc, Term.subst_var]
            show Term.app _ (fun _ => Term.subst σ₀ q.1) = _
            rw [hσ₀]
          · rw [underlying_siteRay _ _ pq2, underlying_siteRay _ _ plainTerm_X]
            rfl
        obtain ⟨cl, hOn, hE, huniq⟩ := exists_forkClassAt (a := 2 * j) (b := 1) (c := 3)
          (by omega) (by omega) (by decide) (census_link_guard hL hm)
          (fun y => (census_link_output hL hjn y).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩) hrays
          hx0 hx1 rayRef_union_point rayRef_union_consumer hsol
        exact ⟨cl, huniq, fun _ => ⟨hOn, fun _ _ hMGU => hE hMGU⟩, fun hn => absurd hm hn⟩
  · cases e with
    | false =>
        have hocc : (((caseStars l).disjointUnion (inputTest c false)) (2 * j)).isSome := by
          rw [RawConstellation.disjointUnion_even]
          exact occurs_caseStars.mpr hjn
        obtain ⟨cl, hOn, hE, huniq⟩ :=
          exists_isolatedClass (A := Asel) ⟨2 * j, hocc⟩ (census_isolated hL hm)
        have hstar : ((caseStars l).disjointUnion (inputTest c false)).starAt ⟨2 * j, hocc⟩ =
            groundStar q.1 q.2 :=
          Option.get_of_eq_some _ ((RawConstellation.disjointUnion_even _ _ _).trans
            (caseStars_eq_some.mpr ⟨q, hq, rfl⟩))
        refine ⟨cl, huniq, fun hm' => absurd hm' hm, fun _ => ⟨hOn, fun hMGU => ?_⟩⟩
        rw [hE hMGU, hstar]
        rfl
    | true =>
        have hrays : ∀ k p x, ((caseStars l).disjointUnion (inputTest c true)).rayRef k p =
            some x → (k = 2 * j → p = 1 ∨ p = 0) ∧ (k = 3 → p = 0) :=
          fun k p x hx => ⟨fun hk => ((census_rays hx).1 (by omega)).symm, (census_rays hx).2.2⟩
        obtain ⟨cl, hOn, hE, huniq⟩ := exists_boundLegClass (i := 2 * j) (j := 3) (qL := 1)
          (qF := 0) (by omega) (by decide)
          (fun y => (census_link_output hL hjn y).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)
          (census_not_link_guard hL hm) hrays (b := false) pq2 hx1 rayRef_union_consumer hx0
        exact ⟨cl, huniq, fun hm' => absurd hm' hm, fun _ => ⟨hOn, fun hMGU => hE hMGU⟩⟩

/-- **The classes of a presentation's union with a test of the class are its stars'** (a private
helper): one class per star, distinct, and no other, with the shapes and entries of
`census_starClass`. -/
private theorem census_classes (h : CaseConditions A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) :
    ∃ cls : Fin l.length → Classes Asel (caseStars l) (inputTest c e),
      (∀ d, ∃ k, d = cls k) ∧ (∀ k k', cls k = cls k' → k = k') ∧
      ∀ (k : Fin l.length) (q : Term signature × Term signature), l[(k : Nat)]? = some q →
        (MatchesAt l c k →
          OnStars (cls k) (cond e [2 * (k : Nat), 1, 3] [2 * (k : Nat), 1]) (cond e 2 1) ∧
          ∀ σ : Nat → Term signature, Term.subst σ q.1 = c → ∀ hMGU : HMGU,
            rayInjectiveExecution hMGU (cls k) =
              cond e UnorderedAlphaStar.empty (outputEntry (Term.subst σ q.2))) ∧
        (¬ MatchesAt l c k →
          OnStars (cls k) (cond e [2 * (k : Nat), 3] [2 * (k : Nat)]) (cond e 1 0) ∧
          ∀ hMGU : HMGU, rayInjectiveExecution hMGU (cls k) =
            cond e (guardEntry q.1) (starEntry q)) := by
  have hspec := fun k : Fin l.length =>
    census_starClass (e := e) h hc hA (List.getElem?_eq_getElem k.isLt)
  let cls := fun k => Classical.choose (hspec k)
  have hcls : ∀ k, _ := fun k => Classical.choose_spec (hspec k)
  have hL := linkedRefs_union_iff (e := e) hA (plain_of h) (InTWith.plainTerm hc)
  have hsym : ∀ {a b}, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel a b →
      ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs Asel b a :=
    fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
  -- the stars of a class's representative
  have hshape : ∀ k : Fin l.length, ∃ L m, OnStars (cls k) L m ∧ 2 * (k : Nat) ∈ L ∧
      ∀ a ∈ L, a = 2 * (k : Nat) ∨ a = 1 ∨ a = 3 := fun k => by
    by_cases hm : MatchesAt l c k
    · refine ⟨_, _, ((hcls k).2.1 hm).1, ?_, ?_⟩ <;> cases e <;> simp
    · refine ⟨_, _, ((hcls k).2.2 hm).1, ?_, ?_⟩ <;> cases e <;> simp
  refine ⟨cls, fun d => ?_, fun k k' hkk => ?_, fun k q hq => ?_⟩
  · have hsat := onRaw_sealed d
    let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    have hat : ∀ j (hj : j < l.length) u, d.onRaw.presentation.map.vertex u = 2 * j →
        ∃ k, d = cls k := fun j hj u hu => ⟨⟨j, hj⟩, (hcls ⟨j, hj⟩).1 d ⟨u, hu⟩⟩
    rcases occurs_union (d.onRaw.presentation.map.vertexDefined v₀) with ⟨h1, h2⟩ | h1 | ⟨he, h1⟩
    · exact hat _ h2 v₀ (by omega)
    · obtain ⟨k₀, hk₀, -⟩ := existsUnique_matchesAt h hc
      obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (2 * k₀, 0))
        (by rw [h1]; exact hsym ((census_link_guard hL hk₀ _).mpr rfl))
      rw [h1] at hlw
      obtain ⟨j, hj, hw⟩ := census_link_test hL (.inl rfl) hlw
      exact hat j hj w hw
    · have hn : 0 < l.length := List.length_pos_iff.mpr h.nonempty
      obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt hsat v₀ (p := 0) (b := (2 * 0, 1))
        (by rw [h1]; exact hsym ((census_link_output hL hn _).mpr ⟨he, rfl⟩))
      rw [h1] at hlw
      obtain ⟨j, hj, hw⟩ := census_link_test hL (.inr rfl) hlw
      exact hat j hj w hw
  · obtain ⟨L, m, hOn, hmem, -⟩ := hshape k
    obtain ⟨L', m', hOn', -, hsub⟩ := hshape k'
    rw [hkk] at hOn
    obtain ⟨v, hv⟩ := (labels_of_onStars hOn (cls k').onRaw_class).1 _ hmem
    have hin := (labels_of_onStars hOn' (cls k').onRaw_class).2 v
    rw [hv] at hin
    rcases hsub _ hin with h1 | h1 | h1
    · exact Fin.ext (by omega)
    · omega
    · omega
  · have hqk : q = l[(k : Nat)] := Option.some.inj (hq.symm.trans (List.getElem?_eq_getElem k.isLt))
    subst hqk
    exact (hcls k).2

/-- **The census of the classes, proved** (generated; ledger G1.eqc, given S0.*; the statement
`classCensus`): the fragment's conditions (`caseConditions_of_inFragment`) give exactly one match
(`existsUnique_matchesAt`) and the links (`linkedRefs_union_iff`); each star's class is its leg,
fork or one-vertex diagram (`exists_matchedLegClass`, `exists_forkClassAt`, `exists_isolatedClass`,
`exists_boundLegClass`), every class has a vertex at a star of the arrow (`exists_edgeAt`), and the
labels of the representatives tell the classes apart. Choice: through the class carrier. -/
theorem classCensus_holds : classCensus := by
  intro A B l hf c hc e
  have h := caseConditions_of_inFragment hf
  refine ⟨existsUnique_matchesAt h hc, fun Asel hA => ?_⟩
  obtain ⟨cls, hsurj, hinj, hspec⟩ := census_classes (e := e) h hc hA
  exact ⟨linkedRefs_union_iff hA (plain_of h) (InTWith.plainTerm hc), cls, hsurj, hinj,
    fun k => ⟨fun hm => ((hspec k _ (List.getElem?_eq_getElem k.isLt)).1 hm).1,
      fun hm => ((hspec k _ (List.getElem?_eq_getElem k.isLt)).2 hm).1⟩⟩

/-- **The census of the entries, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `entryCensus`): the entries are those of the stars' classes (`census_classes`), the
matched star's output under any matcher, or `[]` with `ε`, and each unmatched star whole, or its
guard ray with `ε`. Choice: through the class carrier and the entries. -/
theorem entryCensus_holds : entryCensus := by
  intro A B l hf c hc e Asel hA hMGU s
  have h := caseConditions_of_inFragment hf
  have gc : Term.Ground c := ground_of_isValue hc
  obtain ⟨cls, hsurj, -, hspec⟩ := census_classes (e := e) h hc hA
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨k, rfl⟩ := hsurj d
    have hk := List.getElem?_eq_getElem k.isLt
    refine ⟨_, List.getElem_mem k.isLt, ?_⟩
    by_cases hm : MatchesAt l c k
    · obtain ⟨p, hp, hu⟩ := hm
      rw [hk] at hp
      cases hp
      obtain ⟨σ, hσ⟩ := (unifiable_iff_subst gc).mp hu
      exact .inl ⟨σ, hσ, ((hspec k _ hk).1 ⟨_, hk, hu⟩).2 σ hσ hMGU⟩
    · exact .inr ⟨fun hu => hm ⟨_, hk, hu⟩, ((hspec k _ hk).2 hm).2 hMGU⟩
  · rintro ⟨p, hp, hexp⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    have hkn : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
    rcases hexp with ⟨σ, hσ, rfl⟩ | ⟨hnu, rfl⟩
    · have hm : MatchesAt l c k :=
        ⟨p, hk, (unifiable_iff_subst gc).mpr ⟨σ, hσ⟩⟩
      exact ⟨cls ⟨k, hkn⟩, ((hspec ⟨k, hkn⟩ p hk).1 hm).2 σ hσ hMGU⟩
    · have hm : ¬ MatchesAt l c k := fun ⟨p', hp', hu⟩ => by
        rw [hk] at hp'
        cases hp'
        exact hnu hu
      exact ⟨cls ⟨k, hkn⟩, ((hspec ⟨k, hkn⟩ p hk).2 hm).2 hMGU⟩

/-- A bijection from the stars onto the classes (a private helper). -/
private noncomputable def starsBijection {α : Type} {n : Nat} (cls : Fin n → α)
    (hs : ∀ d, ∃ k, d = cls k) (hi : ∀ k k', cls k = cls k' → k = k') :
    IndexBijection (Fin n) α where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv k := hi _ _ (Classical.choose_spec (hs (cls k))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- `Fin n` and `Fin m` for `n = m` (a private helper). -/
private def finCastBijection {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- **Class multiplicity: one test decides, by the star count, proved** (generated; ledger G1.eqc,
given S0.*; the statement `multiplicityKernel`): against a test of the class, the classes of each
arrow are in bijection with its stars (`census_classes`), so a bijection of the classes is one of
`Fin n` with `Fin n'`, which forces `n = n'` (`IndexBijection.eq_of_fin`), and conversely. Choice:
through the class carrier and the bijection. -/
theorem multiplicityKernel_holds : multiplicityKernel := by
  rintro A B Asel hA l l' hf hf' X ⟨c, e, hc, rfl⟩
  obtain ⟨cls, hs, hi, -⟩ := census_classes (e := e) (caseConditions_of_inFragment hf) hc hA
  obtain ⟨cls', hs', hi', -⟩ := census_classes (e := e) (caseConditions_of_inFragment hf') hc hA
  constructor
  · rintro ⟨f⟩
    exact IndexBijection.eq_of_fin (((starsBijection cls hs hi).trans f).trans
      (starsBijection cls' hs' hi').symm)
  · intro hn
    exact ⟨(((starsBijection cls hs hi).symm.trans (finCastBijection hn)).trans
      (starsBijection cls' hs' hi'))⟩

end Census

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
