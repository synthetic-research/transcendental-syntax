import Experiments.CaseTyped.ContextualSufficiencyFullProofs

/-!
# R_c⁺: positive B1.5 at the typed points and over the split tests or the typed points, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the general statements of items 2 and 3 of
`CaseTyped.ContextualSufficiencyFull`, after the review of #570 (review 6184892318), item 1: "Prove
the variable-point census and separators and the full table as stated". No statement of
`CaseTyped.ContextualSufficiencyFull`, or of any other module, is changed here. Each proof is
`ContextualSufficiencyFull.X_holds` for its statement `X`, and every other declaration is in the
namespace `ContextualSufficiencyFullTable`. **Status: six statements are proved, as stated, and
none was found false: of item 2, `varPointTestAdmissible` and `varPointCensus`; of item 3, over
`SplitOrVarPointTestClass`, `splitOrVarPointMultiplicity`, `splitOrVarPointFin`,
`splitOrVarPointRoots` and `splitOrVarPointEntries`. The three separators of items 2 and 3 are
proved in `CaseTyped.ContextualSufficiencyFullTableCalibration`.**

**What it proves.**
- *The typed points are tests of the sequent* (`varPointTestAdmissible_holds`): `[−i(p)]`,
  `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers_holds`, with `universeOne_point`), and `∅` and `ε`
  are co-points of every type, so `[−i(p)] ⊎ (Q ⊎ ∅)` is a test of `⊢ A^⊥, B`
  (`arrowSequentTests_holds`).
- *The census at a typed point* (`exists_matchesAt`, `varPointCensus_holds`): some star matches `p`,
  `p` having a closed instance that a guard covers; the links are #564's, for any plain point; there
  is one class per star, each matched star with its own copy of the point. Each class is #564's,
  alone, a leg to the consumer or a fork, but for a matched star against `∅`: its leg to the point
  is #570's `exists_legClassAt`, whose entry is the output `[−o(tσ)]` for a principal unifier `σ` of
  the guard and `p`. Every class has a vertex at a star of the arrow, the point's and the consumer's
  rays being linked to stars only, and the labels tell the classes apart.
- *Class multiplicity and `⊥1` counting classes: the guarded partition*
  (`varPoint_starsBijection`, `splitOrVarPointMultiplicity_holds`): at a typed point the classes
  are in bijection with the stars, which one guard partition puts in bijection; at a split test,
  #570's `splitMultiplicityStated_holds`.
- *`⊥fin`: every interface* (`splitOrVarPointFin_holds`): the classes are the images of the stars
  or of `SplitIndex`, which lie in one list.
- *`⊥R` in both readings: the guarded partition* (`matchesAt_iff_meets`, `varPointRoots_iff`,
  `splitRoots_iff`, `splitOrVarPointRoots_holds`): every ray is coloured, so the roots are `[]`. At
  a split test `⊥R` holds exactly when the index has only the matched class, which a bijection of
  the indices keeps; at a typed point, on sets of entries exactly against `ε` when every star
  matches, a star matching exactly when its block meets the point's instances, and counting classes
  exactly against `ε` at one star.
- *Entry support and `⊥1` on sets of entries: the sharing* (`presentationEquivalent_of_sharing`,
  `splitOrVarPointEntries_holds`): one sharing gives equivalent presentations, and the entries of
  equivalent presentations' unions with a test are equal, by the library's invariance. The sharing
  is the constellation up to the library's identity: it meets the contract at every test, and
  compresses nothing.

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyFull`'s, from the review of
#557 (review 6177802951), item 5, and the review of #570 (review 6184892318), item 1; their source
contract is theirs. The facts used: from #561 (`CaseTyped.BoundaryTestCensusProofs`):
`exists_edgeAt`, `roots_eq_empty` and `coPoints_empty` (ll. 541, 1260 and 1341); from #564
(`CaseTyped.ContextualSufficiencyProofs`): `caseStars_eq_some`, `occurs_caseStars`,
`rayRef_caseStars`, `rayKind_union`, `rayRef_union_even`, `rayRef_union_point`,
`rayRef_union_consumer`, `occurs_union`, `hasColour_union`, `supportBelow_union`,
`linkedRefs_union_iff`, `caseConditions_of_inFragment`, `exists_isolatedClass`,
`exists_boundLegClass` and `exists_forkClassAt` (ll. 168, 175, 182, 249, 265, 272, 281, 292, 318,
325, 341, 432, 751, 993 and 1335); from #566 (`CaseTyped.ContextualSufficiencyKernels`):
`unifiable_rename` and `starEntry_eq_iff` (ll. 184 and 197); from #570
(`CaseTyped.ContextualSufficiencyFullProofs`): `exists_commonInstance`, `occurs_splitUnion`,
`hasColour_splitUnion`, `exists_legClassAt`, `splitCensus_holds`, `exists_blockBijection`,
`splitIndex_nonempty` and `splitMultiplicityStated_holds` (ll. 173, 321, 344, 659, 1632, 1734, 1787
and 1852). From the main library: `IndexBijection.eq_of_fin` (`TranscendentalSyntax.CyclicCovers`,
l. 80), `rayInjectiveSaturated_iff_not_linkable` (`TranscendentalSyntax.RayInjectiveSaturation`,
l. 954), `OrthogonalRootsClasses.orthogonalRoots` (`TranscendentalSyntax.Orthogonality`, l. 285),
`PresentationEquiv.refl` (`TranscendentalSyntax.ConstellationIdentity`, l. 380),
`PresentationEquiv.disjointUnion` (`TranscendentalSyntax.ConstellationUnion`, l. 149),
`rayInjectiveExecutionEntries_presentationEquiv` (`TranscendentalSyntax.ExecutionEntries`, l. 256)
and `Term.subst_of_ground` (`TranscendentalSyntax.TermVariables`, l. 127). From R_c⁺:
`typeMembers_holds` (`CaseTyped.InternalCompleteness`, l. 627), `universeOne_point`,
`arrowSequentTests_holds` and `discardStar_coPoints` (`CaseTyped.Roles`, ll. 288, 707 and 610),
`exists_closedSorted_gen` (`CaseTyped.NegativeGuardProofs`, l. 254), `ground_of_isValue` and
`isValue_subst_of_closedSorted` (`CaseTyped.Grounding`, ll. 561 and 1284), `InTWith.plainTerm` and
`sortInhabited_gen` (`CaseTyped.Sorts`, ll. 410 and 961); from R00: `ErasedEquivalent.refl`
(`LocalisedStellar.ErasureCongruence`, l. 621).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the split tests in G2′'s normal form and the typed points with `∅` or `ε`, a selected subfamily of
B18's tests, and selections of both boundary sites' colours. No kernel where none is stated:
"minimum" is among the seven stated maps only. That the sharing is a solution: it is the
constellation up to the library's identity, and its proof here reads no census. No raw observation
is carried through `~E`: the entries' invariance is the library's under equivalent presentations,
renamings and reindexings, not `~E`. No closure of B1.5 or of C3; nothing about HoTT, dependent or
identity types; nothing at N.

**Choices made here.**
- *The classes are found by saturation and embeddings*, #561's and #564's method: a class with a
  vertex at a star is that star's, by the uniqueness of #564's and #570's classes around one star.
- *`⊥R` is read off the census as one fact per test kind* (`varPointRoots_iff`, `splitRoots_iff`),
  and the guarded partition transported through the stars' bijection and the indices'.
- *Entry support is proved through equivalent presentations*, the library's
  `rayInjectiveExecutionEntries_presentationEquiv`, not the census: so the lemma on two principal
  unifiers that the hand argument needs is not needed, the library's transport of presentations
  carrying it.
- *The private helpers copy #564's census links and #564's and #570's ray and class helpers*,
  private there: `plainTerm_X`, `underlying_siteRay`, `onRaw_sealed`, `labels_of_onStars`,
  `plain_of`, `census_link_guard`, `census_not_link_guard`, `census_link_output`,
  `census_link_test`, `census_isolated`, `census_rays` and `indexBijection` (#564's
  `starsBijection`, #570's `indexBijection`).

**Choice.** As the axiom probe reports, `Classical.choice` is in all twelve public declarations:
`varPointTestAdmissible_holds`, through `typeMembers_holds`, whose (⇐) half reads the co-points'
shadows; `exists_matchesAt` and `matchesAt_iff_meets`, through `caseConditions_of_inFragment`;
`presentationEquivalent_of_sharing`, which chooses the bijection and the variant maps; and
`varPointCensus_holds`, `varPoint_starsBijection`, `varPointRoots_iff`, `splitRoots_iff` and the
four proofs of item 3, through the class carrier and the bijections.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`varPointTestAdmissible_holds` (G0.roles, given S0.*); `splitOrVarPointMultiplicity_holds` and
`splitOrVarPointFin_holds` (G1.eqc, given S0.*); `varPointCensus_holds`,
`splitOrVarPointRoots_holds` and `splitOrVarPointEntries_holds` (G1.eqc, given S0.* and L.hMGU).
Support, proved: the match at a typed point, the stars' bijection with the classes there,
matching as meeting, and `⊥R` at a typed point and at a split test (S0.exec); the sharing's
equivalence of presentations (S0.interface). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyFullProofs`, for #570's lemmas, and through it the
statements, #557's, #561's, #564's and #566's lemmas and the regime's roles and members. No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFullTable

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull

/-! ## Terms, rays and classes: private copies

#564's and #570's helpers that this module needs are private there; these are copies, listed in
the header. -/

section Helpers

private theorem plainTerm_X : PlainTerm X := .var 0

/-- The colour-erased site ray (a private helper; #564's and #570's are private). -/
private theorem underlying_siteRay (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.underlying (LocalisedStellar.siteRay b ℓ t) = Term.app (.plain ℓ.colour) fun _ => t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]

/-- A class's representative on `R` uses every linkable port (a private helper; #561's, #564's and
#570's are private). -/
private theorem onRaw_sealed {R : RawConstellation signature} {A : Bool → Nat → Prop}
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∀ p, ¬ PortIncident (presentedDiagramOver d.onRaw) p →
      ¬ (presentedDiagramOver d.onRaw).Linkable p :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

/-- The labels of any representative of a class are the stars that `OnStars` names (a private
helper; #564's and #570's are private). -/
private theorem labels_of_onStars {R : RawConstellation signature} {A : Bool → Nat → Prop}
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A}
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

/-- The cases of a presentation that meets the conditions are plain (a private helper; #564's and
#570's are private). -/
private theorem plain_of {A B : CaseSort genSignature.Base} {l : Cases} (h : CaseConditions A B l) :
    ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2 :=
  fun q hq => by
    obtain ⟨Γ, hg, ht⟩ := h.typed q hq
    exact ⟨InTWith.plainTerm hg, InTWith.plainTerm ht⟩

end Helpers

/-! ## The census at a typed point

#564's census against `[−i(c)] ⊎ (Q ⊎ ∅)`, for a point `p` with variables: several stars match, and
each matched star's class has its own copy of the point. Each star's class is #564's, but for the
matched star against `∅`, whose leg to the point is #570's `exists_legClassAt`, its entry the output
instantiated by a principal unifier of the guard and `p`. The links' helpers copy #564's, private
there; they hold for any point. -/

section VarCensus

variable {A B : CaseSort genSignature.Base} {l : Cases} {p : Term signature} {e : Bool}
  {Asel : Bool → Nat → Prop}

/-- **A typed point is matched by some star** (support; ledger S0.exec): `p ∈ T_A` has a closed
sorted instance, a closed value of `A` (`exists_closedSorted_gen`, `isValue_subst_of_closedSorted`),
which some guard unifies with, the guards being exhaustive; the closed instance unified, the guard
unifies with `p`. Choice: through `caseConditions_of_inFragment`. -/
theorem exists_matchesAt (hf : InFragment A B l) {Δ : SortCtx genSignature}
    (hp : InT genSignature Δ A p) : ∃ k, MatchesAt l p k := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Δ
  have hv := isValue_subst_of_closedSorted hθ hp
  obtain ⟨q, hq, α, β, hαβ⟩ := (caseConditions_of_inFragment hf).exhaustive _ hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
  exact ⟨k, q, hk, α, θ, hαβ.trans (Term.subst_of_ground (ground_of_isValue hv) β)⟩

/-- The census links, from either end (private helpers; #564's, private there). -/
private theorem census_link_guard
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b ↔
      CensusLink l p e a b ∨ CensusLink l p e b a)
    {j : Nat} (hj : MatchesAt l p j) (b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel (2 * j, 0) b ↔ b = (1, 0) := by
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
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b ↔
      CensusLink l p e a b ∨ CensusLink l p e b a)
    {j : Nat} (hj : ¬ MatchesAt l p j) (b : Nat × Nat) :
    ¬ ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel (2 * j, 0) b := by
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
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b ↔
      CensusLink l p e a b ∨ CensusLink l p e b a)
    {j : Nat} (hjn : j < l.length) (b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel (2 * j, 1) b ↔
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
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b ↔
      CensusLink l p e a b ∨ CensusLink l p e b a)
    {k q x y : Nat} (hk : k = 1 ∨ k = 3)
    (h : ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel (k, q) (x, y)) :
    ∃ j, j < l.length ∧ x = 2 * j := by
  rw [hL] at h
  unfold CensusLink at h
  rcases h with ((⟨j', -, h1, -⟩ | ⟨-, j', -, h1, -⟩) |
    (⟨j', ⟨q', hq', -⟩, h1, -⟩ | ⟨-, j', hj', h1, -⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    exact ⟨j', (List.getElem?_eq_some_iff.mp hq').1, h1.1⟩
  · simp only [Prod.mk.injEq] at h1
    exact ⟨j', hj', h1.1⟩

private theorem census_isolated
    (hL : ∀ a b, ((caseStars l).disjointUnion (inputTest p false)).LinkedRefs Asel a b ↔
      CensusLink l p false a b ∨ CensusLink l p false b a)
    {j : Nat} (hj : ¬ MatchesAt l p j) (a b : Nat × Nat)
    (h : ((caseStars l).disjointUnion (inputTest p false)).LinkedRefs Asel a b) :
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

/-- The positions of the union's rays (a private helper; #564's, private there). -/
private theorem census_rays {k q : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest p e)).rayRef k q = some x) :
    (k % 2 = 0 → q = 0 ∨ q = 1) ∧ (k = 1 → q = 0) ∧ (k = 3 → q = 0) := by
  rcases rayKind_union h with ⟨j, q', -, rfl, rfl, -⟩ | ⟨j, q', -, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
    ⟨-, rfl, rfl, -⟩
  · exact ⟨fun _ => .inl rfl, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => .inr rfl, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩

/-- **The class of one star against `[−i(p)] ⊎ (Q ⊎ ∅)`** (a private helper): a matched star's leg
to the point (`∅`), whose entry is its output instantiated by a principal unifier of its guard and
`p`, or its fork with the point and the consumer (`ε`), with entry `[]`; an unmatched star alone
(`∅`) or its leg to the consumer (`ε`), with the star or its guard ray as its entry; in each case
equal to every class with a vertex at the star. -/
private theorem varCensus_starClass (h : CaseConditions A B l) (plainP : PlainTerm p)
    (hA : MatchesBoth Asel) {j : Nat} {q : Term signature × Term signature}
    (hq : l[j]? = some q) :
    ∃ cl : Classes Asel (caseStars l) (inputTest p e),
      (∀ d : Classes Asel (caseStars l) (inputTest p e),
        (∃ u, d.onRaw.presentation.map.vertex u = 2 * j) → d = cl) ∧
      (MatchesAt l p j → OnStars cl (cond e [2 * j, 1, 3] [2 * j, 1]) (cond e 2 1) ∧
        ∀ hMGU : HMGU,
          (e = true → rayInjectiveExecution hMGU cl = UnorderedAlphaStar.empty) ∧
          (e = false → ∃ σ ρ, PrincipalUnifier q.1 p σ ρ ∧
            rayInjectiveExecution hMGU cl = outputEntry (Term.subst σ q.2))) ∧
      (¬ MatchesAt l p j → OnStars cl (cond e [2 * j, 3] [2 * j]) (cond e 1 0) ∧
        ∀ hMGU : HMGU, rayInjectiveExecution hMGU cl = cond e (guardEntry q.1) (starEntry q)) := by
  have hL := linkedRefs_union_iff (e := e) hA (plain_of h) plainP
  have hqm : q ∈ l := List.mem_of_getElem? hq
  have hjn : j < l.length := (List.getElem?_eq_some_iff.mp hq).1
  have pq1 := (plain_of h q hqm).1
  have pq2 := (plain_of h q hqm).2
  have hx0 : ((caseStars l).disjointUnion (inputTest p e)).rayRef (2 * j) 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) q.1) :=
    (rayRef_union_even _ _).trans (rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩)
  have hx1 : ((caseStars l).disjointUnion (inputTest p e)).rayRef (2 * j) 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) q.2) :=
    (rayRef_union_even _ _).trans (rayRef_caseStars.mpr ⟨q, hq, .inr ⟨rfl, rfl⟩⟩)
  by_cases hm : MatchesAt l p j
  · have hu : LocalisedStellar.Unifiable q.1 p := by
      obtain ⟨q', hq', hu⟩ := hm
      rw [hq] at hq'
      cases hq'
      exact hu
    cases e with
    | false =>
        have hfree : ∀ b, ¬ ((caseStars l).disjointUnion (inputTest p false)).LinkedRefs Asel
            (2 * j, 1) b := fun b hb => absurd ((census_link_output hL hjn b).mp hb).1 (by decide)
        have hrays : ∀ k r x, ((caseStars l).disjointUnion (inputTest p false)).rayRef k r =
            some x → (k = 2 * j → r = 0 ∨ r = 1) ∧ (k = 1 → r = 0) :=
          fun k r x hx => ⟨fun hk => (census_rays hx).1 (by omega), (census_rays hx).2.1⟩
        obtain ⟨cl, hOn, hE, huniq⟩ := exists_legClassAt (i := 2 * j) (j := 1) (qL := 0) (qF := 1)
          (by omega) (by decide) ((census_link_guard hL hm _).mpr rfl) hfree hrays (bL := true)
          pq1 plainP hx0 rayRef_union_point hx1 hu
        refine ⟨cl, fun d ⟨u, hu'⟩ => ?_,
          fun _ => ⟨hOn, fun hMGU => ⟨fun he => absurd he (by decide), fun _ => hE hMGU⟩⟩,
          fun hn => absurd hm hn⟩
        obtain ⟨a, w, r, hla, ha⟩ := exists_edgeAt (onRaw_sealed d) u (p := 0) (b := (1, 0))
          (by rw [hu']; exact (census_link_guard hL hm _).mpr rfl)
        rw [hu'] at hla
        obtain ⟨hw, rfl⟩ := Prod.mk.inj ((census_link_guard hL hm _).mp hla)
        exact huniq d u w a hu' hw ha
    | true =>
        have hrays : ∀ k r x, ((caseStars l).disjointUnion (inputTest p true)).rayRef k r =
            some x → (k = 2 * j → r = 0 ∨ r = 1) ∧ (k = 1 → r = 0) ∧ (k = 3 → r = 0) :=
          fun k r x hx => ⟨fun hk => (census_rays hx).1 (by omega), (census_rays hx).2⟩
        obtain ⟨α, β, hαβ⟩ := hu
        have hsol : ∃ θa θb θc : Nat → Term signature,
            Term.subst θa (Term.underlying (LocalisedStellar.siteRay true (rootSite 0) q.1)) =
              Term.subst θb (Term.underlying (LocalisedStellar.siteRay false (rootSite 0) p)) ∧
            Term.subst θa (Term.underlying (LocalisedStellar.siteRay false (rootSite 1) q.2)) =
              Term.subst θc (Term.underlying (LocalisedStellar.siteRay true (rootSite 1) X)) := by
          refine ⟨α, β, fun _ => Term.subst α q.2, ?_, ?_⟩
          · rw [underlying_siteRay _ _ pq1, underlying_siteRay _ _ plainP]
            show Term.app _ (fun _ => Term.subst α q.1) = Term.app _ (fun _ => Term.subst β p)
            rw [hαβ]
          · rw [underlying_siteRay _ _ pq2, underlying_siteRay _ _ plainTerm_X]
            rfl
        obtain ⟨cl, hOn, hE, huniq⟩ := exists_forkClassAt (a := 2 * j) (b := 1) (c := 3)
          (by omega) (by omega) (by decide) (census_link_guard hL hm)
          (fun y => (census_link_output hL hjn y).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩) hrays
          hx0 hx1 rayRef_union_point rayRef_union_consumer hsol
        exact ⟨cl, huniq, fun _ => ⟨hOn, fun hMGU => ⟨fun _ => hE hMGU, fun he => absurd he
          (by decide)⟩⟩, fun hn => absurd hm hn⟩
  · cases e with
    | false =>
        have hocc : (((caseStars l).disjointUnion (inputTest p false)) (2 * j)).isSome := by
          rw [RawConstellation.disjointUnion_even]
          exact occurs_caseStars.mpr hjn
        obtain ⟨cl, hOn, hE, huniq⟩ :=
          exists_isolatedClass (A := Asel) ⟨2 * j, hocc⟩ (census_isolated hL hm)
        have hstar : ((caseStars l).disjointUnion (inputTest p false)).starAt ⟨2 * j, hocc⟩ =
            groundStar q.1 q.2 :=
          Option.get_of_eq_some _ ((RawConstellation.disjointUnion_even _ _ _).trans
            (caseStars_eq_some.mpr ⟨q, hq, rfl⟩))
        refine ⟨cl, huniq, fun hm' => absurd hm' hm, fun _ => ⟨hOn, fun hMGU => ?_⟩⟩
        rw [hE hMGU, hstar]
        rfl
    | true =>
        have hrays : ∀ k r x, ((caseStars l).disjointUnion (inputTest p true)).rayRef k r =
            some x → (k = 2 * j → r = 1 ∨ r = 0) ∧ (k = 3 → r = 0) :=
          fun k r x hx => ⟨fun hk => ((census_rays hx).1 (by omega)).symm, (census_rays hx).2.2⟩
        obtain ⟨cl, hOn, hE, huniq⟩ := exists_boundLegClass (i := 2 * j) (j := 3) (qL := 1)
          (qF := 0) (by omega) (by decide)
          (fun y => (census_link_output hL hjn y).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)
          (census_not_link_guard hL hm) hrays (b := false) pq2 hx1 rayRef_union_consumer hx0
        exact ⟨cl, huniq, fun hm' => absurd hm' hm, fun _ => ⟨hOn, fun hMGU => hE hMGU⟩⟩

/-- **The classes of a presentation's union with a typed point's test** (a private helper): one
class per star, distinct, and no other, with the shapes and entries of `varCensus_starClass`; a
class with a vertex at the point or at the consumer has one at a star, their rays being linked to
stars only, and the point is matched (`exists_matchesAt`). -/
private theorem varCensus_classes (hf : InFragment A B l) {Δ : SortCtx genSignature}
    (hp : InT genSignature Δ A p) (hA : MatchesBoth Asel) :
    ∃ cls : Fin l.length → Classes Asel (caseStars l) (inputTest p e),
      (∀ d, ∃ k, d = cls k) ∧ (∀ k k', cls k = cls k' → k = k') ∧
      ∀ (k : Fin l.length) (q : Term signature × Term signature), l[(k : Nat)]? = some q →
        (MatchesAt l p k →
          OnStars (cls k) (cond e [2 * (k : Nat), 1, 3] [2 * (k : Nat), 1]) (cond e 2 1) ∧
          ∀ hMGU : HMGU,
            (e = true → rayInjectiveExecution hMGU (cls k) = UnorderedAlphaStar.empty) ∧
            (e = false → ∃ σ ρ, PrincipalUnifier q.1 p σ ρ ∧
              rayInjectiveExecution hMGU (cls k) = outputEntry (Term.subst σ q.2))) ∧
        (¬ MatchesAt l p k →
          OnStars (cls k) (cond e [2 * (k : Nat), 3] [2 * (k : Nat)]) (cond e 1 0) ∧
          ∀ hMGU : HMGU, rayInjectiveExecution hMGU (cls k) =
            cond e (guardEntry q.1) (starEntry q)) := by
  have h := caseConditions_of_inFragment hf
  have plainP : PlainTerm p := InTWith.plainTerm hp
  have hspec := fun k : Fin l.length =>
    varCensus_starClass (e := e) h plainP hA (List.getElem?_eq_getElem k.isLt)
  let cls := fun k => Classical.choose (hspec k)
  have hcls : ∀ k, _ := fun k => Classical.choose_spec (hspec k)
  have hL := linkedRefs_union_iff (e := e) hA (plain_of h) plainP
  have hsym : ∀ {a b}, ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel a b →
      ((caseStars l).disjointUnion (inputTest p e)).LinkedRefs Asel b a :=
    fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
  -- the stars of a class's representative
  have hshape : ∀ k : Fin l.length, ∃ L m, OnStars (cls k) L m ∧ 2 * (k : Nat) ∈ L ∧
      ∀ a ∈ L, a = 2 * (k : Nat) ∨ a = 1 ∨ a = 3 := fun k => by
    by_cases hm : MatchesAt l p k
    · refine ⟨_, _, ((hcls k).2.1 hm).1, ?_, ?_⟩ <;> cases e <;> simp
    · refine ⟨_, _, ((hcls k).2.2 hm).1, ?_, ?_⟩ <;> cases e <;> simp
  refine ⟨cls, fun d => ?_, fun k k' hkk => ?_, fun k q hq => ?_⟩
  · have hsat := onRaw_sealed d
    let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    have hat : ∀ j (hj : j < l.length) u, d.onRaw.presentation.map.vertex u = 2 * j →
        ∃ k, d = cls k := fun j hj u hu => ⟨⟨j, hj⟩, (hcls ⟨j, hj⟩).1 d ⟨u, hu⟩⟩
    rcases occurs_union (d.onRaw.presentation.map.vertexDefined v₀) with ⟨h1, h2⟩ | h1 | ⟨he, h1⟩
    · exact hat _ h2 v₀ (by omega)
    · obtain ⟨k₀, hk₀⟩ := exists_matchesAt hf hp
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

end VarCensus

end ContextualSufficiencyFullTable

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFullTable

/-- **Every typed point with `∅` or `ε` is a test of the sequent, proved** (generated; ledger
G0.roles, given S0.*; the statement `varPointTestAdmissible`): by `arrowSequentTests`, the point
`[−i(p)]`, `p ∈ T_A`, being a member of `⟦A⟧` (`typeMembers_holds`: a point of `T_A` in the
universe, `universeOne_point`), `∅` a co-point of every type (#561's `coPoints_empty`) and `ε` one
too (`discardStar_coPoints`). Choice: through `typeMembers_holds`. -/
theorem varPointTestAdmissible_holds : varPointTestAdmissible := by
  rintro A B _ ⟨Δ, p, e, hp, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) p, coPointAt e, (typeMembers_holds A (rootSite 0) _).mpr
      ⟨universeOne_point hp, Δ, p, hp, LocalisedStellar.ErasedEquivalent.refl _⟩, ?_, rfl⟩
  cases e with
  | false => exact coPoints_empty B
  | true => exact discardStar_coPoints (sortInhabited_gen B)

/-- **The census at the typed points, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `varPointCensus`): some star matches the point (`exists_matchesAt`); the links are #564's
(`linkedRefs_union_iff`), for any plain point; each star's class is #564's, alone, a leg to the
consumer or a fork (`exists_isolatedClass`, `exists_boundLegClass`, `exists_forkClassAt`), but for a
matched star against `∅`, whose leg to the point is #570's `exists_legClassAt`, its entry the output
instantiated by a principal unifier of the guard and `p`; every class has a vertex at a star of the
arrow (`exists_edgeAt`), and the labels tell the classes apart. Choice: through the class
carrier. -/
theorem varPointCensus_holds : varPointCensus := by
  intro A B l hf Δ p hp e
  refine ⟨exists_matchesAt hf hp, fun Asel hA => ?_⟩
  obtain ⟨cls, hsurj, hinj, hspec⟩ := varCensus_classes (e := e) hf hp hA
  exact ⟨linkedRefs_union_iff hA (plain_of (caseConditions_of_inFragment hf))
    (InTWith.plainTerm hp), cls, hsurj, hinj, hspec⟩

end ContextualSufficiencyFull

/-! ## The table over the split tests or the typed points -/

namespace ContextualSufficiencyFullTable

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull

section Table

variable {A B : CaseSort genSignature.Base} {l l' : Cases} {Asel : Bool → Nat → Prop}

/-- A bijection from an index onto the classes (a private helper; #564's `starsBijection` and
#570's `indexBijection`, private there). -/
private noncomputable def indexBijection {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- **At a typed point, the classes are in bijection with the stars** (support; ledger S0.exec):
`varPointCensus_holds`. Choice: through the class carrier and the bijection. -/
theorem varPoint_starsBijection (hf : InFragment A B l) {Δ : SortCtx genSignature}
    {p : Term signature} (hp : InT genSignature Δ A p) (hA : MatchesBoth Asel) (e : Bool) :
    Nonempty (IndexBijection (Fin l.length) (Classes Asel (caseStars l) (inputTest p e))) := by
  obtain ⟨-, cls, hs, hi, -⟩ := (varPointCensus_holds A B l hf Δ p hp e).2 Asel hA
  exact ⟨indexBijection cls hs hi⟩

/-- Classes in bijection agree in `⊥1` counting classes (a private helper). -/
private theorem agreeOneClasses_of_agreeMultiplicity {Φ Ψ X : RawConstellation signature}
    (h : AgreeMultiplicity Asel Φ Ψ X) : AgreeOneClasses Asel Φ Ψ X := by
  obtain ⟨f⟩ := h
  have key : ∀ {α β : Type} (f : IndexBijection α β), (∃ a : α, ∀ a', a' = a) →
      ∃ b : β, ∀ b', b' = b :=
    fun f ⟨a, ha⟩ => ⟨f.forward a, fun b' => by rw [← f.rightInv b', ha (f.backward b')]⟩
  exact ⟨key f, key f.symm⟩

/-- The indices of a split test's classes lie in one list (a private helper): the legs' stars and
consumers are below the arrow's length and the split's, and the lone consumers below the split's;
which pairs are legs is decided classically. -/
private theorem splitIndex_cover (l : Cases) (c : Term signature) (G : GuardFamily genSignature) :
    ∃ L : List (SplitIndex l c G), ∀ i, i ∈ L := by
  classical
  let legs : List (LegIndex l c G) := (List.range l.length).flatMap fun k =>
    (List.range G.length).filterMap fun s =>
      if h : ¬ MatchesAt l c k ∧ OutputMeets l G k s then some ⟨(k, s), h⟩ else none
  let lones : List (LoneIndex l G) := (List.range G.length).filterMap fun s =>
    if h : s < G.length ∧ ∀ k, ¬ OutputMeets l G k s then some ⟨s, h⟩ else none
  refine ⟨none :: (legs.map (some ∘ Sum.inl) ++ lones.map (some ∘ Sum.inr)), ?_⟩
  rintro (_ | (⟨⟨k, s⟩, hq⟩ | ⟨s, hs⟩))
  · exact List.mem_cons_self
  · obtain ⟨p, g, hk, hg, -⟩ := hq.2
    have hk' : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
    have hs' : s < G.length := (List.getElem?_eq_some_iff.mp hg).1
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨⟨(k, s), hq⟩, List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk', ?_⟩, rfl⟩))
    exact List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs', dite_eq_left hq⟩
  · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨⟨s, hs⟩, ?_, rfl⟩))
    exact List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs.1, dite_eq_left hs⟩

/-- A star of positive size is not `[]` (a private helper). -/
private theorem ne_empty_of_size_pos {s : UnorderedAlphaStar signature} (h : 0 < s.size) :
    s ≠ UnorderedAlphaStar.empty := fun he => by
  rw [he] at h
  exact absurd h (Nat.lt_irrefl 0)

/-- **A star matches a typed point exactly when its block meets the point's instances** (support;
ledger S0.exec): two terms of `T_A` that unify share a closed sorted instance
(`exists_commonInstance`), a value of the guard's block; conversely the guard's matcher of a value
and the point's instantiation to it unify them. Choice: through `caseConditions_of_inFragment`. -/
theorem matchesAt_iff_meets (hf : InFragment A B l) {Δ : SortCtx genSignature}
    {p : Term signature} (hp : InT genSignature Δ A p) {k : Nat}
    {q : Term signature × Term signature} (hq : l[k]? = some q) :
    MatchesAt l p k ↔ ∃ v, blockOf A q.1 v ∧ InstanceSet genSignature Δ p v := by
  constructor
  · rintro ⟨q', hq', hu⟩
    rw [hq] at hq'
    obtain rfl := Option.some.inj hq'
    obtain ⟨Γ, hg, -⟩ := (caseConditions_of_inFragment hf).typed q (List.mem_of_getElem? hq)
    obtain ⟨v, hv, ⟨θ, -, hθ⟩, hpv⟩ := exists_commonInstance hg hp hu
    exact ⟨v, ⟨hv, θ, Term.var, by rw [Term.subst_var]; exact hθ⟩, hpv⟩
  · rintro ⟨v, ⟨hv, α, β, hαβ⟩, θ, -, hθ⟩
    refine ⟨q, hq, α, θ, ?_⟩
    rw [hαβ, Term.subst_of_ground (ground_of_isValue hv), hθ]

/-- Every star matches a typed point exactly when every block meets its instances (a private
helper). -/
private theorem allMatch_iff_meets (hf : InFragment A B l) {Δ : SortCtx genSignature}
    {p : Term signature} (hp : InT genSignature Δ A p) :
    (∀ k, k < l.length → MatchesAt l p k) ↔
      ∀ β, guardPartition A l β → ∃ v, β v ∧ InstanceSet genSignature Δ p v := by
  constructor
  · rintro h β ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
    exact (matchesAt_iff_meets hf hp hk).mp (h k (List.getElem?_eq_some_iff.mp hk).1)
  · intro h k hk
    exact (matchesAt_iff_meets hf hp (List.getElem?_eq_getElem hk)).mpr
      (h _ ⟨_, List.getElem_mem hk, rfl⟩)

/-- **`⊥R` at a typed point** (support; ledger S0.exec): every ray is coloured, so the roots are
`[]` (`roots_eq_empty`). A class's entry is `[]` exactly when its star matches and the co-point is
`ε` (`varPointCensus_holds`), the other entries having rays. So `⊥R` on sets of entries holds
exactly against `ε` when every star matches, and counting classes exactly against `ε` at one star,
some star matching. Choice: through the class carrier. -/
theorem varPointRoots_iff (hf : InFragment A B l) {Δ : SortCtx genSignature} {p : Term signature}
    (hp : InT genSignature Δ A p) (hA : MatchesBoth Asel) (e : Bool) (hMGU : HMGU) :
    (OrthogonalRoots hMGU Asel (caseStars l) (inputTest p e) ↔
      e = true ∧ ∀ k, k < l.length → MatchesAt l p k) ∧
    (OrthogonalRootsClasses hMGU Asel (caseStars l) (inputTest p e) ↔
      e = true ∧ l.length = 1) := by
  obtain ⟨⟨k₀, hk₀⟩, hcen⟩ := varPointCensus_holds A B l hf Δ p hp e
  obtain ⟨-, cls, hsurj, hinj, hspec⟩ := hcen Asel hA
  have hroots : ∀ N, ((caseStars l).disjointUnion (inputTest p e)).roots N =
      UnorderedAlphaStar.empty := roots_eq_empty fun _ _ _ h => hasColour_union h
  have hk₀n : k₀ < l.length := by
    obtain ⟨q, hq, -⟩ := hk₀
    exact (List.getElem?_eq_some_iff.mp hq).1
  -- a class's entry is `[]` exactly when its star matches and the co-point is `ε`
  have hclass : ∀ k : Fin l.length,
      rayInjectiveExecution hMGU (cls k) = UnorderedAlphaStar.empty ↔
        e = true ∧ MatchesAt l p k := by
    intro k
    have hs := hspec k _ (List.getElem?_eq_getElem k.isLt)
    by_cases hm : MatchesAt l p k
    · cases e with
      | true => exact ⟨fun _ => ⟨rfl, hm⟩, fun _ => ((hs.1 hm).2 hMGU).1 rfl⟩
      | false =>
          obtain ⟨σ, -, -, hE⟩ := ((hs.1 hm).2 hMGU).2 rfl
          exact ⟨fun h => absurd (hE.symm.trans h) (ne_empty_of_size_pos Nat.zero_lt_one),
            fun h => absurd h.1 (by decide)⟩
    · rw [(hs.2 hm).2 hMGU]
      refine ⟨fun h => ?_, fun h => absurd h.2 hm⟩
      cases e
      · exact absurd h (ne_empty_of_size_pos (show 0 < 2 by decide))
      · exact absurd h (ne_empty_of_size_pos Nat.zero_lt_one)
  have hR : OrthogonalRoots hMGU Asel (caseStars l) (inputTest p e) ↔
      e = true ∧ ∀ k, k < l.length → MatchesAt l p k := by
    constructor
    · rintro ⟨N, -, hN⟩
      have hall : ∀ k : Fin l.length, e = true ∧ MatchesAt l p k := fun k =>
        (hclass k).mp (((hN _).mp ⟨cls k, rfl⟩).trans (hroots N))
      exact ⟨(hall ⟨k₀, hk₀n⟩).1, fun k hk => (hall ⟨k, hk⟩).2⟩
    · rintro ⟨he, hall⟩
      refine ⟨_, supportBelow_union, fun s => ?_⟩
      rw [hroots]
      constructor
      · rintro ⟨d, rfl⟩
        obtain ⟨k, rfl⟩ := hsurj d
        exact (hclass k).mpr ⟨he, hall k k.isLt⟩
      · rintro rfl
        exact ⟨cls ⟨k₀, hk₀n⟩, (hclass _).mpr ⟨he, hk₀⟩⟩
  refine ⟨hR, ⟨fun h => ⟨(hR.mp (OrthogonalRootsClasses.orthogonalRoots hMGU Asel h)).1, ?_⟩,
    fun ⟨he, h1⟩ => ?_⟩⟩
  · obtain ⟨-, -, d, hd, -⟩ := h
    have hpos : 0 < l.length := List.length_pos_iff.mpr (caseConditions_of_inFragment hf).nonempty
    rcases Nat.lt_or_ge 1 l.length with h2 | h2
    · exact absurd (congrArg Fin.val (hinj ⟨0, hpos⟩ ⟨1, h2⟩ ((hd _).trans (hd _).symm)))
        Nat.zero_ne_one
    · omega
  · have hk₀0 : k₀ = 0 := by omega
    subst hk₀0
    refine ⟨_, supportBelow_union, cls ⟨0, by omega⟩, fun d => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hsurj d
      exact congrArg cls (Fin.ext (by have := k.isLt; omega))
    · rw [hroots]
      exact (hclass _).mpr ⟨he, hk₀⟩

/-- **`⊥R` at a split test** (support; ledger S0.exec): every ray is coloured, so the roots are `[]`
(`roots_eq_empty`). By `splitCensus_holds`, the matched fork's entry is `[]` and a leg's and a lone
consumer's have one ray each. So `⊥R` holds, in both readings, exactly when the index has only the
matched class. Choice: through the class carrier. -/
theorem splitRoots_iff (hf : InFragment A B l) {c : Term signature}
    (hc : IsValue genSignature A c) {G : GuardFamily genSignature} (hG : IsSplit B G)
    (hA : MatchesBoth Asel) (hMGU : HMGU) :
    (OrthogonalRoots hMGU Asel (caseStars l) (splitTest c G) ↔
      ∀ i : SplitIndex l c G, i = none) ∧
    (OrthogonalRootsClasses hMGU Asel (caseStars l) (splitTest c G) ↔
      ∀ i : SplitIndex l c G, i = none) := by
  obtain ⟨⟨k₀, s₀, hpair, -⟩, hcen⟩ := splitCensus_holds A B l hf c G hc hG
  obtain ⟨-, cls, hsurj, -, hfork, hleg, hlone⟩ := hcen Asel hA
  have hroots : ∀ N, ((caseStars l).disjointUnion (splitTest c G)).roots N =
      UnorderedAlphaStar.empty := roots_eq_empty fun _ _ _ h => hasColour_splitUnion h
  have hsb : ((caseStars l).disjointUnion (splitTest c G)).SupportBelow
      (2 * l.length + 8 * G.length + 4) := fun k hk => by
    rcases occurs_splitUnion hk with ⟨h1, h2⟩ | rfl | ⟨s, hs, rfl⟩ <;> omega
  have hF : rayInjectiveExecution hMGU (cls none) = UnorderedAlphaStar.empty :=
    (hfork k₀ s₀ hpair).2 hMGU
  -- a class's entry is `[]` exactly at the matched fork
  have hclass : ∀ i, rayInjectiveExecution hMGU (cls i) = UnorderedAlphaStar.empty ↔ i = none := by
    rintro (_ | (q | s))
    · exact ⟨fun _ => rfl, fun _ => hF⟩
    · obtain ⟨_p, _h, _σ, _ρ, _, _, _, hE⟩ := (hleg q).2 hMGU
      exact ⟨fun he => absurd (hE.symm.trans he) (ne_empty_of_size_pos Nat.zero_lt_one),
        fun h => nomatch h⟩
    · obtain ⟨_h, _, hE⟩ := (hlone s).2 hMGU
      exact ⟨fun he => absurd (hE.symm.trans he) (ne_empty_of_size_pos Nat.zero_lt_one),
        fun h => nomatch h⟩
  have hR : OrthogonalRoots hMGU Asel (caseStars l) (splitTest c G) ↔
      ∀ i : SplitIndex l c G, i = none := by
    constructor
    · rintro ⟨N, -, hN⟩ i
      exact (hclass i).mp (((hN _).mp ⟨cls i, rfl⟩).trans (hroots N))
    · intro hall
      refine ⟨_, hsb, fun s => ?_⟩
      rw [hroots]
      constructor
      · rintro ⟨d, rfl⟩
        obtain ⟨i, rfl⟩ := hsurj d
        exact (hclass i).mpr (hall i)
      · rintro rfl
        exact ⟨cls none, hF⟩
  refine ⟨hR, fun h => hR.mp (OrthogonalRootsClasses.orthogonalRoots hMGU Asel h), fun hall => ?_⟩
  refine ⟨_, hsb, cls none, fun d => ?_, by rw [hroots]; exact hF⟩
  obtain ⟨i, rfl⟩ := hsurj d
  exact congrArg cls (hall i)

/-- **One sharing gives an equivalence of presentations** (support; ledger S0.interface): two arrows
of the fragment with the same stars up to renaming have a bijection of their stars, each star a
variant of its image, two stars of one arrow never being variants, their guards being
non-unifiable (`starEntry_eq_iff`, `unifiable_rename`). So their constellations are equivalent
presentations, the library's identity of constellations: the sharing is the constellation up to
that identity, not a compression of it. Choice: the bijection and the variant maps are chosen. -/
theorem presentationEquivalent_of_sharing (hf : InFragment A B l) (hf' : InFragment A B l')
    (h : sharing l = sharing l') : (caseStars l).PresentationEquivalent (caseStars l') := by
  have across : ∀ {l l' : Cases}, sharing l = sharing l' → ∀ j : Fin l.length,
      ∃ j' : Fin l'.length, starEntry l[(j : Nat)] = starEntry l'[(j' : Nat)] := by
    intro l l' h j
    have hmem : sharing l' (starEntry l[(j : Nat)]) := by
      rw [← h]
      exact ⟨l[(j : Nat)], List.getElem_mem j.isLt, rfl⟩
    obtain ⟨p', hp', he⟩ := hmem
    obtain ⟨j', hj'lt, rfl⟩ := List.mem_iff_getElem.mp hp'
    exact ⟨⟨j', hj'lt⟩, he⟩
  have inj : ∀ {l : Cases}, InFragment A B l → ∀ j₁ j₂ : Fin l.length,
      starEntry l[(j₁ : Nat)] = starEntry l[(j₂ : Nat)] → j₁ = j₂ := by
    intro l hf j₁ j₂ he
    obtain ⟨ρ, h1, -⟩ := starEntry_eq_iff.mp he
    refine Classical.byContradiction fun hne => ?_
    have hu := unifiable_rename ρ.forward (l[(j₁ : Nat)]).1
    rw [h1] at hu
    exact (caseConditions_of_inFragment hf).disjoint j₁ j₂ _ _ (List.getElem?_eq_getElem j₁.isLt)
      (List.getElem?_eq_getElem j₂.isLt) (fun h => hne (Fin.ext h)) hu
  let fwd := fun j => Classical.choose (across h j)
  let bwd := fun j' => Classical.choose (across h.symm j')
  have hfwd : ∀ j : Fin l.length, starEntry l[(j : Nat)] = starEntry l'[(fwd j : Nat)] :=
    fun j => Classical.choose_spec (across h j)
  have hbwd : ∀ j' : Fin l'.length, starEntry l'[(j' : Nat)] = starEntry l[(bwd j' : Nat)] :=
    fun j' => Classical.choose_spec (across h.symm j')
  let π : IndexBijection (Fin l.length) (Fin l'.length) :=
    ⟨fwd, bwd, fun j => inj hf _ _ ((hbwd (fwd j)).symm.trans (hfwd j).symm),
      fun j' => inj hf' _ _ ((hfwd (bwd j')).symm.trans (hbwd j').symm)⟩
  let occ : IndexBijection (caseStars l).Occurrence (caseStars l').Occurrence :=
    { forward := fun i => ⟨(π.forward ⟨i.val, occurs_caseStars.mp i.property⟩ : Nat),
        occurs_caseStars.mpr (π.forward _).isLt⟩
      backward := fun i => ⟨(π.backward ⟨i.val, occurs_caseStars.mp i.property⟩ : Nat),
        occurs_caseStars.mpr (π.backward _).isLt⟩
      leftInv := fun i => Subtype.ext (by simp [π.leftInv])
      rightInv := fun i => Subtype.ext (by simp [π.rightInv]) }
  have hstar : ∀ i, Nonempty (((caseStars l).starAt i).VariantMap
      ((caseStars l').starAt (occ.forward i))) := by
    intro i
    have hk : i.val < l.length := occurs_caseStars.mp i.property
    have hk' : (occ.forward i).val < l'.length := occurs_caseStars.mp (occ.forward i).property
    have e1 : (caseStars l).starAt i = groundStar (l[i.val]).1 (l[i.val]).2 :=
      Option.get_of_eq_some _ (caseStars_eq_some.mpr ⟨_, List.getElem?_eq_getElem hk, rfl⟩)
    have e2 : (caseStars l').starAt (occ.forward i) =
        groundStar (l'[(occ.forward i).val]).1 (l'[(occ.forward i).val]).2 :=
      Option.get_of_eq_some _ (caseStars_eq_some.mpr ⟨_, List.getElem?_eq_getElem hk', rfl⟩)
    rw [e1, e2]
    obtain ⟨r, ρ, m⟩ := Quotient.exact (hfwd ⟨i.val, hk⟩)
    exact ⟨⟨r, ρ, m⟩⟩
  exact ⟨⟨occ, fun i => Classical.choice (hstar i)⟩⟩

end Table

end ContextualSufficiencyFullTable

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFullTable

/-- **Class multiplicity and `⊥1` counting classes over the split tests or the typed points: the
guarded partition, proved** (generated; ledger G1.eqc, given S0.*; the statement
`splitOrVarPointMultiplicity`): at a split test, #570's `splitMultiplicityStated_holds`, the split
tests being closed points with a co-point; at a typed point the classes are in bijection with the
stars (`varPoint_starsBijection`), and one guard partition gives a bijection of the stars
(`exists_blockBijection`). Classes in bijection agree in `⊥1` counting classes. Choice: through the
class carrier and the bijections. -/
theorem splitOrVarPointMultiplicity_holds : splitOrVarPointMultiplicity := by
  intro A B Asel hA
  have hmult : FragmentContract A B (guardedPartition A B) (SplitOrVarPointTestClass A B)
      (AgreeMultiplicity Asel) := by
    intro l l' hf hf' hI X hX
    rcases hX with hS | ⟨Δ, p, e, hp, rfl⟩
    · exact (splitMultiplicityStated_holds A B Asel hA).1 l l' hf hf' hI X (.inr hS)
    · obtain ⟨π, -⟩ := exists_blockBijection hf hf' (congrArg Prod.snd hI)
      obtain ⟨f⟩ := varPoint_starsBijection hf hp hA e
      obtain ⟨f'⟩ := varPoint_starsBijection hf' hp hA e
      exact ⟨(f.symm.trans π).trans f'⟩
  exact ⟨hmult, fun l l' hf hf' hI X hX =>
    agreeOneClasses_of_agreeMultiplicity (hmult l l' hf hf' hI X hX)⟩

/-- **`⊥fin` over the split tests or the typed points, proved** (generated; ledger G1.eqc, given
S0.*; the statement `splitOrVarPointFin`): the classes are the images of an index that lies in one
list, the stars at a typed point (`varPointCensus_holds`), `SplitIndex` at a split test
(`splitCensus_holds`), whose legs and lone consumers are below the stars and the consumers. Choice:
through the class carrier. -/
theorem splitOrVarPointFin_holds : splitOrVarPointFin := by
  intro A B Asel hA l hf X hX
  rcases hX with ⟨c, G, hc, hG, rfl⟩ | ⟨Δ, p, e, hp, rfl⟩
  · obtain ⟨-, cls, hs, -, -⟩ := (splitCensus_holds A B l hf c G hc hG).2 Asel hA
    obtain ⟨L, hL⟩ := splitIndex_cover l c G
    exact ⟨L.map cls, fun d => let ⟨i, hi⟩ := hs d; hi ▸ List.mem_map_of_mem (hL i)⟩
  · obtain ⟨-, cls, hs, -, -⟩ := (varPointCensus_holds A B l hf Δ p hp e).2 Asel hA
    exact ⟨List.ofFn cls, fun d => let ⟨k, hk⟩ := hs d; List.mem_ofFn.mpr ⟨k, hk.symm⟩⟩

/-- **`⊥R` in both readings over the split tests or the typed points: the guarded partition,
proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement `splitOrVarPointRoots`):
one guarded partition gives a bijection of the stars keeping their blocks
(`exists_blockBijection`). At a split test, `⊥R` in both readings is the index's having only the
matched class (`splitRoots_iff`), which a bijection of the indices keeps (`splitIndex_nonempty`).
At a typed point, it is the co-point's being `ε` with every star matching, on sets of entries, or
with one star, counting classes (`varPointRoots_iff`); a star matches exactly when its block meets
the point's instances (`matchesAt_iff_meets`), which the guard partition decides, and the stars'
bijection keeps their number. Choice: through the class carrier and the bijections. -/
theorem splitOrVarPointRoots_holds : splitOrVarPointRoots := by
  intro A B Asel hA hMGU
  have hnone : ∀ {α β : Type} (f : IndexBijection (Option α) (Option β)),
      (∀ i : Option α, i = none) → ∀ j : Option β, j = none := by
    intro α β f h j
    calc j = f.forward (f.backward j) := (f.rightInv j).symm
      _ = f.forward (f.backward none) := by rw [h (f.backward j), h (f.backward none)]
      _ = none := f.rightInv none
  have key : ∀ l l', InFragment A B l → InFragment A B l' →
      guardedPartition A B l = guardedPartition A B l' → ∀ X, SplitOrVarPointTestClass A B X →
        AgreeRoots hMGU Asel (caseStars l) (caseStars l') X ∧
          AgreeRootsClasses hMGU Asel (caseStars l) (caseStars l') X := by
    intro l l' hf hf' hI X hX
    have hfun : functionOf A B l = functionOf A B l' := congrArg Prod.fst hI
    have hP : guardPartition A l = guardPartition A l' := congrArg Prod.snd hI
    obtain ⟨π, hπ⟩ := exists_blockBijection hf hf' hP
    rcases hX with ⟨c, G, hc, hG, rfl⟩ | ⟨Δ, p, e, hp, rfl⟩
    · obtain ⟨f⟩ := splitIndex_nonempty hf hf' hfun π hπ hc hG
      have hiff : (∀ i : SplitIndex l c G, i = none) ↔ (∀ i : SplitIndex l' c G, i = none) :=
        ⟨hnone f, hnone f.symm⟩
      have R := splitRoots_iff hf hc hG hA hMGU
      have R' := splitRoots_iff hf' hc hG hA hMGU
      exact ⟨R.1.trans (hiff.trans R'.1.symm), R.2.trans (hiff.trans R'.2.symm)⟩
    · have R := varPointRoots_iff hf hp hA e hMGU
      have R' := varPointRoots_iff hf' hp hA e hMGU
      have hall : (∀ k, k < l.length → MatchesAt l p k) ↔
          (∀ k, k < l'.length → MatchesAt l' p k) := by
        rw [allMatch_iff_meets hf hp, allMatch_iff_meets hf' hp, hP]
      have hlen : l.length = l'.length := IndexBijection.eq_of_fin π
      exact ⟨R.1.trans (by rw [hall]; exact R'.1.symm), R.2.trans (by rw [hlen]; exact R'.2.symm)⟩
  exact ⟨fun l l' hf hf' hI X hX => (key l l' hf hf' hI X hX).1,
    fun l l' hf hf' hI X hX => (key l l' hf hf' hI X hX).2⟩

/-- **Entry support and `⊥1` on sets of entries over the split tests or the typed points: the
sharing, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement
`splitOrVarPointEntries`): two arrows with one sharing have equivalent presentations
(`presentationEquivalent_of_sharing`), so do their unions with any test
(`PresentationEquiv.disjointUnion`), and the entries of equivalent presentations are equal
(`rayInjectiveExecutionEntries_presentationEquiv`), and so is `⊥1` on sets of entries. The proof
reads no census: the sharing is the constellation up to the library's identity, so it meets the
contract at every test, the class's included, and compresses nothing. Choice: through the
equivalence and the entries. -/
theorem splitOrVarPointEntries_holds : splitOrVarPointEntries := by
  intro A B Asel hA hMGU
  have key : ∀ l l', InFragment A B l → InFragment A B l' → sharing l = sharing l' →
      ∀ X : RawConstellation signature,
        rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion X) Asel =
          rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion X) Asel := by
    intro l l' hf hf' hs X
    obtain ⟨e⟩ := presentationEquivalent_of_sharing hf hf' hs
    exact rayInjectiveExecutionEntries_presentationEquiv hMGU
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl X))
  refine ⟨fun l l' hf hf' hs X _ s => by rw [key l l' hf hf' hs X], fun l l' hf hf' hs X _ => ?_⟩
  unfold AgreeOne OrthogonalOne
  rw [key l l' hf hf' hs X]

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
