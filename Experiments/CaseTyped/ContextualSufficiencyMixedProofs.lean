import Experiments.CaseTyped.ContextualSufficiencyMixed
import Experiments.CaseTyped.ContextualSufficiencyFullTable

/-!
# R_c⁺: positive B1.5 at the typed points against splits, the mixed class, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the general statements of
`CaseTyped.ContextualSufficiencyMixed`, after the retrospective review of #571 (review 7409005871),
next work item 1. No statement of `CaseTyped.ContextualSufficiencyMixed`, or of any other module,
is changed here, and every declaration is in the namespace `ContextualSufficiencyMixed`. **Status:
the eight general statements are proved, as stated, and none was found false: of item 1, the mixed
tests' admissibility, the class's containing the split tests and the typed points against `ε`, and
the pole's constancy; of item 2, the joint forks' semantic index and the joint forks at a closed
point; of item 3, the census at the mixed tests; of item 5, class multiplicity at a mixed test and
over the mixed class. The two fixtures of item 4 are proved in
`CaseTyped.ContextualSufficiencyMixedCalibration`.**

**What it proves.**
- *The test class* (`mixedTestAdmissible_holds`, `isSplit_var`, `mixedContains_holds`,
  `mixedPoleConstant_holds`): `[−i(p)]`, `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers_holds`),
  and an exhaustive disjoint split's consumers are a co-point of `B` (G2′'s (⇐),
  `coPoints_of_shape`), so a mixed test is a test of `⊢ A^⊥, B` (`arrowSequentTests_holds`); every
  arrow of the fragment passes it under `P_sh`. A closed value is a term of `T_A` under the empty
  context, and `[(x : B)]` is an exhaustive disjoint split whose consumer is `ε`.
- *Joint forks* (`matchesAt_outputMeets_of_jointFork`, `jointForkSemantic_holds`,
  `jointForkClosed_holds`, `exists_jointFork`): a joint fork gives both links; it exists exactly
  when `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧` is nonempty, by the sorted groundings of its three halves; at a closed
  point the joint forks are #570's matched pair; and every matched star has a joint fork with a
  consumer of an exhaustive split.
- *The census at the mixed tests* (`mixedCensus_holds`): the links are #570's at `p`
  (`linkedRefs_splitUnion_iff`, which holds for any plain point); the classes are a fork for each
  joint pair (#570's `exists_forkClassAtLinks`, whose correctness the joint solution gives), a leg
  for each unmatched star and each consumer its output meets (#570's `exists_legClassAt`) and each
  lone consumer (#564's `exists_isolatedClass`). A class with a matched star has its guard linked
  to a copy of the point and its output to a consumer (`exists_edgeAt`, the class being saturated),
  and its own solution read on the two links (`forget_solves_link`) is a joint solution, the star's
  variables shared by its two rays: so it is a joint pair's fork. A pair that links with no joint
  solution has no class, and a consumer that only such pairs reach is on no class's stars.
- *Class multiplicity* (`mixedMultiplicityAt_holds`, `mixedIndex_nonempty`,
  `mixedMultiplicity_holds`): at a mixed test, a bijection of the classes is one of the indices; one
  guarded partition gives a bijection of the stars keeping their blocks (#570's
  `exists_blockBijection`), which keeps the matched stars (`matchesAt_iff_meets`), the joint forks
  (`jointForkSemantic_holds`) and which consumers each output meets (`outputMeetsSemantic_holds`),
  so a bijection of the indices. So the guarded partition meets B1.5's contract for class
  multiplicity over the mixed class, and so do the guarded incidence and the sharing, which refine
  it (#570's `splitMultiplicityStated_holds`): the count reads the blocks, the function and the
  instances of `p` only.

**Where `HMGU` enters.** Only where an entry is read: the legs' and the lone consumers' entries,
through #570's and #564's lemmas, and the forks' `[]`.

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyMixed`'s, from the review
of #571 (review 7409005871), next work item 1; its source contract is theirs. The facts used: from
#570 (`CaseTyped.ContextualSufficiencyFullProofs`): `testUniverse_familyConsumers`,
`rayKind_splitUnion`, `rayRef_splitUnion_even`, `rayRef_splitUnion_point`,
`rayRef_splitUnion_consumer`, `occurs_splitUnion`, `linkedRefs_splitUnion_iff`,
`exists_legClassAt`, `exists_forkClassAtLinks`, `forget_solves_link`, `exists_outputMeets`,
`outputMeetsSemantic_holds`, `exists_blockBijection` and `splitMultiplicityStated_holds` (ll. 206,
271, 292, 299, 308, 323, 356, 661, 1049, 1120, 1270, 1658, 1736 and 1854); from #571
(`CaseTyped.ContextualSufficiencyFullTable`): `exists_matchesAt` and `matchesAt_iff_meets` (ll. 202
and 594); from #566 (`CaseTyped.ContextualSufficiencyKernels`): `functionOf_of_matched` (l. 512);
from #564 (`CaseTyped.ContextualSufficiencyProofs`): `rayRef_caseStars`,
`caseConditions_of_inFragment` and `exists_isolatedClass` (ll. 182, 432 and 751); from #561
(`CaseTyped.BoundaryTestCensusProofs`): `exists_edgeAt` (l. 541). From the main library:
`rayInjectiveSaturated_iff_not_linkable` (`TranscendentalSyntax.RayInjectiveSaturation`, l. 954),
`RayInjectiveCorrectSaturatedDiagram.onRaw_correct` (`TranscendentalSyntax.ExecutionConstellation`,
l. 184), `SourceDualDescent.subst_subst` (`TranscendentalSyntax.RayDuality`, l. 261),
`Term.subst_of_ground` (`TranscendentalSyntax.TermVariables`, l. 127), `PlainTerm.underlying_eq`
(`TranscendentalSyntax.ObjectiveFragment`, l. 48) and `IndexBijection.sum`
(`TranscendentalSyntax.FusionFinPositions`, l. 124). From R_c⁺: `typeMembers_holds`
(`CaseTyped.InternalCompleteness`, l. 627), `universeOne_point` and `arrowSequentTests_holds`
(`CaseTyped.Roles`, ll. 288 and 707), `familyConsumers_apply` and `coPoints_of_shape`
(`CaseTyped.CoPoints`, ll. 211 and 537), `inT_X` (`CaseTyped.CopyLawExecutions`, l. 583),
`valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546), `ground_of_isValue`,
`SortOracle.subst_sortedGrounding_of_inT`, `SortOracle.closedSorted_sortedGrounding` and
`isValue_subst_of_closedSorted` (`CaseTyped.Grounding`, ll. 561, 1009, 1021 and 1284),
`InTWith.plainTerm`, `isValue_iff_inT_none` and `sortInhabited_gen` (`CaseTyped.Sorts`, ll. 410,
475 and 961); from R00: `arity_site` (`LocalisedStellar.Core`, l. 488), `subst_eq_self_of_ground`
(`LocalisedStellar.TestFrames`, l. 112) and `ErasedEquivalent.refl`
(`LocalisedStellar.ErasureCongruence`, l. 621).

**What is not claimed.** Anything beyond the statements proved, over the fragment of list
presentations and the mixed tests in G2′'s normal form, for selections of both boundary sites'
colours: no test only `~E` to a mixed test, nothing transported through `~E`. The census is not a
combination of #570's and #571's: a fork is read off a joint solution. For class multiplicity over
the mixed class, no kernel and no minimum among the stated maps: only that the guarded partition,
and the maps that refine it, meet the contract. No closure of B1.5 or of C3; nothing about HoTT,
dependent or identity types; nothing at N.

**Choices made here.**
- *The split `[(x : B)]` is stated once* (`isSplit_var`), so that `ε` is a mixed test's co-point.
- *The semantic index is proved through three sorted groundings*, #570's `exists_commonInstance`
  extended to the star's two terms sharing one substitution.
- *The classes are found by saturation and embeddings*, #561's method, as #564, #570 and #571 do:
  the forks and legs are given by their links, and a class with a vertex at a star is that star's,
  by the uniqueness of #570's classes with those links.
- *A class with a matched star is a joint fork by its own solution* (`forget_solves_link`), not by
  building it: the census does not decide which pairs have a joint solution.
- *What creates no class is read off the labels* of the classes, every class being one of the
  index's, with its list of stars.
- *Class multiplicity is transported through the stars' bijection*, as #570's
  `splitIndex_nonempty`, with the forks indexed by the joint pairs and kept by the semantic index.
- *The private helpers copy #570's* (`unifiable_iff_subst`, `underlying_siteRay`, `onRaw_sealed`,
  `labels_of_onStars`, `labels_sub_of_eq`, `plain_of`, `plainG_of`, `splitUnion_consumer_star`,
  `split_rays`, `splitLinks_guard`, `splitLinks_output`, `splitLinks_point`, `splitLinks_consumer`
  and `indexBijection`), private there, and adapt its `split_classes` (`mixed_classes`).

**Choice.** As the axiom probe reports, `Classical.choice` is in eight of the module's fourteen
public declarations: `mixedTestAdmissible_holds` and `mixedPoleConstant_holds`, through
`typeMembers_holds` and `coPoints_of_shape`; `jointForkSemantic_holds`, `exists_jointFork` and
`mixedIndex_nonempty`, through `caseConditions_of_inFragment` and the semantic readings; and
`mixedCensus_holds`, `mixedMultiplicityAt_holds` and `mixedMultiplicity_holds`, through the class
carrier and the bijections. `isSplit_var`, `mixedContains_holds`, `jointForkClosed_holds` and
`matchesAt_outputMeets_of_jointFork` rest on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`mixedTestAdmissible_holds`, `mixedContains_holds` and `mixedPoleConstant_holds` (G0.roles, given
S0.*); `jointForkSemantic_holds` and `jointForkClosed_holds` (G1.eqc, given S0.*);
`mixedCensus_holds` (G1.eqc, given S0.* and L.hMGU); `mixedMultiplicityAt_holds` and
`mixedMultiplicity_holds` (G1.eqc, given S0.*). Support, proved: the split with one variable guard
(S0.sequent); a joint fork's two links, the joint fork of a matched star and the indices' bijection
(S0.exec). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyMixed`, for the statements;
`CaseTyped.ContextualSufficiencyFullTable`, for #571's lemmas, and through it #570's, #566's,
#564's, #561's and #557's, the regime's roles and members and the main library's execution facts.
No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyMixed

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull ContextualSufficiencyFullTable

/-! ## 1. The test class -/

section Tests

/-- **Every mixed test is a test of the sequent, proved** (generated; ledger G0.roles, given S0.*;
the statement `mixedTestAdmissible`): by `arrowSequentTests`, the point `[−i(p)]`, `p ∈ T_A`, being
a member of `⟦A⟧` (`typeMembers_holds`: a point of `T_A` in the universe, `universeOne_point`), and
the consumers of an exhaustive disjoint split a co-point of `B` (G2′'s (⇐), `coPoints_of_shape`,
with #570's `testUniverse_familyConsumers`). Choice: through `typeMembers_holds` and
`coPoints_of_shape`. -/
theorem mixedTestAdmissible_holds : mixedTestAdmissible := by
  rintro A B _ ⟨Δ, p, G, hp, ⟨hne, hws, hdisj, hexh⟩, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) p, familyConsumers (rootSite 1) G, (typeMembers_holds A (rootSite 0) _).mpr
      ⟨universeOne_point hp, Δ, p, hp, LocalisedStellar.ErasedEquivalent.refl _⟩, ?_, rfl⟩
  exact coPoints_of_shape (testUniverse_familyConsumers hws)
    (.inr ⟨G, hne, hws, hdisj, hexh, LocalisedStellar.ErasedEquivalent.refl _⟩)

/-- **The split with one variable guard** (support; ledger S0.sequent): `[(x : B)]`, under the
context `x : B`, is an exhaustive disjoint split at `B`, every closed value of `B` being an
instance of `x`. Its consumer is `ε = [+o(x)]`. No choice. -/
theorem isSplit_var (B : CaseSort genSignature.Base) :
    IsSplit B [((fun y => if y = 0 then some B else none), X)] := by
  refine ⟨List.cons_ne_nil _ _, fun g hg => ?_, List.pairwise_singleton _ _, fun v hv => ?_⟩
  · rw [List.mem_singleton.mp hg]
    exact inT_X (sortInhabited_gen B)
  · refine ⟨_, List.mem_cons_self, fun _ => v, fun x s hx => ?_, rfl⟩
    change (if x = 0 then some B else none) = some s at hx
    split at hx
    · cases hx
      exact hv
    · cases hx

/-- **The mixed class contains #570's split tests and #571's typed points against `ε`, proved**
(generated; ledger G0.roles, given S0.*; the statement `mixedContains`): a closed value of `A` is a
term of `T_A` under the empty context (`isValue_iff_inT_none`); and `[−i(p)] ⊎ (ε ⊎ ∅)` is, by
definition, the split test of `p` at the split `[(x : B)]` (`isSplit_var`). No choice. -/
theorem mixedContains_holds : mixedContains := by
  intro A B T
  exact ⟨fun ⟨c, G, hc, hG, hT⟩ => ⟨fun _ => none, c, G, isValue_iff_inT_none.mp hc, hG, hT⟩,
    fun ⟨Δ, p, hp, hT⟩ => ⟨Δ, p, _, hp, isSplit_var B, hT⟩⟩

/-- **The regime's pole separates nothing at the mixed tests, proved** (generated; ledger G0.roles,
given S0.*; the statement `mixedPoleConstant`): an arrow of the fragment is a member of
`⊢ A^⊥, B`, so it passes every sequent test under `P_sh` (`mixedTestAdmissible_holds`). Choice:
through `mixedTestAdmissible_holds`. -/
theorem mixedPoleConstant_holds : mixedPoleConstant :=
  fun A B _ hf T hT => hf.2.2 T (mixedTestAdmissible_holds A B T hT)

end Tests

/-! ## 2. Joint forks and their semantic index -/

section Joint

variable {A B : CaseSort genSignature.Base} {l : Cases} {p : Term signature}
  {G : GuardFamily genSignature}

/-- A closed term is unified with a pattern by matching it (a private helper; #564's, #566's and
#570's are private). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-- **A joint fork gives both links** (support; ledger S0.exec): the star matches the point and its
output meets the consumer, each by its half of the joint solution. The converse fails: the two
matches need not have one solution (`jointlyIncompatible`, calibration). No choice. -/
theorem matchesAt_outputMeets_of_jointFork {k s : Nat} (h : JointFork l p G k s) :
    MatchesAt l p k ∧ OutputMeets l G k s := by
  obtain ⟨q, g, hq, hg, σ, ρ, τ, e1, e2⟩ := h
  exact ⟨⟨q, hq, σ, ρ, e1⟩, ⟨q, g, hq, hg, σ, τ, e2⟩⟩

/-- **A joint fork exists exactly when `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧` is nonempty, proved** (generated;
ledger G1.eqc, given S0.*; the statement `jointForkSemantic`): the sorted groundings of the three
halves of a joint solution (`SortOracle.subst_sortedGrounding_of_inT`), closed sorted
(`SortOracle.closedSorted_sortedGrounding`), send `gₖ` and `p` to one closed value `v` of `A` and
`tₖ` and `hₛ` to one closed value, which is `f v` (`functionOf_of_matched`); conversely the
guard's matcher `σ` of `v`, whose output `tₖσ` is `f v` (`valueFunction_arrowRel`, `f` being a
function), and the instantiations of `p` to `v` and of `hₛ` to `f v` are a joint solution. #570's
`exists_commonInstance` for two terms, here for three, the star's two terms sharing its half.
Choice: through `caseConditions_of_inFragment`. -/
theorem jointForkSemantic_holds : jointForkSemantic := by
  intro A B l hf Δ p hp G hws k s
  have h := caseConditions_of_inFragment hf
  constructor
  · rintro ⟨q, g, hq, hg, σ, ρ, τ, e1, e2⟩
    refine ⟨q, g, hq, hg, ?_⟩
    obtain ⟨Γ, hgq, htq⟩ := h.typed q (List.mem_of_getElem? hq)
    have hgw := hws g (List.mem_of_getElem? hg)
    have hθa := SortOracle.gen.closedSorted_sortedGrounding
      (fun _ s _ => sortInhabited_gen s) (Γ := Γ) σ
    have hθb := SortOracle.gen.closedSorted_sortedGrounding
      (fun _ s _ => sortInhabited_gen s) (Γ := Δ) ρ
    have hθc := SortOracle.gen.closedSorted_sortedGrounding
      (fun _ s _ => sortInhabited_gen s) (Γ := g.1) τ
    have ea : Term.subst (SortOracle.gen.sortedGrounding Γ σ) q.1 =
        Term.subst (SortOracle.gen.sortedGrounding Δ ρ) p := by
      rw [SortOracle.gen.subst_sortedGrounding_of_inT hgq,
        SortOracle.gen.subst_sortedGrounding_of_inT hp, e1]
    have eb : Term.subst (SortOracle.gen.sortedGrounding Γ σ) q.2 =
        Term.subst (SortOracle.gen.sortedGrounding g.1 τ) g.2 := by
      rw [SortOracle.gen.subst_sortedGrounding_of_inT htq,
        SortOracle.gen.subst_sortedGrounding_of_inT hgw, e2]
    have hv := isValue_subst_of_closedSorted hθa hgq
    exact ⟨_, _, ⟨_, hθb, ea.symm⟩,
      ⟨hv, SortOracle.gen.sortedGrounding Γ σ, Term.var, by rw [Term.subst_var]⟩,
      functionOf_of_matched hf hv (List.mem_of_getElem? hq) rfl, ⟨_, hθc, eb.symm⟩⟩
  · rintro ⟨q, g, hq, hg, v, w, ⟨θb, -, hθb⟩, ⟨hv, hvu⟩, hfw, ⟨θc, -, hθc⟩⟩
    refine ⟨q, g, hq, hg, ?_⟩
    obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hv)).mp hvu
    have hww : w = Term.subst σ q.2 := (valueFunction_arrowRel hf).2.2 v w _ hfw
      (functionOf_of_matched hf hv (List.mem_of_getElem? hq) hσ)
    exact ⟨σ, θb, θc, hσ.trans hθb.symm, hww.symm.trans hθc.symm⟩

/-- **At a closed point the joint forks are #570's matched pair, proved** (generated; ledger G1.eqc,
given S0.*; the statement `jointForkClosed`): the point's half of a joint solution fixes the closed
`c`, so the star's half sends `gₖ` to `c`, and its output unifies with `hₛ` by the identity and the
consumer's half; conversely a unifier `(α, β)` of `tₖσ` and `hₛ`, composed with the matcher `σ`, is
the star's half of a joint solution, `c` being fixed by every substitution. No choice. -/
theorem jointForkClosed_holds : jointForkClosed := by
  intro l c G hc k s
  constructor
  · rintro ⟨q, g, hq, hg, σ, ρ, τ, e1, e2⟩
    exact ⟨q, g, σ, hq, hg, e1.trans (Term.subst_of_ground hc ρ), Term.var, τ,
      by rw [Term.subst_var]; exact e2⟩
  · rintro ⟨q, g, σ, hq, hg, hσ, α, β, e⟩
    refine ⟨q, g, hq, hg, fun x => Term.subst α (σ x), Term.var, β, ?_, ?_⟩
    · rw [← SourceDualDescent.subst_subst, hσ, Term.subst_of_ground hc α, Term.subst_var]
    · rw [← SourceDualDescent.subst_subst]
      exact e

/-- **Every matched star has a joint fork with a consumer of an exhaustive split** (support; ledger
S0.exec): the star's block meets the point's instances (#571's `matchesAt_iff_meets`) at a closed
value `v`; its image `f v`, the output instantiated by the guard's matcher of `v`, is a closed value
of `B` (`valueFunction_arrowRel`), which some guard of the split covers. So the matcher, the
point's instantiation to `v` and the guard's to `f v` are a joint solution. Choice: through
`caseConditions_of_inFragment`. -/
theorem exists_jointFork (hf : InFragment A B l) {Δ : SortCtx genSignature}
    (hp : InT genSignature Δ A p) (hG : IsSplit B G) {k : Nat} (hm : MatchesAt l p k) :
    ∃ s, JointFork l p G k s := by
  obtain ⟨q, hq, hu⟩ := hm
  obtain ⟨v, ⟨hv, hvu⟩, θb, -, hθb⟩ := (matchesAt_iff_meets hf hp hq).mp ⟨q, hq, hu⟩
  obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hv)).mp hvu
  have hw : IsValue genSignature B (Term.subst σ q.2) :=
    ((valueFunction_arrowRel hf).1 v _
      (functionOf_of_matched hf hv (List.mem_of_getElem? hq) hσ)).2
  obtain ⟨g, hg, θc, -, hθc⟩ := hG.2.2.2 _ hw
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hg
  exact ⟨s, q, g, hq, hs, σ, θb, θc, hσ.trans hθb.symm, hθc.symm⟩

end Joint

/-! ## Rays, links and classes: private copies

#570's helpers that the census needs are private there; these are copies, listed in the header.
They hold for any point, closed or not. -/

section Helpers

variable {l : Cases} {p : Term signature} {G : GuardFamily genSignature}

/-- The colour-erased site ray (a private helper; #564's, #570's and #571's are private). -/
private theorem underlying_siteRay (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.underlying (LocalisedStellar.siteRay b ℓ t) = Term.app (.plain ℓ.colour) fun _ => t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]

/-- A class's representative on `R` uses every linkable port (a private helper; #561's, #564's,
#570's and #571's are private). -/
private theorem onRaw_sealed {R : RawConstellation signature} {Asel : Bool → Nat → Prop}
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) Asel) :
    ∀ q, ¬ PortIncident (presentedDiagramOver d.onRaw) q →
      ¬ (presentedDiagramOver d.onRaw).Linkable q :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

/-- The labels of any representative of a class are the stars that `OnStars` names (a private
helper; #564's, #570's and #571's are private). -/
private theorem labels_of_onStars {R : RawConstellation signature} {Asel : Bool → Nat → Prop}
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) Asel}
    {L : List Nat} {m : Nat} (h : OnStars d L m) {δ : DiagramOver (quotientOfRaw R) Asel}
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

/-- Two lists that `OnStars` names for one class have the same members (a private helper; #570's
is private). -/
private theorem labels_sub_of_eq {R : RawConstellation signature} {Asel : Bool → Nat → Prop}
    {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) Asel}
    {L L' : List Nat} {m m' : Nat} (h : OnStars d L m) (h' : OnStars d' L' m') (he : d = d') :
    ∀ a ∈ L, a ∈ L' := by
  intro a ha
  subst he
  obtain ⟨v, hv⟩ := (labels_of_onStars h d.onRaw_class).1 a ha
  have hin := (labels_of_onStars h' d.onRaw_class).2 v
  rwa [hv] at hin

/-- The cases of a presentation that meets the conditions are plain (a private helper; #564's,
#570's and #571's are private). -/
private theorem plain_of {A B : CaseSort genSignature.Base} (h : CaseConditions A B l) :
    ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2 :=
  fun q hq => by
    obtain ⟨Γ, hg, ht⟩ := h.typed q hq
    exact ⟨InTWith.plainTerm hg, InTWith.plainTerm ht⟩

/-- The guards of a well-sorted family are plain (a private helper; #570's is private). -/
private theorem plainG_of {B : CaseSort genSignature.Base}
    (hws : WellSortedFamily genSignature B G) : ∀ g ∈ G, PlainTerm g.2 :=
  fun g hg => InTWith.plainTerm (hws g hg)

/-- The star of the union at the consumer `s` (a private helper; #570's is private). -/
private theorem splitUnion_consumer_star {s : Nat} {g : SortCtx genSignature × Term signature}
    (hs : G[s]? = some g) :
    ((caseStars l).disjointUnion (splitTest p G)) (8 * s + 3) =
      some (unaryStar (LocalisedStellar.siteRay true (rootSite 1) g.2)) := by
  rw [show 8 * s + 3 = 2 * (4 * s + 1) + 1 by omega, RawConstellation.disjointUnion_odd]
  unfold splitTest
  rw [show 4 * s + 1 = 2 * (2 * s) + 1 by omega, RawConstellation.disjointUnion_odd,
    RawConstellation.disjointUnion_even, familyConsumers_apply, hs]
  rfl

/-- The positions of the union's rays (a private helper; #570's is private). -/
private theorem split_rays {k q : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest p G)).rayRef k q = some x) :
    (k % 2 = 0 → q = 0 ∨ q = 1) ∧ (k = 1 → q = 0) ∧ (∀ s, k = 8 * s + 3 → q = 0) := by
  rcases rayKind_splitUnion h with ⟨j, r, -, rfl, rfl, -⟩ | ⟨j, r, -, rfl, rfl, -⟩ |
    ⟨rfl, rfl, -⟩ | ⟨s, g, -, rfl, rfl, -⟩
  · exact ⟨fun _ => .inl rfl, fun h => by omega, fun _ h => by omega⟩
  · exact ⟨fun _ => .inr rfl, fun h => by omega, fun _ h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => rfl, fun _ h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega, fun _ _ => rfl⟩

section Links

variable {Asel : Bool → Nat → Prop}
  (hL : ∀ a b, ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel a b ↔
    SplitLink l p G a b ∨ SplitLink l p G b a)
include hL

/-- A guard's partner is the point (a private helper; #570's is private). -/
private theorem splitLinks_guard {k : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel (2 * k, 0) b) :
    MatchesAt l p k ∧ b = (1, 0) := by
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

/-- An output's partners are the consumers it meets (a private helper; #570's is private). -/
private theorem splitLinks_output {k : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel (2 * k, 1) b) :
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

/-- The point's partners are the matched guards (a private helper; #570's is private). -/
private theorem splitLinks_point {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel (1, 0) b) :
    ∃ k, MatchesAt l p k ∧ b = (2 * k, 0) := by
  rw [hL] at h
  rcases h with ((⟨k', -, h1, -⟩ | ⟨k', s, -, h1, -⟩) | (⟨k', hm, rfl, -⟩ | ⟨k', s, -, -, h2⟩))
  · simp only [Prod.mk.injEq] at h1
    omega
  · simp only [Prod.mk.injEq] at h1
    omega
  · exact ⟨k', hm, rfl⟩
  · simp only [Prod.mk.injEq] at h2
    omega

/-- A consumer's partners are the outputs that meet it (a private helper; #570's is private). -/
private theorem splitLinks_consumer {s : Nat} {b : Nat × Nat}
    (h : ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel (8 * s + 3, 0) b) :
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

end Helpers

/-! ## 3. The census at the mixed tests

For an arrow of the fragment and a mixed test, the classes are a fork for each joint pair, the legs
of the unmatched stars to the consumers their outputs meet, and the lone consumers. A class with a
matched star has the point and some consumer, and its own solution is a joint solution; a class
with an unmatched star is a leg; the point's ray and a met consumer's ray are linked to stars only.
The labels of the representatives tell the classes apart. -/

section Census

variable {A B : CaseSort genSignature.Base} {l : Cases} {p : Term signature}
  {G : GuardFamily genSignature} {Asel : Bool → Nat → Prop}

/-- The labels of the class of each index (a private helper). -/
private def mixedLabels : MixedIndex l p G → List Nat
  | Sum.inl q => [2 * q.1.1, 1, 8 * q.1.2 + 3]
  | Sum.inr (Sum.inl q) => [2 * q.1.1, 8 * q.1.2 + 3]
  | Sum.inr (Sum.inr s) => [8 * s.1 + 3]

/-- **The classes at a mixed test** (a private helper): one class for each index, distinct, and no
other, with the shapes and entries of `mixedCensusAt`, on the lists `mixedLabels`. -/
private theorem mixed_classes (hf : InFragment A B l) {Δ : SortCtx genSignature}
    (hp : InT genSignature Δ A p) (hG : IsSplit B G) (hA : MatchesBoth Asel) :
    ∃ cls : MixedIndex l p G → Classes Asel (caseStars l) (splitTest p G),
      (∀ d, ∃ i, d = cls i) ∧ (∀ i i', cls i = cls i' → i = i') ∧
      (∀ i, ∃ m, OnStars (cls i) (mixedLabels i) m) ∧
      (∀ q : ForkIndex l p G,
        OnStars (cls (Sum.inl q)) [2 * q.1.1, 1, 8 * q.1.2 + 3] 2 ∧
          ∀ hMGU : HMGU,
            rayInjectiveExecution hMGU (cls (Sum.inl q)) = UnorderedAlphaStar.empty) ∧
      (∀ q : LegIndex l p G,
        OnStars (cls (Sum.inr (Sum.inl q))) [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
          ∀ hMGU : HMGU, ∃ r h σ ρ, l[q.1.1]? = some r ∧ G[q.1.2]? = some h ∧
            PrincipalUnifier r.2 h.2 σ ρ ∧
            rayInjectiveExecution hMGU (cls (Sum.inr (Sum.inl q))) =
              guardEntry (Term.subst σ r.1)) ∧
      ∀ s : LoneIndex l G,
        OnStars (cls (Sum.inr (Sum.inr s))) [8 * s.1 + 3] 0 ∧
          ∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧
            rayInjectiveExecution hMGU (cls (Sum.inr (Sum.inr s))) = consumerEntry h.2 := by
  have h := caseConditions_of_inFragment hf
  have pc : PlainTerm p := InTWith.plainTerm hp
  have plain1 : ∀ {k : Nat} {q : Term signature × Term signature}, l[k]? = some q →
      PlainTerm q.1 := fun hk => (plain_of h _ (List.mem_of_getElem? hk)).1
  have plain2 : ∀ {k : Nat} {q : Term signature × Term signature}, l[k]? = some q →
      PlainTerm q.2 := fun hk => (plain_of h _ (List.mem_of_getElem? hk)).2
  have plainG : ∀ {s : Nat} {g : SortCtx genSignature × Term signature}, G[s]? = some g →
      PlainTerm g.2 := fun hg => plainG_of hG.2.1 _ (List.mem_of_getElem? hg)
  have hL := linkedRefs_splitUnion_iff (l := l) (c := p) (G := G) hA (plain_of h) pc
    (plainG_of hG.2.1)
  have hsym : ∀ {a b}, ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel a b →
      ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel b a :=
    fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
  have hguard : ∀ {k : Nat} {q : Term signature × Term signature}, l[k]? = some q →
      ((caseStars l).disjointUnion (splitTest p G)).rayRef (2 * k) 0 =
        some (LocalisedStellar.siteRay true (rootSite 0) q.1) :=
    fun hk => (rayRef_splitUnion_even _ _).trans (rayRef_caseStars.mpr ⟨_, hk, .inl ⟨rfl, rfl⟩⟩)
  have houtput : ∀ {k : Nat} {q : Term signature × Term signature}, l[k]? = some q →
      ((caseStars l).disjointUnion (splitTest p G)).rayRef (2 * k) 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) q.2) :=
    fun hk => (rayRef_splitUnion_even _ _).trans (rayRef_caseStars.mpr ⟨_, hk, .inr ⟨rfl, rfl⟩⟩)
  have hsat := fun d : Classes Asel (caseStars l) (splitTest p G) => onRaw_sealed d
  -- the forks, one for each joint pair
  have hfork : ∀ q : ForkIndex l p G, ∃ cl : Classes Asel (caseStars l) (splitTest p G),
      OnStars cl [2 * q.1.1, 1, 8 * q.1.2 + 3] 2 ∧
      (∀ hMGU : HMGU, rayInjectiveExecution hMGU cl = UnorderedAlphaStar.empty) ∧
      ∀ (d : Classes Asel (caseStars l) (splitTest p G))
        (u w₁ w₃ : Fin d.onRaw.presentation.graph.vertexCount)
        (a₀ a₁ : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = 2 * q.1.1 →
        d.onRaw.presentation.map.vertex w₁ = 1 →
        d.onRaw.presentation.map.vertex w₃ = 8 * q.1.2 + 3 →
        SameUndirectedLink (⟨u, 0⟩ : RayPort d.onRaw.presentation.graph) ⟨w₁, 0⟩
          (d.onRaw.presentation.leftPort a₀) (d.onRaw.presentation.rightPort a₀) →
        SameUndirectedLink (⟨u, 1⟩ : RayPort d.onRaw.presentation.graph) ⟨w₃, 0⟩
          (d.onRaw.presentation.leftPort a₁) (d.onRaw.presentation.rightPort a₁) → d = cl := by
    rintro ⟨⟨k, s⟩, hJ⟩
    obtain ⟨hm, hmeet⟩ := matchesAt_outputMeets_of_jointFork hJ
    obtain ⟨q, g, hk, hs, σ, ρ, τ, e1, e2⟩ := hJ
    exact exists_forkClassAtLinks (R := (caseStars l).disjointUnion (splitTest p G)) (A := Asel)
      (a := 2 * k) (b := 1) (c := 8 * s + 3) (by omega) (by omega) (by omega)
      ((hL _ _).mpr (.inl (.inl ⟨k, hm, rfl, rfl⟩)))
      ((hL _ _).mpr (.inl (.inr ⟨k, s, hmeet, rfl, rfl⟩)))
      (fun k' pp x hx => ⟨fun _ => (split_rays hx).1 (by omega), (split_rays hx).2.1,
        (split_rays hx).2.2 s⟩)
      (hguard hk) (houtput hk) rayRef_splitUnion_point (rayRef_splitUnion_consumer hs)
      ⟨σ, ρ, τ, by
        rw [underlying_siteRay _ _ (plain1 hk), underlying_siteRay _ _ pc]
        show Term.app _ (fun _ => Term.subst σ q.1) = Term.app _ (fun _ => Term.subst ρ p)
        rw [e1], by
        rw [underlying_siteRay _ _ (plain2 hk), underlying_siteRay _ _ (plainG hs)]
        show Term.app _ (fun _ => Term.subst σ q.2) = Term.app _ (fun _ => Term.subst τ g.2)
        rw [e2]⟩
  -- the legs
  have hleg : ∀ q : LegIndex l p G, ∃ cl : Classes Asel (caseStars l) (splitTest p G),
      OnStars cl [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
      (∀ hMGU : HMGU, ∃ r h σ ρ, l[q.1.1]? = some r ∧ G[q.1.2]? = some h ∧
        PrincipalUnifier r.2 h.2 σ ρ ∧
          rayInjectiveExecution hMGU cl = guardEntry (Term.subst σ r.1)) ∧
      ∀ (d : Classes Asel (caseStars l) (splitTest p G))
        (u w : Fin d.onRaw.presentation.graph.vertexCount)
        (a : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = 2 * q.1.1 →
        d.onRaw.presentation.map.vertex w = 8 * q.1.2 + 3 →
        SameUndirectedLink (⟨u, 1⟩ : RayPort d.onRaw.presentation.graph) ⟨w, 0⟩
          (d.onRaw.presentation.leftPort a) (d.onRaw.presentation.rightPort a) → d = cl := by
    rintro ⟨⟨j, s⟩, hnm, ⟨r, g, hj, hs, hu⟩⟩
    obtain ⟨cl, hOn, hE, huniq⟩ := exists_legClassAt
      (R := (caseStars l).disjointUnion (splitTest p G)) (A := Asel)
      (i := 2 * j) (j := 8 * s + 3) (qL := 1) (qF := 0) (by omega) (by decide)
      ((hL _ _).mpr (.inl (.inr ⟨j, s, ⟨r, g, hj, hs, hu⟩, rfl, rfl⟩)))
      (fun b hb => hnm (splitLinks_guard hL hb).1)
      (fun k pp x hx => ⟨fun _ => ((split_rays hx).1 (by omega)).symm,
        fun hk => (split_rays hx).2.2 s hk⟩)
      (bL := false) (plain2 hj) (plainG hs) (houtput hj) (rayRef_splitUnion_consumer hs)
      (hguard hj) hu
    exact ⟨cl, hOn, fun hMGU => let ⟨σ, ρ, hP, hE'⟩ := hE hMGU; ⟨r, g, σ, ρ, hj, hs, hP, hE'⟩,
      huniq⟩
  -- the lone consumers
  have hlone : ∀ s : LoneIndex l G, ∃ cl : Classes Asel (caseStars l) (splitTest p G),
      OnStars cl [8 * s.1 + 3] 0 ∧
      (∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧ rayInjectiveExecution hMGU cl = consumerEntry h.2) ∧
      ∀ d : Classes Asel (caseStars l) (splitTest p G),
        (∃ u, d.onRaw.presentation.map.vertex u = 8 * s.1 + 3) → d = cl := by
    rintro ⟨s, hslt, hno⟩
    obtain ⟨g, hg⟩ : ∃ g, G[s]? = some g := ⟨G[s], List.getElem?_eq_getElem hslt⟩
    have hocc : (((caseStars l).disjointUnion (splitTest p G)) (8 * s + 3)).isSome := by
      rw [splitUnion_consumer_star hg]
      rfl
    have key : ∀ x y, SplitLink l p G x y → x.1 ≠ 8 * s + 3 ∧ y.1 ≠ 8 * s + 3 := by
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
    have hstar : ((caseStars l).disjointUnion (splitTest p G)).starAt ⟨8 * s + 3, hocc⟩ =
        unaryStar (LocalisedStellar.siteRay true (rootSite 1) g.2) :=
      Option.get_of_eq_some _ (splitUnion_consumer_star hg)
    rw [hstar]
    rfl
  let cls : MixedIndex l p G → Classes Asel (caseStars l) (splitTest p G) := fun i =>
    match i with
    | Sum.inl q => Classical.choose (hfork q)
    | Sum.inr (Sum.inl q) => Classical.choose (hleg q)
    | Sum.inr (Sum.inr s) => Classical.choose (hlone s)
  -- every class with a vertex at a star of the arrow is one of these
  have hstar : ∀ (d : Classes Asel (caseStars l) (splitTest p G))
      (u : Fin d.onRaw.presentation.graph.vertexCount) (k : Nat), k < l.length →
      d.onRaw.presentation.map.vertex u = 2 * k → ∃ i, d = cls i := by
    intro d u k hkn hu
    obtain ⟨q, hk⟩ : ∃ q, l[k]? = some q := ⟨l[k], List.getElem?_eq_getElem hkn⟩
    obtain ⟨s, hms⟩ := exists_outputMeets hf hG hk
    by_cases hm : MatchesAt l p k
    · -- a matched star: its guard is linked to the point, its output to a consumer, and the
      -- class's solution solves both links: a joint fork
      obtain ⟨a₀, w₁, q₁, hl₁, ha₁⟩ := exists_edgeAt (hsat d) u (p := 0) (b := (1, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inl ⟨k, hm, rfl, rfl⟩)))
      rw [hu] at hl₁
      obtain ⟨-, hb₁⟩ := splitLinks_guard hL hl₁
      obtain ⟨hw₁, hq₁⟩ := Prod.mk.inj hb₁
      subst hq₁
      obtain ⟨a₁, w₃, q₃, hl₃, ha₃⟩ := exists_edgeAt (hsat d) u (p := 1)
        (b := (8 * s + 3, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inr ⟨k, s, hms, rfl, rfl⟩)))
      rw [hu] at hl₃
      obtain ⟨s', ⟨q', g', hk', hs', -⟩, hb₃⟩ := splitLinks_output hL hl₃
      obtain ⟨hw₃, hq₃⟩ := Prod.mk.inj hb₃
      subst hq₃
      have hqq : q' = q := Option.some.inj (hk'.symm.trans hk)
      subst hqq
      obtain ⟨θ, hθ⟩ := d.onRaw_correct
      have e1 := forget_solves_link hθ a₀ ha₁ (by rw [hu]; exact hguard hk)
        (by rw [hw₁]; exact rayRef_splitUnion_point)
      have e2 := forget_solves_link hθ a₁ ha₃ (by rw [hu]; exact houtput hk)
        (by rw [hw₃]; exact rayRef_splitUnion_consumer hs')
      rw [underlying_siteRay _ _ (plain1 hk), underlying_siteRay _ _ pc] at e1
      rw [underlying_siteRay _ _ (plain2 hk), underlying_siteRay _ _ (plainG hs')] at e2
      injection e1 with _ e1'
      injection e2 with _ e2'
      have hg' := congrFun e1' ⟨0, LocalisedStellar.arity_site (rootSite 0)⟩
      have ht' := congrFun e2' ⟨0, LocalisedStellar.arity_site (rootSite 1)⟩
      have hJ : JointFork l p G k s' := ⟨q', g', hk, hs', _, _, _, hg', ht'⟩
      exact ⟨Sum.inl ⟨(k, s'), hJ⟩,
        (Classical.choose_spec (hfork ⟨(k, s'), hJ⟩)).2.2 d u w₁ w₃ a₀ a₁ hu hw₁ hw₃ ha₁ ha₃⟩
    · -- an unmatched star: its output is linked to a consumer, its guard free: a leg
      obtain ⟨a, w, q₂, hl, ha⟩ := exists_edgeAt (hsat d) u (p := 1) (b := (8 * s + 3, 0))
        (by rw [hu]; exact (hL _ _).mpr (.inl (.inr ⟨k, s, hms, rfl, rfl⟩)))
      rw [hu] at hl
      obtain ⟨s', hms', hb⟩ := splitLinks_output hL hl
      obtain ⟨hw, hq₂⟩ := Prod.mk.inj hb
      subst hq₂
      exact ⟨Sum.inr (Sum.inl ⟨(k, s'), hm, hms'⟩),
        (Classical.choose_spec (hleg ⟨(k, s'), hm, hms'⟩)).2.2 d u w a hu hw ha⟩
  obtain ⟨k₀, hm₀⟩ := exists_matchesAt hf hp
  have hsurj : ∀ d, ∃ i, d = cls i := by
    intro d
    let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    rcases occurs_splitUnion (d.onRaw.presentation.map.vertexDefined v₀) with ⟨h1, h2⟩ | h1 |
      ⟨s, hslt, h1⟩
    · exact hstar d v₀ _ h2 (by omega)
    · obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt (hsat d) v₀ (p := 0) (b := (2 * k₀, 0))
        (by rw [h1]; exact hsym ((hL _ _).mpr (.inl (.inl ⟨k₀, hm₀, rfl, rfl⟩))))
      rw [h1] at hlw
      obtain ⟨k, ⟨r, hk, -⟩, hb⟩ := splitLinks_point hL hlw
      obtain ⟨hw, -⟩ := Prod.mk.inj hb
      exact hstar d w k (List.getElem?_eq_some_iff.mp hk).1 hw
    · by_cases hex : ∃ k, OutputMeets l G k s
      · obtain ⟨k, hmk⟩ := hex
        obtain ⟨-, w, q, hlw, -⟩ := exists_edgeAt (hsat d) v₀ (p := 0) (b := (2 * k, 1))
          (by rw [h1]; exact hsym ((hL _ _).mpr (.inl (.inr ⟨k, s, hmk, rfl, rfl⟩))))
        rw [h1] at hlw
        obtain ⟨k', ⟨r, g, hk', -, -⟩, hb⟩ := splitLinks_consumer hL hlw
        obtain ⟨hw, -⟩ := Prod.mk.inj hb
        exact hstar d w k' (List.getElem?_eq_some_iff.mp hk').1 hw
      · have hno : ∀ k, ¬ OutputMeets l G k s := fun k hk => hex ⟨k, hk⟩
        exact ⟨Sum.inr (Sum.inr ⟨s, hslt, hno⟩),
          (Classical.choose_spec (hlone ⟨s, hslt, hno⟩)).2.2 d ⟨v₀, h1⟩⟩
  -- the classes are told apart by their labels
  have hOn : ∀ i, ∃ m, OnStars (cls i) (mixedLabels i) m := by
    rintro (q | (q | s))
    · exact ⟨2, (Classical.choose_spec (hfork q)).1⟩
    · exact ⟨1, (Classical.choose_spec (hleg q)).1⟩
    · exact ⟨0, (Classical.choose_spec (hlone s)).1⟩
  have hinj : ∀ i i', cls i = cls i' → i = i' := by
    intro i i' he
    obtain ⟨m, hm⟩ := hOn i
    obtain ⟨m', hm'⟩ := hOn i'
    have h1 := labels_sub_of_eq hm hm' he
    have h2 := labels_sub_of_eq hm' hm he.symm
    rcases i with ⟨⟨k, s⟩, hq⟩ | (⟨⟨j, s⟩, hq⟩ | ⟨s, hs⟩) <;>
      rcases i' with ⟨⟨k', s'⟩, hq'⟩ | (⟨⟨j', s'⟩, hq'⟩ | ⟨s', hs'⟩)
    · have hk := h1 (2 * k) (by simp [mixedLabels])
      have hs := h1 (8 * s + 3) (by simp [mixedLabels])
      simp [mixedLabels] at hk hs
      have ek : k = k' := by omega
      have es : s = s' := by omega
      subst ek
      subst es
      rfl
    · have := h1 1 (by simp [mixedLabels])
      simp [mixedLabels] at this
      omega
    · have := h1 1 (by simp [mixedLabels])
      simp [mixedLabels] at this
    · have := h2 1 (by simp [mixedLabels])
      simp [mixedLabels] at this
      omega
    · have hj := h1 (2 * j) (by simp [mixedLabels])
      have hs := h1 (8 * s + 3) (by simp [mixedLabels])
      simp [mixedLabels] at hj hs
      have ej : j = j' := by omega
      have es : s = s' := by omega
      subst ej
      subst es
      rfl
    · have := h1 (2 * j) (by simp [mixedLabels])
      simp [mixedLabels] at this
      omega
    · have := h2 1 (by simp [mixedLabels])
      simp [mixedLabels] at this
    · have := h2 (2 * j') (by simp [mixedLabels])
      simp [mixedLabels] at this
      omega
    · have := h1 (8 * s + 3) (by simp [mixedLabels])
      simp [mixedLabels] at this
      have es : s = s' := by omega
      subst es
      rfl
  refine ⟨cls, hsurj, hinj, hOn, fun q => ?_, fun q => ?_, fun s => ?_⟩
  · exact ⟨(Classical.choose_spec (hfork q)).1, (Classical.choose_spec (hfork q)).2.1⟩
  · exact ⟨(Classical.choose_spec (hleg q)).1, (Classical.choose_spec (hleg q)).2.1⟩
  · exact ⟨(Classical.choose_spec (hlone s)).1, (Classical.choose_spec (hlone s)).2.1⟩

/-- **The census at the mixed tests, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `mixedCensus`): some star matches the point (#571's `exists_matchesAt`), and every
matched star has a joint fork (`exists_jointFork`); the links are #570's at `p`
(`linkedRefs_splitUnion_iff`, for any plain point); the classes are a fork for each joint pair
(#570's `exists_forkClassAtLinks`, its correctness the joint solution), each leg (#570's
`exists_legClassAt`) and each lone consumer (#564's `exists_isolatedClass`). A class with a matched
star has its guard linked to the point and its output to some consumer (`exists_edgeAt`), and its
own solution, read on the two links (`forget_solves_link`), is a joint solution: so it is the fork
of a joint pair, and a pair with no joint solution has no class. Every class has a vertex at a star
of the arrow or is a lone consumer, and the labels tell the classes apart, so a class with the
labels of a matched star and a consumer is that pair's fork, and a consumer that only pairs with no
joint solution reach is on no class's labels. Choice: through the class carrier. -/
theorem mixedCensus_holds : mixedCensus := by
  intro A B l hf Δ p hp G hG
  refine ⟨exists_matchesAt hf hp, fun k hm => exists_jointFork hf hp hG hm, fun Asel hA => ?_⟩
  obtain ⟨cls, hsurj, hinj, hOn, hfk, hlg, hln⟩ := mixed_classes hf hp hG hA
  have hlab : ∀ (d : Classes Asel (caseStars l) (splitTest p G)) (L : List Nat) (m : Nat),
      OnStars d L m → ∃ i : MixedIndex l p G, ∀ a ∈ L, a ∈ mixedLabels i := by
    intro d L m hd
    obtain ⟨i, rfl⟩ := hsurj d
    obtain ⟨m', hm'⟩ := hOn i
    exact ⟨i, labels_sub_of_eq hd hm' rfl⟩
  refine ⟨linkedRefs_splitUnion_iff hA (plain_of (caseConditions_of_inFragment hf))
    (InTWith.plainTerm hp) (plainG_of hG.2.1), cls, hsurj, hinj, hfk, hlg, hln, ?_, ?_⟩
  · -- a matched star and a consumer with no joint solution are in no class together
    intro k s hm _ hnJ d L m hd hk hs
    obtain ⟨i, hi⟩ := hlab d L m hd
    rcases i with ⟨⟨k', s'⟩, hJ⟩ | (⟨⟨j, s'⟩, hnm, _⟩ | ⟨s', _, _⟩)
    · have h1 := hi _ hk
      have h2 := hi _ hs
      simp [mixedLabels] at h1 h2
      have ek : k = k' := by omega
      have es : s = s' := by omega
      subst ek
      subst es
      exact hnJ hJ
    · have h1 := hi _ hk
      simp [mixedLabels] at h1
      have ej : k = j := by omega
      subst ej
      exact hnm hm
    · have h1 := hi _ hk
      simp [mixedLabels] at h1
      omega
  · -- a consumer that only pairs with no joint solution reach is in no class
    intro s ⟨k₁, hk₁⟩ hall d L m hd hs
    obtain ⟨i, hi⟩ := hlab d L m hd
    rcases i with ⟨⟨k', s'⟩, hJ⟩ | (⟨⟨j, s'⟩, hnm, hmt⟩ | ⟨s', _, hno⟩)
    · have h2 := hi _ hs
      simp [mixedLabels] at h2
      have es : s = s' := by omega
      subst es
      exact (hall k' (matchesAt_outputMeets_of_jointFork hJ).2).2 hJ
    · have h2 := hi _ hs
      simp [mixedLabels] at h2
      have es : s = s' := by omega
      subst es
      exact hnm (hall j hmt).1
    · have h2 := hi _ hs
      simp [mixedLabels] at h2
      have es : s = s' := by omega
      subst es
      exact hno k₁ hk₁

end Census

/-! ## 5. Class multiplicity over the mixed class -/

section Multiplicity

variable {A B : CaseSort genSignature.Base} {l l' : Cases} {p : Term signature}
  {G : GuardFamily genSignature}

/-- A bijection from an index onto the classes (a private helper; #564's `starsBijection` and
#570's and #571's `indexBijection`, private there). -/
private noncomputable def indexBijection {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- **Class multiplicity at a mixed test: the index of the classes, proved** (generated; ledger
G1.eqc, given S0.*; the statement `mixedMultiplicityAt`): the classes of each arrow are in
bijection with its index (`mixedCensus_holds`), so a bijection of the classes is one of the
indices, and conversely. Choice: through the class carrier and the bijections. -/
theorem mixedMultiplicityAt_holds : mixedMultiplicityAt := by
  intro A B Asel hA l l' hf hf' Δ p G hp hG
  obtain ⟨-, -, hcen⟩ := mixedCensus_holds A B l hf Δ p hp G hG
  obtain ⟨-, cls, hs, hi, -⟩ := hcen Asel hA
  obtain ⟨-, -, hcen'⟩ := mixedCensus_holds A B l' hf' Δ p hp G hG
  obtain ⟨-, cls', hs', hi', -⟩ := hcen' Asel hA
  constructor
  · rintro ⟨f⟩
    exact ⟨((indexBijection cls hs hi).trans f).trans (indexBijection cls' hs' hi').symm⟩
  · rintro ⟨f⟩
    exact ⟨((indexBijection cls hs hi).symm.trans f).trans (indexBijection cls' hs' hi')⟩

/-- **A bijection of the stars keeping their blocks, under one function, is one of the indices at a
mixed test** (support; ledger S0.exec): it keeps the matched stars, a star's matching `p` being
its block's meeting `⟦p⟧` (#571's `matchesAt_iff_meets`); the joint forks, a joint fork being
`⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧ ≠ ∅` (`jointForkSemantic_holds`); and which consumers each output meets
(#570's `outputMeetsSemantic_holds`); so the lone consumers are the same. #570's
`splitIndex_nonempty` with the forks indexed by the joint pairs. Choice: through
`outputMeetsSemantic_holds` and `jointForkSemantic_holds`. -/
theorem mixedIndex_nonempty (hf : InFragment A B l) (hf' : InFragment A B l')
    (hfun : functionOf A B l = functionOf A B l')
    (π : IndexBijection (Fin l.length) (Fin l'.length))
    (hπ : ∀ j : Fin l.length, blockOf A (l[(j : Nat)]).1 = blockOf A (l'[(π.forward j : Nat)]).1)
    {Δ : SortCtx genSignature} (hp : InT genSignature Δ A p) (hG : IsSplit B G) :
    Nonempty (IndexBijection (MixedIndex l p G) (MixedIndex l' p G)) := by
  have hmat : ∀ {l : Cases}, InFragment A B l → ∀ j : Fin l.length,
      MatchesAt l p j ↔ ∃ v, blockOf A (l[(j : Nat)]).1 v ∧ InstanceSet genSignature Δ p v :=
    fun hf j => matchesAt_iff_meets hf hp (List.getElem?_eq_getElem j.isLt)
  have hjoint : ∀ {l : Cases}, InFragment A B l → ∀ (j : Fin l.length) (s : Nat),
      JointFork l p G j s ↔ ∃ h, G[s]? = some h ∧ ∃ v w, InstanceSet genSignature Δ p v ∧
        blockOf A (l[(j : Nat)]).1 v ∧ functionOf A B l v w ∧
        InstanceSet genSignature h.1 h.2 w := by
    intro l hf j s
    rw [jointForkSemantic_holds A B l hf Δ p hp G hG.2.1 j s]
    constructor
    · rintro ⟨q, h, hq, hs, rest⟩
      rw [List.getElem?_eq_getElem j.isLt] at hq
      obtain rfl := Option.some.inj hq
      exact ⟨h, hs, rest⟩
    · rintro ⟨h, hs, rest⟩
      exact ⟨_, h, List.getElem?_eq_getElem j.isLt, hs, rest⟩
  have hsem : ∀ {l : Cases}, InFragment A B l → ∀ (j : Fin l.length) (s : Nat),
      OutputMeets l G j s ↔ ∃ h, G[s]? = some h ∧ ∃ v w, blockOf A (l[(j : Nat)]).1 v ∧
        functionOf A B l v w ∧ InstanceSet genSignature h.1 h.2 w := by
    intro l hf j s
    rw [outputMeetsSemantic_holds A B l hf G hG.2.1 j s]
    constructor
    · rintro ⟨q, h, hq, hs, rest⟩
      rw [List.getElem?_eq_getElem j.isLt] at hq
      obtain rfl := Option.some.inj hq
      exact ⟨h, hs, rest⟩
    · rintro ⟨h, hs, rest⟩
      exact ⟨_, h, List.getElem?_eq_getElem j.isLt, hs, rest⟩
  have hm : ∀ j : Fin l.length, MatchesAt l p j ↔ MatchesAt l' p (π.forward j) := fun j => by
    rw [hmat hf, hmat hf', hπ j]
  have hJ : ∀ (j : Fin l.length) (s : Nat), JointFork l p G j s ↔
      JointFork l' p G (π.forward j) s := fun j s => by
    rw [hjoint hf, hjoint hf', hπ j, hfun]
  have ho : ∀ (j : Fin l.length) (s : Nat), OutputMeets l G j s ↔
      OutputMeets l' G (π.forward j) s := fun j s => by
    rw [hsem hf, hsem hf', hπ j, hfun]
  have hm' : ∀ j' : Fin l'.length, MatchesAt l' p j' ↔ MatchesAt l p (π.backward j') :=
    fun j' => by rw [hm (π.backward j'), π.rightInv]
  have hJ' : ∀ (j' : Fin l'.length) (s : Nat), JointFork l' p G j' s ↔
      JointFork l p G (π.backward j') s := fun j' s => by
    rw [hJ (π.backward j') s, π.rightInv]
  have ho' : ∀ (j' : Fin l'.length) (s : Nat), OutputMeets l' G j' s ↔
      OutputMeets l G (π.backward j') s := fun j' s => by
    rw [ho (π.backward j') s, π.rightInv]
  have hlt : ∀ {l : Cases} {j s : Nat}, OutputMeets l G j s → j < l.length :=
    fun ⟨_, _, hk, _, _⟩ => (List.getElem?_eq_some_iff.mp hk).1
  have hltJ : ∀ {l : Cases} {j s : Nat}, JointFork l p G j s → j < l.length :=
    fun ⟨_, _, hk, _, _⟩ => (List.getElem?_eq_some_iff.mp hk).1
  let forkF : IndexBijection (ForkIndex l p G) (ForkIndex l' p G) :=
    { forward := fun q => ⟨((π.forward ⟨q.1.1, hltJ q.2⟩ : Nat), q.1.2), (hJ _ _).mp q.2⟩
      backward := fun q => ⟨((π.backward ⟨q.1.1, hltJ q.2⟩ : Nat), q.1.2), (hJ' _ _).mp q.2⟩
      leftInv := fun q => Subtype.ext (Prod.ext (by simp [π.leftInv]) rfl)
      rightInv := fun q => Subtype.ext (Prod.ext (by simp [π.rightInv]) rfl) }
  let legF : IndexBijection (LegIndex l p G) (LegIndex l' p G) :=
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
  exact ⟨forkF.sum (legF.sum loneF)⟩

/-- **Class multiplicity over the mixed class: the guarded partition, and the stated maps that
refine it, proved** (generated; ledger G1.eqc, given S0.*; the statement `mixedMultiplicity`): one
guarded partition gives a bijection of the stars keeping their blocks (#570's
`exists_blockBijection`), so a bijection of the indices at every mixed test
(`mixedIndex_nonempty`), so of the classes (`mixedMultiplicityAt_holds`). The guarded incidence and
the sharing refine the guarded partition on the fragment (#570's `splitMultiplicityStated_holds`).
The count reads the blocks, the function and the instances of `p` only. Choice: through the class
carrier and the bijections. -/
theorem mixedMultiplicity_holds : mixedMultiplicity := by
  intro A B Asel hA
  have hpart : FragmentContract A B (guardedPartition A B) (MixedTestClass A B)
      (AgreeMultiplicity Asel) := by
    intro l l' hf hf' hI T hT
    have hfun : functionOf A B l = functionOf A B l' := congrArg Prod.fst hI
    have hP : guardPartition A l = guardPartition A l' := congrArg Prod.snd hI
    obtain ⟨π, hπ⟩ := exists_blockBijection hf hf' hP
    obtain ⟨Δ, p, G, hp, hG, rfl⟩ := hT
    exact (mixedMultiplicityAt_holds A B Asel hA l l' hf hf' Δ p G hp hG).mpr
      (mixedIndex_nonempty hf hf' hfun π hπ hp hG)
  obtain ⟨-, -, -, hinc, hsh⟩ := splitMultiplicityStated_holds A B Asel hA
  exact ⟨hpart, fun l l' hf hf' h => hpart l l' hf hf' (hinc l l' hf hf' h),
    fun l l' hf hf' h => hpart l l' hf hf' (hsh l l' hf hf' h)⟩

end Multiplicity

end ContextualSufficiencyMixed

end TranscendentalSyntax.MLL.CaseTyped
