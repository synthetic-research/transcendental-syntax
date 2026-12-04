import Experiments.CaseTyped.ContextualCuts
import Experiments.CaseTyped.ContextualSufficiencyFullProofs

/-!
# R_c⁺: B1.5's interfaces under actual cut, the proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the six generated statements of
`CaseTyped.ContextualCuts`, after the reviews of #564 (7404353405), #566 (7404349667) and #570
(6184892318). Every declaration is in the namespace `ContextualCuts`, and no statement or definition
of any module is changed here. **The six are proved as stated, and none was found false.**

**What it proves.**
- *1. The multiplicity contract* (`multiplicityContract_holds`): #564's test class is nonempty at
  every generated type (`testClass_nonempty`), and #564's `multiplicityKernel` decides the contract
  at one test, so an interface meets it exactly when it refines the star count.
- *Terms*: a substitution's image is a variable only at a variable; a principal unifier factors
  every unifier on every term, and a renamed one is principal.
- *3. The bridge and the block of a principal case* (`blockBridge_holds`, `principalBlock_holds`):
  #570's `outputMeetsSemantic` for the family of one guard, whose closed sorted instances are its
  block (`instanceSet_iff_blockOf`); and `⟦σgₖ⟧ = ⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`, a unifier of the two matched
  cases factoring through the principal one.
- *The stars of every composite* (`composite_occurrences`): for every execution of the wired cut of
  two arrows of the fragment, D-3's occurrences correspond one to one to the unifiable pairs
  (`composite_execution_pairs_perStar`, `solvablePair_caseStars_iff`), and each occurrence's star is
  a variant of `[+i(σgₖ), −o(τt'ⱼ)]` (`classStar_principalCase`): the principal solution of its
  diagram at the two factors' stars is a principal unifier of the pair, every unifier being a
  solution of the diagram's equations with the wire taking the common value; nothing is frozen, and
  the output star's rays are `f`'s input and `g`'s output under it, every ray of the cut union
  being a site ray (`siteRay_of_compositeUnion`), so a variant of DT's star
  (`groundStar_variant_of_rays`).
- *Presentations* (`exists_presents`, `presents_principalCases`, `inFragment_of_presents`): a
  composite, of finite support, presents the list of its stars, each a variant of a principal case
  (`presentationEquivalent_ofList`, `presentationEquivalent_ofList_of_variants`); every presentation
  renames each star, so has the principal cases, one per unifiable pair, and is in the fragment:
  typed through the composite's typing (Lemma A, `rayTyped_of_variant`), determinate through the
  factors' determinacy and the unifier, its guards disjoint and exhaustive by the blocks.
- *3. The stars, the law and the congruence* (`compositeStars_holds`, `guardedPartitionLaw_holds`,
  `guardedPartitionCongruence_holds`): existence under `HMGU` (`exists_composite_arrowTyping`); the
  function of a presentation is `g ∘ f`, read through the principal cases, and its blocks are the
  nonempty `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧`; so the composite's guarded partition is `composeGuarded` of the
  factors', at every execution and every presentation.

**Source contract.** The statements are `CaseTyped.ContextualCuts`'; its source contract is theirs.
The facts used, none changed:
- D-3 (`CaseTyped.Composition`): `compositeUnion_rayRef_cases_perStar`, `composite_line_perStar`,
  `composite_solves_iff_perStar`, `composite_outputRay_eq_perStar`,
  `composite_outputRay_cases_perStar`, `composite_starShape_perStar` and
  `composite_execution_pairs_perStar` (ll. 451, 865, 909, 1767, 1812, 1834 and 3902);
  `LinkDiagram.solves_solutionAt` and `LinkDiagram.exists_eq_subst_solutionAt`
  (`CaseTyped.ChainExecutions`, ll. 1248 and 1259); `composite_arrowTyping`,
  `exists_composite_arrowTyping` and `compositeExecution_cutAtom` (`CaseTyped.ArrowCategory`,
  ll. 462, 453 and 418).
- #564 (`CaseTyped.ContextualSufficiencyProofs`): `caseStars_eq_some`, `occurs_caseStars`,
  `rayRef_caseStars`, `caseConditions_of_inFragment`, `inFragment_of_caseConditions` and
  `multiplicityKernel_holds` (ll. 168, 175, 182, 432, 520 and 1778); #566
  (`CaseTyped.ContextualSufficiencyKernels`): `starEntry_eq_iff`, `functionOf_of_matched` and
  `matched_of_functionOf` (ll. 197, 512 and 528); #570
  (`CaseTyped.ContextualSufficiencyFullProofs`): `exists_commonInstance` and
  `outputMeetsSemantic_holds` (ll. 173 and 1656).
- Presentations: `presentationEquivalent_ofList` (`CaseTyped.ConsumerTests`, l. 1018),
  `RayTyped.rename` (`CaseTyped.ErasureInvariance`, l. 298); terms:
  `SourceDualDescent.rename_subst` and `SourceDualDescent.subst_subst`
  (`TranscendentalSyntax.RayDuality`, ll. 249 and 261), `FreeTermLifts.hasVar_subst`
  (`TranscendentalSyntax.FreeTermLifts`, l. 325).

**What is not claimed.** Nothing beyond the statements: no category or quotient by any kernel, no
minimality or full abstraction of the guarded partition (its preservation only), nothing for
composites of arrows outside the fragment, with pads, or against tests outside #564's class. The
raw observations stay apart from `P_sh`, and `≃_c` stays the equality for functional substitution.
No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types.

**Choices made here.**
- *The composite's cut is read at the atom `1` of the typing `[A, B, C]`*, as
  `CaseTyped.ArrowQuotientProofs` reads Lemma A (`compositeExecution_cutAtom`, `typing3`).
- *A principal case is read off the occurrence's diagram*, not chosen among mgus: the principal
  solution at the two factors' stars is the unifier, and its principality is that of the diagram's
  solution (`LinkDiagram.exists_eq_subst_solutionAt`).
- *No pads*: the factors' rays are site rays, so the output star has the two rays of DT's star, and
  a presentation's case is read off it without erasing anything.
- *The bridge is #570's `outputMeetsSemantic`* for the family `[(Γ, g'ⱼ)]` of the one guard, as the
  brief asks, `Γ` the context typing `m`'s case.
- *The fragment of a presentation* is shown by #564's conditions (`inFragment_of_caseConditions`),
  the guards' disjointness and exhaustiveness read semantically through the blocks.
- *Helpers*: `unifiable_iff_subst` is a private copy of #564's, #566's and #570's private lemma, and
  `pairsBijection` and `variantMapOf` private constructions; `typing3` is a private abbreviation.

**Choice.** `Classical.choice` is used by 15 of the 26 public declarations: the six `_holds`
theorems, through the class carrier (`multiplicityContract_holds`), `caseConditions_of_inFragment`
or `CompositeExecution`; and `perStarArrow_caseStars`, `siteRay_of_compositeUnion`,
`classStar_principalCase`, `composite_occurrences`, `presentationEquivalent_ofList_of_variants`,
`presents_principalCases`, `exists_unifiablePair`, `inFragment_of_presents` and `exists_presents`,
through `caseConditions_of_inFragment`, `SiteRelocation.relocate`, `freezeRay` or a choice of
occurrences, variants or cases. Choice-free: `testClass_nonempty`, `eq_var_of_subst_eq_var`,
`principalUnifier_factor`, `principalUnifier_rename`, `instanceSet_iff_blockOf`,
`not_plain_of_rayRef_caseStars`, `solvablePair_caseStars_iff`, `groundStar_variant_of_rays`,
`starAt_caseStars`, `positionsOccurrences` and `rayTyped_of_variant`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved:
`multiplicityContract_holds` (G1.eqc, given S0.*); `blockBridge_holds` and `principalBlock_holds`
(G1.comp, given S0.*); `compositeStars_holds` (G1.comp, given S0.*, S1.wire and L.hMGU);
`guardedPartitionLaw_holds` and `guardedPartitionCongruence_holds` (G1.comp, given S0.* and
S1.wire). Support, proved: `testClass_nonempty`, `not_plain_of_rayRef_caseStars`,
`perStarArrow_caseStars`, `groundStar_variant_of_rays`, `starAt_caseStars`, `positionsOccurrences`
and `inFragment_of_presents` (S0.sequent); `eq_var_of_subst_eq_var` and `instanceSet_iff_blockOf`
(S0.pres); `principalUnifier_factor`, `principalUnifier_rename`, `solvablePair_caseStars_iff`,
`siteRay_of_compositeUnion`, `classStar_principalCase`, `composite_occurrences`,
`presents_principalCases` and `exists_unifiablePair` (S0.exec);
`presentationEquivalent_ofList_of_variants` and `exists_presents` (S0.interface);
`rayTyped_of_variant` (S0.universe). Private helpers have no rows.

**Imports.** `CaseTyped.ContextualCuts`, the statements;
`CaseTyped.ContextualSufficiencyFullProofs`, for #570's `outputMeetsSemantic_holds` and
`exists_commonInstance`, and through it #564's and #566's proofs, D-3's composition
(`CaseTyped.Composition`, `CaseTyped.ArrowCategory`) and the presentations' transport. No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCuts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualSufficiencyKernels

/-! ## 1. The contract and the kernel, for multiplicity -/

section Multiplicity

/-- **#564's test class is nonempty at every generated type** (support; ledger S0.sequent): the
closed point of `genValue A` with the empty co-point. No choice. -/
theorem testClass_nonempty (A : CaseSort genSignature.Base) : ∃ X, TestClass A X :=
  ⟨inputTest (genValue A) false, genValue A, false, isValue_genValue A, rfl⟩

/-- **An interface meets the contract for class multiplicity exactly when it refines the star
count, proved** (generated; ledger G1.eqc, given S0.*; the statement `multiplicityContract`): the
contract gives agreement at one test of the class (`testClass_nonempty`), which forces equal star
counts (`multiplicityKernel_holds`); conversely equal star counts give agreement at every test of
the class. Choice: through the class carrier. -/
theorem multiplicityContract_holds : multiplicityContract := by
  refine ⟨testClass_nonempty, fun A B Asel hA ι I => ⟨fun h l l' hl hl' hI => ?_,
    fun h l l' hl hl' hI X hX => ?_⟩⟩
  · obtain ⟨X, hX⟩ := testClass_nonempty A
    exact (multiplicityKernel_holds A B Asel hA l l' hl hl' X hX).mp (h l l' hl hl' hI X hX)
  · exact (multiplicityKernel_holds A B Asel hA l l' hl hl' X hX).mpr (h l l' hl hl' hI)

end Multiplicity

/-! ## Terms: closed matching and principal unifiers -/

section Terms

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

/-- **A substitution's image is a variable only at a variable** (support; ledger S0.pres). No
choice. -/
theorem eq_var_of_subst_eq_var {μ : Nat → Term signature} {t : Term signature} {y : Nat}
    (h : Term.subst μ t = .var y) : ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app head args => exact absurd h (fun h' => by cases h')

/-- **A principal unifier factors every unifier on every term** (support; ledger S0.exec): the
factorisation on the variables, read through `SourceDualDescent.subst_subst`. No choice. -/
theorem principalUnifier_factor {t h : Term signature} {σ τ σ' τ' : Nat → Term signature}
    (hp : PrincipalUnifier t h σ τ) (he : Term.subst σ' t = Term.subst τ' h) :
    ∃ μ : Nat → Term signature, (∀ u, Term.subst σ' u = Term.subst μ (Term.subst σ u)) ∧
      ∀ u, Term.subst τ' u = Term.subst μ (Term.subst τ u) := by
  obtain ⟨μ, hσ, hτ⟩ := hp.2 σ' τ' he
  refine ⟨μ, fun u => ?_, fun u => ?_⟩ <;> rw [SourceDualDescent.subst_subst] <;>
    exact Term.subst_congr_hasVar _ _ fun x _ => by simp only [hσ, hτ]

/-- **A renamed principal unifier is principal** (support; ledger S0.exec): a permutation of the
variables keeps the unification, and every unifier factors through the renamed one by the inverse
permutation. No choice. -/
theorem principalUnifier_rename {t h : Term signature} {σ τ : Nat → Term signature}
    (hp : PrincipalUnifier t h σ τ) (ρ : VariablePermutation) :
    PrincipalUnifier t h (fun x => Term.rename ρ.forward (σ x))
      (fun y => Term.rename ρ.forward (τ y)) := by
  refine ⟨?_, fun σ' τ' he => ?_⟩
  · rw [← SourceDualDescent.rename_subst, ← SourceDualDescent.rename_subst, hp.1]
  · obtain ⟨μ, hσ, hτ⟩ := hp.2 σ' τ' he
    refine ⟨fun z => μ (ρ.backward z), fun x => ?_, fun y => ?_⟩
    · rw [hσ x, Term.subst_rename]
      exact Term.subst_congr_hasVar _ _ fun z _ => by simp only [ρ.leftInv]
    · rw [hτ y, Term.subst_rename]
      exact Term.subst_congr_hasVar _ _ fun z _ => by simp only [ρ.leftInv]

end Terms

/-! ## 3. The bridge and the block of a principal case -/

section Blocks

variable {A B C : CaseSort genSignature.Base} {l m : Cases}

/-- **A typed guard's closed sorted instances are its block** (support; ledger S0.pres): a closed
sorted instance is a closed value it matches, and a closed value it matches is a closed sorted
instance (`instanceSet_of_unifiable`). No choice. -/
theorem instanceSet_iff_blockOf {Γ : SortCtx genSignature} {g w : Term signature}
    (hg : InT genSignature Γ B g) : InstanceSet genSignature Γ g w ↔ blockOf B g w := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨isValue_subst_of_closedSorted hθ hg, θ, Term.var, by rw [Term.subst_var]⟩
  · rintro ⟨hw, hu⟩
    exact instanceSet_of_unifiable isValue_genValue hg hw hu.symm

/-- **The bridge, proved** (generated; ledger G1.comp, given S0.*; the statement `blockBridge`):
#570's `outputMeetsSemantic` for the family of the one guard `g'ⱼ`, typed at `B` under its case's
context, whose closed sorted instances are its block (`instanceSet_iff_blockOf`). Choice: through
`caseConditions_of_inFragment`. -/
theorem blockBridge_holds : blockBridge := by
  intro A B C l m hl hm p hp q hq
  obtain ⟨Γ, hgq, -⟩ := (caseConditions_of_inFragment hm).typed q hq
  have hws : WellSortedFamily genSignature B [(Γ, q.1)] := fun g hg => by
    rw [List.mem_singleton.mp hg]
    exact hgq
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  have h := outputMeetsSemantic_holds A B l hl [(Γ, q.1)] hws k 0
  constructor
  · intro hu
    obtain ⟨p', h', hk', h0, v, w, hv, hvw, hw⟩ := h.mp ⟨p, (Γ, q.1), hk, rfl, hu⟩
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    obtain rfl := Option.some.inj h0
    exact ⟨v, hv, w, hvw, (instanceSet_iff_blockOf hgq).mp hw⟩
  · rintro ⟨v, hv, w, hvw, hw⟩
    obtain ⟨p', h', hk', h0, hu⟩ :=
      h.mpr ⟨p, (Γ, q.1), hk, rfl, v, w, hv, hvw, (instanceSet_iff_blockOf hgq).mpr hw⟩
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    obtain rfl := Option.some.inj h0
    exact hu

/-- **The block of a principal case, proved** (generated; ledger G1.comp, given S0.*; the statement
`principalBlock`): an instance `θσgₖ` of `σgₖ` is the instance `(θ ∘ σ)gₖ` of `gₖ`, which `f` sends
to `(θ ∘ σ)tₖ = (θ ∘ τ)g'ⱼ`, a closed value in `⟦g'ⱼ⟧`; conversely a value `αgₖ` that `f` sends to
`βg'ⱼ` has `f`'s value `αtₖ` (`R_f` functional), so `(α, β)` unifies `tₖ` and `g'ⱼ` and factors
through `(σ, τ)`, which makes the value an instance of `σgₖ`. The typed grounding enters through
`functionOf_of_matched`. Choice: through `caseConditions_of_inFragment`. -/
theorem principalBlock_holds : principalBlock := by
  intro A B C l m hl hm p hp q hq σ τ hpu
  funext x
  apply propext
  constructor
  · rintro ⟨hx, hu⟩
    obtain ⟨θ, hθ⟩ := (unifiable_iff_subst (ground_of_isValue hx)).mp hu
    have h1 : Term.subst (fun z => Term.subst θ (σ z)) p.1 = x := by
      rw [← SourceDualDescent.subst_subst]
      exact hθ
    have hfx := functionOf_of_matched hl hx hp h1
    have hy := ((valueFunction_arrowRel hl).1 _ _ hfx).2
    refine ⟨⟨hx, (unifiable_iff_subst (ground_of_isValue hx)).mpr ⟨_, h1⟩⟩, _, hfx, hy,
      (unifiable_iff_subst (ground_of_isValue hy)).mpr ⟨fun z => Term.subst θ (τ z), ?_⟩⟩
    rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, hpu.1]
  · rintro ⟨⟨hx, hu⟩, y, hxy, hy, hyu⟩
    obtain ⟨α, hα⟩ := (unifiable_iff_subst (ground_of_isValue hx)).mp hu
    obtain ⟨β, hβ⟩ := (unifiable_iff_subst (ground_of_isValue hy)).mp hyu
    have hy' : y = Term.subst α p.2 :=
      (valueFunction_arrowRel hl).2.2 x y _ hxy (functionOf_of_matched hl hx hp hα)
    obtain ⟨μ, hμ, -⟩ := principalUnifier_factor hpu (hy'.symm.trans hβ.symm)
    exact ⟨hx, (unifiable_iff_subst (ground_of_isValue hx)).mpr ⟨μ, (hμ p.1).symm.trans hα⟩⟩

end Blocks

/-! ## The stars of every composite, by D-3's Lemma A -/

section Stars

variable {A B C : CaseSort genSignature.Base} {l m : Cases}

/-- The typing of three atoms `[A, B, C]` (a private helper; `CaseTyped.ArrowQuotientProofs`
reads the base's composition at the same typing). -/
private abbrev typing3 (A B C : CaseSort genSignature.Base) :
    Nat → Option (CaseSort genSignature.Base) :=
  fun n => [A, B, C][n]?

/-- **A presentation has no pad** (support; ledger S0.sequent): every ray of `caseStars l` is a
site ray, so none is plain. No choice. -/
theorem not_plain_of_rayRef_caseStars {k p : Nat} {x : Term signature}
    (h : (caseStars l).rayRef k p = some x) : ¬ PlainTerm x := by
  obtain ⟨q, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_caseStars.mp h <;>
    exact LocalisedStellar.siteRay_not_plain

/-- **A presentation is a per-star arrow with a star** (support; ledger S0.sequent): an arrow of the
fragment at `A → B`, read at atoms `a` and `b` typed `A` and `B`, is R_c-shaped there
(`caseArrow_arrowTyping_iff`). Choice: through `caseConditions_of_inFragment`. -/
theorem perStarArrow_caseStars {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some A) (hb : κ b = some B) (hl : InFragment A B l) :
    PerStarArrow κ a b (caseStars l) ∧ ∃ k, (caseStars l k).isSome = true :=
  ⟨perStarArrow_of_rcShaped ha ((caseArrow_arrowTyping_iff ha hb).mpr hl).1.toRcShaped,
    0, occurs_caseStars.mpr (List.length_pos_iff.mpr (caseConditions_of_inFragment hl).nonempty)⟩

/-- **D-3's solvable pairs of two presentations are the unifiable pairs** (support; ledger
S0.exec): the cut's equations through the wire read `l`'s output and `m`'s guard. No choice. -/
theorem solvablePair_caseStars_iff {k j : Nat} :
    SolvablePair (caseStars l) (caseStars m) k j ↔ UnifiablePair l m (k, j) := by
  constructor
  · rintro ⟨q₁, t, q₂, u, h₁, h₂, hu⟩
    obtain ⟨p, hp, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp h₁
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    obtain ⟨q, hq, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_caseStars.mp h₂
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
      exact ⟨p, q, hp, hq, hu⟩
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
  · rintro ⟨p, q, hp, hq, hu⟩
    exact ⟨1, p.2, 0, q.1, rayRef_caseStars.mpr ⟨p, hp, .inr ⟨rfl, rfl⟩⟩,
      rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩, hu⟩

/-- **A star of the arrow shape with only two site rays is a variant of DT's star** (support; ledger
S0.sequent): its `+` ray at the input and its `−` ray at the output, one of each
(`StarShape.uniq`), and no other ray. No choice. -/
theorem groundStar_variant_of_rays {s : RawStar signature} {G T : Term signature}
    (hsh : StarShape (rootSite 0) [rootSite 1] s)
    (hr : ∀ i, s.2 i = LocalisedStellar.siteRay true (rootSite 0) G ∨
      s.2 i = LocalisedStellar.siteRay false (rootSite 1) T) :
    (groundStar G T).Variant s := by
  obtain ⟨j₀, π₀, h₀⟩ := hsh.input
  obtain ⟨j₁, t₁, h₁⟩ := hsh.output (rootSite 1) (List.mem_singleton.mpr rfl)
  have e₀ : s.2 j₀ = LocalisedStellar.siteRay true (rootSite 0) G := by
    rcases hr j₀ with h | h
    · exact h
    · rw [h] at h₀
      exact absurd (LocalisedStellar.siteRay_inj h₀).1 (by decide)
  have e₁ : s.2 j₁ = LocalisedStellar.siteRay false (rootSite 1) T := by
    rcases hr j₁ with h | h
    · rw [h] at h₁
      exact absurd (LocalisedStellar.siteRay_inj h₁).1 (by decide)
    · exact h
  have hne : j₁ ≠ j₀ := fun h => by
    rw [h, e₀] at e₁
    exact absurd (LocalisedStellar.siteRay_inj e₁).1 (by decide)
  have hcov : ∀ j, j ≠ j₀ → j = j₁ := fun j hj => by
    rcases hr j with h | h
    · exact absurd (hsh.uniq h e₀) hj
    · exact hsh.uniq h e₁
  refine ⟨⟨fun i => if i.val = 0 then j₀ else j₁,
    fun j => if j = j₀ then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩, fun i => ?_,
    fun j => ?_⟩, VariablePermutation.identity, fun i => ?_⟩
  · have hi : i.val < 2 := i.isLt
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      exact Fin.ext h0.symm
    · simp only [h0, ↓reduceIte, hne]
      exact Fin.ext (by show 1 = i.val; omega)
  · by_cases h0 : j = j₀
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      exact (hcov j h0).symm
  · show Term.rename id (if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) G
        else LocalisedStellar.siteRay false (rootSite 1) T) = s.2 (if i.val = 0 then j₀ else j₁)
    rw [Term.rename_id]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, e₀]
    · rw [ite_eq_right h0, ite_eq_right h0, e₁]

/-- **Every ray of a composite's cut union of two presentations is a site ray** (support; ledger
S0.exec): `f`'s and `g`'s rays, relocated, and the wire's, the factors having no pad
(`compositeUnion_rayRef_cases_perStar`). Choice: through `SiteRelocation.relocate`, in the cut
union. -/
theorem siteRay_of_compositeUnion {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
    {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b (caseStars l)) (hg : PerStarArrow κ b c (caseStars m)) {k p : Nat}
    {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ (caseStars l) (caseStars m)).rayRef k p = some x) :
    ∃ (c' : Bool) (ℓ : StableSite) (t : Term signature), x = LocalisedStellar.siteRay c' ℓ t := by
  rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
    ⟨-, ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | ⟨hp, hr⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
      ⟨-, ⟨u, rfl, -⟩ | ⟨s, rfl, -⟩ | ⟨hp, hr⟩⟩
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact absurd hp (not_plain_of_rayRef_caseStars hr)
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · exact absurd hp (not_plain_of_rayRef_caseStars hr)

/-- **The star of one class of a composite** (support; ledger S0.exec; D-3's Lemma A, H's T3 (b)):
for a correct saturated diagram of the composite's cut union through the star `k` of `l` and the
star `j` of `m`, and a principal solution `u` of its equations, the solution at `f`'s and `g`'s
stars is a principal unifier `(σ, τ)` of `tₖ` and `g'ⱼ`, and the output star is a variant of
`[+i(σgₖ), −o(τt'ⱼ)]`. It solves the cut's equations (`composite_solves_iff_perStar`), and every
unifier, with the wire taking the common value, is a solution, so an instance of it
(`LinkDiagram.exists_eq_subst_solutionAt`). The output star's rays are `f`'s input and `g`'s
output under it (`composite_outputRay_cases_perStar`), none plain, every ray of the cut union
being a site ray (`siteRay_of_compositeUnion`). Choice: through the output star's freezing. -/
theorem classStar_principalCase {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
    (hB : κ b = some B) {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b (caseStars l)) (hfne : ∃ k, (caseStars l k).isSome = true)
    (hg : PerStarArrow κ b c (caseStars m)) (hgne : ∃ j, (caseStars m j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (caseStars l) (caseStars m)) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k j : Nat} {w₀ w₂ : Fin δ.graph.vertexCount} (hw₀ : δ.map.vertex w₀ = 4 * k)
    (hw₂ : δ.map.vertex w₂ = 2 * j + 1) :
    ∃ r, PrincipalCase l m (k, j) r ∧
      (groundStar r.1 r.2).Variant (δ.outputStar u (cutSites (.negAtom b) (2, []) (3, []))) := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨v₀, v₁, v₂, k', j', hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have e₀ : w₀ = v₀ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hδ.2
    (show oneCutSlot _ = oneCutSlot _ by rw [hw₀, hv₀, oneCutSlot_arrow, oneCutSlot_arrow])
  have e₂ : w₂ = v₂ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hδ.2
    (show oneCutSlot _ = oneCutSlot _ by rw [hw₂, hv₂, oneCutSlot_second, oneCutSlot_second])
  have hkk : k' = k := by
    rw [e₀, hv₀] at hw₀
    omega
  have hjj : j' = j := by
    rw [e₂, hv₂] at hw₂
    omega
  subst hkk hjj
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨p, hp, -⟩ := caseStars_eq_some.mp hs₁
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨q, hq, -⟩ := caseStars_eq_some.mp hs₂
  have hsolves := fun ξ => composite_solves_iff_perStar (ξ := ξ) hρ hf hfne hg hgne hδ.2 hv₀ hv₁
    hv₂ hcases
  have hout : ∀ q' t, (caseStars l).rayRef k' q' =
      some (LocalisedStellar.siteRay false (rootSite 1) t) → t = p.2 := fun q' t h => by
    obtain ⟨p', hp', ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp h
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      exact (LocalisedStellar.siteRay_inj he).2.2
  have hin : ∀ q' t, (caseStars m).rayRef j' q' =
      some (LocalisedStellar.siteRay true (rootSite 0) t) → t = q.1 := fun q' t h => by
    obtain ⟨q'', hq'', ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp h
    · rw [hq] at hq''
      obtain rfl := Option.some.inj hq''
      exact (LocalisedStellar.siteRay_inj he).2.2
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  -- the principal solution at `f`'s and `g`'s stars is a principal unifier of the pair
  obtain ⟨h₁, h₂⟩ := (hsolves (δ.solutionAt u)).mp (δ.solves_solutionAt u)
  have hunif : Term.subst (δ.solutionAt u v₀) p.2 = Term.subst (δ.solutionAt u v₂) q.1 :=
    (h₁ 1 p.2 (rayRef_caseStars.mpr ⟨p, hp, .inr ⟨rfl, rfl⟩⟩)).trans
      (h₂ 0 q.1 (rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩))
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h21 : v₂ ≠ v₁ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₁, hv₂] at this
    omega
  have hprin : PrincipalUnifier p.2 q.1 (δ.solutionAt u v₀) (δ.solutionAt u v₂) := by
    refine ⟨hunif, fun σ' τ' he => ?_⟩
    let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
      if w = v₀ then σ' else if w = v₁ then fun _ => Term.subst σ' p.2 else τ'
    have hξ0 : ξ v₀ = σ' := ite_eq_left rfl
    have hξ1 : ξ v₁ = fun _ => Term.subst σ' p.2 := by
      show (if v₁ = v₀ then σ' else if v₁ = v₁ then fun _ => Term.subst σ' p.2 else τ') = _
      rw [ite_eq_right h10, ite_eq_left rfl]
    have hξ2 : ξ v₂ = τ' := by
      show (if v₂ = v₀ then σ' else if v₂ = v₁ then fun _ => Term.subst σ' p.2 else τ') = _
      rw [ite_eq_right h20, ite_eq_right h21]
    have hξ : δ.Solves ξ := (hsolves ξ).mpr ⟨fun q' t ht => by
        rw [hout q' t ht, hξ0, hξ1]
        rfl, fun q' t ht => by
        rw [hin q' t ht, hξ1, hξ2]
        exact he⟩
    obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
    exact ⟨μ, fun x => by rw [← hξ0]; exact hμ v₀ x, fun y => by rw [← hξ2]; exact hμ v₂ y⟩
  -- the output star is `[+i(σgₖ), −o(τt'ⱼ)]`
  have hrays : ∀ i, (δ.outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 i =
      LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) p.1) ∨
      (δ.outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 i =
        LocalisedStellar.siteRay false (rootSite 1) (Term.subst (δ.solutionAt u v₂) q.2) := by
    intro i
    rw [LinkDiagram.outputStar_apply]
    have hmem := δ.freePortAt_mem u (cutSites (.negAtom b) (2, []) (3, [])) i
    rcases composite_outputRay_cases_perStar hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂
      hcases hmem with ⟨π, -, hπ, he⟩ | ⟨s, -, hs, he⟩ | hpl
    · refine .inl (he.trans ?_)
      obtain ⟨p', hp', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_caseStars.mp hπ
      · rw [hp] at hp'
        obtain rfl := Option.some.inj hp'
        rw [(LocalisedStellar.siteRay_inj he').2.2]
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · refine .inr (he.trans ?_)
      obtain ⟨q', hq', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_caseStars.mp hs
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
      · rw [hq] at hq'
        obtain rfl := Option.some.inj hq'
        rw [(LocalisedStellar.siteRay_inj he').2.2]
    · exfalso
      rw [composite_outputRay_eq_perStar hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hmem] at hpl
      obtain ⟨c', ℓ, t, ht⟩ := siteRay_of_compositeUnion hρ hf hg (δ.rayRef_starAt _ _)
      rw [ht, LocalisedStellar.subst_siteRay] at hpl
      exact LocalisedStellar.siteRay_not_plain hpl
  exact ⟨_, ⟨p, q, _, _, hp, hq, hprin, rfl⟩, groundStar_variant_of_rays
    (composite_starShape_perStar hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁) hrays⟩

/-- **Every composite of two arrows of the fragment, star by star** (support; ledger S0.exec; D-3's
Lemma A): for every composite `E` of `l : A → B` and `m : B → C`, at every cut atom, execution and
relocation, the pair of stars that each occurrence's class passes through is a bijection from the
occurrences onto the unifiable pairs (`composite_execution_pairs_perStar`, with
`solvablePair_caseStars_iff`); and each occurrence's star is a variant of `[+i(σgₖ), −o(τt'ⱼ)]` for
a principal unifier `(σ, τ)` of its pair (`classStar_principalCase`). Read at the typing of three
atoms `[A, B, C]` and the atom `1` (`compositeExecution_cutAtom`). Choice: through
`CompositeExecution` and the occurrences' pairs. -/
theorem composite_occurrences (hl : InFragment A B l) (hm : InFragment B C m) {b : Nat}
    {E : RawConstellation signature} (hE : CompositeExecution b (caseStars l) (caseStars m) E) :
    ∃ pair : E.Occurrence → Nat × Nat,
      (∀ o o', pair o = pair o' → o = o') ∧
      (∀ kj, UnifiablePair l m kj ↔ ∃ o, pair o = kj) ∧
      ∀ o, ∃ r, PrincipalCase l m (pair o) r ∧ (E.starAt o).Variant (groundStar r.1 r.2) := by
  obtain ⟨ρ₀, ρ₁, hρ, hW⟩ := (compositeExecution_cutAtom b 1 _ _ E).mp hE
  obtain ⟨hf, hfne⟩ := perStarArrow_caseStars (κ := typing3 A B C) (a := 0) (b := 1) rfl rfl hl
  obtain ⟨hg, hgne⟩ := perStarArrow_caseStars (κ := typing3 A B C) (a := 1) (b := 2) rfl rfl hm
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hW
  obtain ⟨pair, hpv, hinj, hsolv, -⟩ := composite_execution_pairs_perStar (c := 2) (C := C) hρ
    rfl hf hfne rfl hg hgne rfl hcs hiso hcov hvar
  refine ⟨pair, hinj, fun kj => ?_, fun o => ?_⟩
  · rw [show kj = (kj.1, kj.2) from rfl, ← solvablePair_caseStars_iff]
    exact hsolv kj.1 kj.2
  · obtain ⟨u, hu⟩ := hvar o
    obtain ⟨w₀, w₂, hw₀, hw₂⟩ := hpv o
    obtain ⟨r, hr, hv⟩ := classStar_principalCase (show typing3 A B C 1 = some B from rfl) hρ hf
      hfne hg hgne (hcs o) u hw₀ hw₂
    exact ⟨r, hr, hu.trans hv.symm⟩

end Stars

/-! ## The presentations of a composite -/

section Presentations

variable {A B C : CaseSort genSignature.Base} {l m : Cases}

/-- A variant as data (a private helper). -/
private noncomputable def variantMapOf {s s' : RawStar signature} (h : s.Variant s') :
    s.VariantMap s' :=
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h)⟩

/-- **Two lists of stars that are variants position by position present one constellation**
(support; ledger S0.interface): the identity on the positions, and at each a variant. Choice:
the variants are chosen. -/
theorem presentationEquivalent_ofList_of_variants {L L' : List (RawStar signature)}
    (hlen : L.length = L'.length)
    (h : ∀ i (hi : i < L.length) (hi' : i < L'.length), L[i].Variant L'[i]) :
    (RawConstellation.ofList L).PresentationEquivalent (RawConstellation.ofList L') := by
  have hf : ∀ o : (RawConstellation.ofList L).Occurrence,
      (RawConstellation.ofList L' o.val).isSome :=
    fun o => RawConstellation.ofList_isSome_iff.mpr
      (by rw [← hlen]; exact RawConstellation.ofList_isSome_iff.mp o.property)
  have hb : ∀ o : (RawConstellation.ofList L').Occurrence,
      (RawConstellation.ofList L o.val).isSome :=
    fun o => RawConstellation.ofList_isSome_iff.mpr
      (by rw [hlen]; exact RawConstellation.ofList_isSome_iff.mp o.property)
  exact ⟨⟨⟨fun o => ⟨o.val, hf o⟩, fun o => ⟨o.val, hb o⟩, fun _ => rfl, fun _ => rfl⟩, fun o =>
    ((RawStar.VariantMap.ofEq (RawConstellation.ofList_starAt o)).trans
      (variantMapOf (h _ _ _))).trans
      (RawStar.VariantMap.ofEq (RawConstellation.ofList_starAt (⟨o.val, hf o⟩ :
        (RawConstellation.ofList L').Occurrence))).symm⟩⟩

/-- **The star of a presentation at an occurrence** (support; ledger S0.sequent). No choice. -/
theorem starAt_caseStars {n : Cases} (o : (caseStars n).Occurrence) :
    (caseStars n).starAt o = groundStar (n[o.val]'(occurs_caseStars.mp o.property)).1
      (n[o.val]'(occurs_caseStars.mp o.property)).2 :=
  starAt_of_eq_some (caseStars_eq_some.mpr ⟨_, List.getElem?_eq_getElem _, rfl⟩)

/-- **The positions of a presentation are its occurrences** (support; ledger S0.sequent). No
choice. -/
def positionsOccurrences (n : Cases) : IndexBijection (Fin n.length) (caseStars n).Occurrence where
  forward i := ⟨i.val, occurs_caseStars.mpr i.isLt⟩
  backward o := ⟨o.val, occurs_caseStars.mp o.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

/-- **A typed star, through a variant, types DT's star** (support; ledger S0.universe): a variant
renames the rays under one permutation, so the guard and the output of `[+i(g), −o(t)]` are typed
under the renamed context (`RayTyped.rename`). No choice. -/
theorem rayTyped_of_variant {L : Location genSignature} {s : RawStar signature}
    {g t : Term signature} (hs : StarTyped genSignature L s) (hv : s.Variant (groundStar g t)) :
    ∃ Γ, RayTyped genSignature L Γ (LocalisedStellar.siteRay true (rootSite 0) g) ∧
      RayTyped genSignature L Γ (LocalisedStellar.siteRay false (rootSite 1) t) := by
  obtain ⟨Γ, hΓ⟩ := hs
  obtain ⟨π, ρ, hρ⟩ := hv
  have e₀ : Term.rename ρ.forward (s.2 (π.backward ⟨0, Nat.zero_lt_two⟩)) =
      LocalisedStellar.siteRay true (rootSite 0) g :=
    (hρ _).trans (congrArg (groundStar g t).2 (π.rightInv _))
  have e₁ : Term.rename ρ.forward (s.2 (π.backward ⟨1, Nat.one_lt_two⟩)) =
      LocalisedStellar.siteRay false (rootSite 1) t :=
    (hρ _).trans (congrArg (groundStar g t).2 (π.rightInv _))
  exact ⟨_, e₀ ▸ (hΓ _).rename ρ, e₁ ▸ (hΓ _).rename ρ⟩

/-- **The occurrences of a composite as unifiable pairs** (support; ledger S0.exec): the bijection
of `composite_occurrences`, inverted by choice. -/
private noncomputable def pairsBijection {E : RawConstellation signature}
    {pair : E.Occurrence → Nat × Nat} (hinj : ∀ o o', pair o = pair o' → o = o')
    (hun : ∀ kj, UnifiablePair l m kj ↔ ∃ o, pair o = kj) :
    IndexBijection E.Occurrence {kj : Nat × Nat // UnifiablePair l m kj} where
  forward o := ⟨pair o, (hun _).mpr ⟨o, rfl⟩⟩
  backward kj := Classical.choose ((hun kj.1).mp kj.2)
  leftInv o := hinj _ _ (Classical.choose_spec ((hun (pair o)).mp ((hun _).mpr ⟨o, rfl⟩)))
  rightInv kj := Subtype.ext (Classical.choose_spec ((hun kj.1).mp kj.2))

/-- **Every presentation of a composite has the principal cases, one per unifiable pair**
(support; ledger S0.exec): an equivalence of presentations renames each star of the composite, a
variant of `[+i(σgₖ), −o(τt'ⱼ)]` (`composite_occurrences`), and a renamed principal unifier is
principal (`principalUnifier_rename`); its occurrences are the presentation's positions
(`positionsOccurrences`). Choice: through `composite_occurrences` and the bijections. -/
theorem presents_principalCases (hl : InFragment A B l) (hm : InFragment B C m) {b : Nat}
    {E : RawConstellation signature} (hE : CompositeExecution b (caseStars l) (caseStars m) E)
    {n : Cases} (hn : Presents E n) :
    ∃ π : IndexBijection (Fin n.length) {kj : Nat × Nat // UnifiablePair l m kj},
      ∀ i : Fin n.length, PrincipalCase l m (π.forward i).1 n[(i : Nat)] := by
  obtain ⟨pair, hinj, hun, hcase⟩ := composite_occurrences hl hm hE
  obtain ⟨e⟩ := hn
  refine ⟨((positionsOccurrences n).trans e.occurrence.symm).trans (pairsBijection hinj hun),
    fun i => ?_⟩
  let o := e.occurrence.backward ((positionsOccurrences n).forward i)
  obtain ⟨r, ⟨p, q, σ, τ, hp, hq, hpu, rfl⟩, hv⟩ := hcase o
  have hvn : (groundStar n[(i : Nat)].1 n[(i : Nat)].2).Variant
      (groundStar (Term.subst σ p.1) (Term.subst τ q.2)) := by
    have h₁ := (e.star o).variant
    rw [e.occurrence.rightInv, starAt_caseStars] at h₁
    exact h₁.symm.trans hv
  obtain ⟨ρ, h₁, h₂⟩ := starEntry_eq_iff.mp (Quotient.sound hvn.symm :
    starEntry (Term.subst σ p.1, Term.subst τ q.2) = starEntry n[(i : Nat)])
  refine ⟨p, q, _, _, hp, hq, principalUnifier_rename hpu ρ, ?_⟩
  rw [← SourceDualDescent.rename_subst, ← SourceDualDescent.rename_subst]
  exact Prod.ext h₁.symm h₂.symm

/-- **A unifiable pair at each closed value** (support; ledger S0.exec): a closed value `c` of `A`
is in the block of some case of `l`, and `f c` in the block of some case of `m`; their output and
guard unify (`blockBridge_holds`). Choice: through `caseConditions_of_inFragment`. -/
theorem exists_unifiablePair (hl : InFragment A B l) (hm : InFragment B C m) {c : Term signature}
    (hc : IsValue genSignature A c) :
    ∃ (k j : Nat) (p q : Term signature × Term signature), l[k]? = some p ∧ m[j]? = some q ∧
      LocalisedStellar.Unifiable p.2 q.1 ∧ blockOf A p.1 c ∧
      ∃ y, functionOf A B l c y ∧ blockOf B q.1 y := by
  obtain ⟨p, hp, hpu⟩ := (caseConditions_of_inFragment hl).exhaustive c hc
  obtain ⟨y, hy⟩ := (valueFunction_arrowRel hl).2.1 c hc
  have hyv := ((valueFunction_arrowRel hl).1 c y hy).2
  obtain ⟨q, hq, hqu⟩ := (caseConditions_of_inFragment hm).exhaustive y hyv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  exact ⟨k, j, p, q, hk, hj, (blockBridge_holds A B C l m hl hm p hp q hq).mpr
    ⟨c, ⟨hc, hpu⟩, y, hy, hyv, hqu⟩, ⟨hc, hpu⟩, y, hy, hyv, hqu⟩

/-- **Every presentation of a composite is in the fragment** (support; ledger S0.sequent): its
cases are principal cases, one per unifiable pair (`presents_principalCases`), so
- *nonempty*: a closed value of `A` gives a unifiable pair (`exists_unifiablePair`);
- *typed*: the composite is typed (Lemma A, `composite_arrowTyping`), and each case is a renamed
  star of it (`rayTyped_of_variant`);
- *determinate*: a variable of `τt'ⱼ` is one of `τg'ⱼ = σtₖ`, so of `σgₖ`, the factors being
  determinate;
- *disjoint*: two typed guards that unify share a closed instance (`exists_commonInstance`), which
  would lie in two blocks `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧` (`principalBlock_holds`) of distinct pairs, against the
  factors' disjoint guards;
- *exhaustive*: a closed value lies in the block of its pair's case.
Choice: through `composite_occurrences` and `caseConditions_of_inFragment`. -/
theorem inFragment_of_presents (hl : InFragment A B l) (hm : InFragment B C m) {b : Nat}
    {E : RawConstellation signature} (hE : CompositeExecution b (caseStars l) (caseStars m) E)
    {n : Cases} (hn : Presents E n) : InFragment A C n := by
  obtain ⟨π, hπ⟩ := presents_principalCases hl hm hE hn
  have hcl := caseConditions_of_inFragment hl
  have hcm := caseConditions_of_inFragment hm
  have hEC := (composite_arrowTyping hl hm ((compositeExecution_cutAtom b 1 _ _ E).mp hE)).1
  -- the case at the position of a unifiable pair
  have hpos : ∀ (k j : Nat) (p q : Term signature × Term signature), l[k]? = some p →
      m[j]? = some q → LocalisedStellar.Unifiable p.2 q.1 →
      ∃ i : Fin n.length, ∃ σ τ, PrincipalUnifier p.2 q.1 σ τ ∧
        n[(i : Nat)] = (Term.subst σ p.1, Term.subst τ q.2) := fun k j p q hp hq hu => by
    let i := π.backward ⟨(k, j), p, q, hp, hq, hu⟩
    obtain ⟨p', q', σ, τ, hp', hq', hpu, hr⟩ := hπ i
    rw [π.rightInv] at hp' hq'
    rw [hp] at hp'
    rw [hq] at hq'
    obtain rfl := Option.some.inj hp'
    obtain rfl := Option.some.inj hq'
    exact ⟨i, σ, τ, hpu, hr⟩
  -- every case is typed, as a renamed star of the composite
  have htyped : ∀ r ∈ n, ∃ Γ : SortCtx genSignature,
      InT genSignature Γ A r.1 ∧ InT genSignature Γ C r.2 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨e⟩ := hn
    let o := e.occurrence.backward ((positionsOccurrences n).forward ⟨i, hi⟩)
    have hv := (e.star o).variant
    rw [e.occurrence.rightInv, starAt_caseStars] at hv
    obtain ⟨Γ, h₀, h₁⟩ := rayTyped_of_variant
      (hEC.1.typed o.val _ (Option.some_get o.property).symm) hv
    exact ⟨Γ, inT_of_rayTyped (arrowLocation_sortAt_input.trans rfl) h₀,
      inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) h₁⟩
  refine inFragment_of_caseConditions ⟨?_, htyped, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨k, j, p, q, hp, hq, hu, -⟩ := exists_unifiablePair hl hm (isValue_genValue A)
    obtain ⟨i, -⟩ := hpos k j p q hp hq hu
    have := i.isLt
    simp only [h0, List.length_nil] at this
    exact Nat.not_lt_zero _ this
  · intro r hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨p, q, σ, τ, hp, hq, hpu, hr'⟩ := hπ ⟨i, hi⟩
    rw [hr'] at hx ⊢
    obtain ⟨z, hz, hxz⟩ := FreeTermLifts.hasVar_subst.mp hx
    have hz' := hcm.determinate q (List.mem_of_getElem? hq) z hz
    have h1 : (Term.subst τ q.1).HasVar x := FreeTermLifts.hasVar_subst.mpr ⟨z, hz', hxz⟩
    rw [← hpu.1] at h1
    obtain ⟨w, hw, hxw⟩ := FreeTermLifts.hasVar_subst.mp h1
    exact FreeTermLifts.hasVar_subst.mpr
      ⟨w, hcl.determinate p (List.mem_of_getElem? hp) w hw, hxw⟩
  · intro i i' r r' hi hi' hne hu
    obtain ⟨hi₀, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hi₀', rfl⟩ := List.getElem?_eq_some_iff.mp hi'
    obtain ⟨Γ, hΓ, -⟩ := htyped _ (List.getElem_mem hi₀)
    obtain ⟨Γ', hΓ', -⟩ := htyped _ (List.getElem_mem hi₀')
    obtain ⟨v, -, hv, hv'⟩ := exists_commonInstance hΓ hΓ' hu
    have hb := (instanceSet_iff_blockOf hΓ).mp hv
    have hb' := (instanceSet_iff_blockOf hΓ').mp hv'
    obtain ⟨p, q, σ, τ, hp, hq, hpu, hr⟩ := hπ ⟨i, hi₀⟩
    obtain ⟨p', q', σ', τ', hp', hq', hpu', hr'⟩ := hπ ⟨i', hi₀'⟩
    rw [hr, principalBlock_holds A B C l m hl hm p (List.mem_of_getElem? hp) q
      (List.mem_of_getElem? hq) σ τ hpu] at hb
    rw [hr', principalBlock_holds A B C l m hl hm p' (List.mem_of_getElem? hp') q'
      (List.mem_of_getElem? hq') σ' τ' hpu'] at hb'
    obtain ⟨⟨hvA, hvu⟩, y, hvy, hy, hyu⟩ := hb
    obtain ⟨⟨-, hvu'⟩, y', hvy', -, hyu'⟩ := hb'
    have hpair : (π.forward ⟨i, hi₀⟩).1 ≠ (π.forward ⟨i', hi₀'⟩).1 := fun h =>
      hne (congrArg Fin.val (π.forward_injective (Subtype.ext h)))
    obtain ⟨α, hα⟩ := (unifiable_iff_subst (ground_of_isValue hvA)).mp hvu
    obtain ⟨α', hα'⟩ := (unifiable_iff_subst (ground_of_isValue hvA)).mp hvu'
    by_cases hk : (π.forward ⟨i, hi₀⟩).1.1 = (π.forward ⟨i', hi₀'⟩).1.1
    · have hj : (π.forward ⟨i, hi₀⟩).1.2 ≠ (π.forward ⟨i', hi₀'⟩).1.2 := fun h =>
        hpair (Prod.ext hk h)
      have hyy : y' = y := (valueFunction_arrowRel hl).2.2 v y' y hvy' hvy
      rw [hyy] at hyu'
      obtain ⟨β, hβ⟩ := (unifiable_iff_subst (ground_of_isValue hy)).mp hyu
      obtain ⟨β', hβ'⟩ := (unifiable_iff_subst (ground_of_isValue hy)).mp hyu'
      exact hcm.disjoint _ _ q q' hq hq' hj ⟨β, β', hβ.trans hβ'.symm⟩
    · exact hcl.disjoint _ _ p p' hp hp' hk ⟨α, α', hα.trans hα'.symm⟩
  · intro c hc
    obtain ⟨k, j, p, q, hp, hq, hu, hcp, hcy⟩ := exists_unifiablePair hl hm hc
    obtain ⟨i, σ, τ, hpu, hr⟩ := hpos k j p q hp hq hu
    have hb : blockOf A (Term.subst σ p.1) c := by
      rw [principalBlock_holds A B C l m hl hm p (List.mem_of_getElem? hp) q
        (List.mem_of_getElem? hq) σ τ hpu]
      exact ⟨hcp, hcy⟩
    exact ⟨n[(i : Nat)], List.getElem_mem i.isLt, by rw [hr]; exact hb.2⟩

/-- **A composite has a presentation** (support; ledger S0.interface): it has finite support
(Lemma A, `composite_arrowTyping`), so it presents the list of its stars in the order of their
indices (`presentationEquivalent_ofList`), and each star is a variant of a principal case's
(`composite_occurrences`). Choice: the cases are chosen. -/
theorem exists_presents (hl : InFragment A B l) (hm : InFragment B C m) {b : Nat}
    {E : RawConstellation signature} (hE : CompositeExecution b (caseStars l) (caseStars m) E) :
    ∃ n, Presents E n := by
  obtain ⟨pair, -, -, hcase⟩ := composite_occurrences hl hm hE
  obtain ⟨N, hN⟩ :=
    (composite_arrowTyping hl hm ((compositeExecution_cutAtom b 1 _ _ E).mp hE)).1.1.support
  let caseAt : Nat → Term signature × Term signature := fun k =>
    if h : (E k).isSome then Classical.choose (hcase ⟨k, h⟩) else (X, X)
  let enum := (List.range N).filter fun k => (E k).isSome
  have hmem : ∀ k ∈ enum, (E k).isSome = true := fun k hk => by
    have := (List.mem_filter.mp hk).2
    simpa using this
  obtain ⟨e₁⟩ := presentationEquivalent_ofList hN
  obtain ⟨e₂⟩ := presentationEquivalent_ofList_of_variants
    (L := enum.map fun k => (E k).getD blankStar)
    (L' := (enum.map caseAt).map fun p => groundStar p.1 p.2)
    (by simp only [List.length_map]) (fun i hi hi' => by
      have hie : i < enum.length := by simpa using hi
      simp only [List.getElem_map]
      have hk := hmem enum[i] (List.getElem_mem hie)
      have hcase' := Classical.choose_spec (hcase ⟨enum[i], hk⟩)
      have hstar : (E enum[i]).getD blankStar = E.starAt ⟨enum[i], hk⟩ := by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
        rw [starAt_of_eq_some (o := ⟨enum[i], hk⟩) hs, hs, Option.getD_some]
      have hcaseAt : caseAt enum[i] = Classical.choose (hcase ⟨enum[i], hk⟩) := dite_eq_left hk
      rw [hstar, hcaseAt]
      exact hcase'.2)
  exact ⟨enum.map caseAt, ⟨e₁.trans e₂⟩⟩

end Presentations

/-! ## 3. The stars of every composite, and the guarded partition's law -/

section Law

/-- **The stars of every composite, proved** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the statement `compositeStars`): existence under `HMGU` (`exists_composite_arrowTyping`);
for every composite a presentation (`exists_presents`); and every presentation is in the fragment
(`inFragment_of_presents`), with the principal cases, one per unifiable pair
(`presents_principalCases`). Choice: through `CompositeExecution`. -/
theorem compositeStars_holds : compositeStars := fun _ _ _ _ _ hl hm =>
  ⟨fun hMGU => exists_composite_arrowTyping hMGU hl hm, fun _ _ hE =>
    ⟨exists_presents hl hm hE, fun _ hn =>
      ⟨inFragment_of_presents hl hm hE hn, presents_principalCases hl hm hE hn⟩⟩⟩

/-- **The guarded partition's composition law, proved** (generated; ledger G1.comp, given S0.* and
S1.wire; the statement `guardedPartitionLaw`): every presentation `n` of a composite is in the
fragment with the principal cases (`compositeStars_holds`).
- *The function*: a pair of `R_n` is `θ` of a principal case `(σgₖ, τt'ⱼ)`, so `(θ ∘ σ)` matches
  `gₖ` and `(θ ∘ τ)` matches `g'ⱼ` at `(θ ∘ σ)tₖ = (θ ∘ τ)g'ⱼ`; conversely two matched cases whose
  values meet give a unifier, which factors through the principal case of their pair.
- *The blocks*: each case's block is `⟦gₖ⟧ ∩ f⁻¹⟦g'ⱼ⟧` (`principalBlock_holds`), nonempty
  (`blockBridge_holds`); and every nonempty one is a unifiable pair's, so a case's.
Choice: through `CompositeExecution`. -/
theorem guardedPartitionLaw_holds : guardedPartitionLaw := by
  intro A B C l m hl hm b E hE n hn
  have hnf := inFragment_of_presents hl hm hE hn
  obtain ⟨π, hπ⟩ := presents_principalCases hl hm hE hn
  -- the case at the position of a unifiable pair
  have hpos : ∀ (k j : Nat) (p q : Term signature × Term signature), l[k]? = some p →
      m[j]? = some q → LocalisedStellar.Unifiable p.2 q.1 →
      ∃ i : Fin n.length, ∃ σ τ, PrincipalUnifier p.2 q.1 σ τ ∧
        n[(i : Nat)] = (Term.subst σ p.1, Term.subst τ q.2) := fun k j p q hp hq hu => by
    let i := π.backward ⟨(k, j), p, q, hp, hq, hu⟩
    obtain ⟨p', q', σ, τ, hp', hq', hpu, hr⟩ := hπ i
    rw [π.rightInv] at hp' hq'
    rw [hp] at hp'
    rw [hq] at hq'
    obtain rfl := Option.some.inj hp'
    obtain rfl := Option.some.inj hq'
    exact ⟨i, σ, τ, hpu, hr⟩
  refine Prod.ext (funext fun x => funext fun z => propext ⟨fun h => ?_, fun h => ?_⟩)
    (funext fun β => propext ⟨fun h => ?_, fun h => ?_⟩)
  · -- a pair of the composite's function is a composite of pairs
    obtain ⟨r, hr, θ, h1, h2⟩ := matched_of_functionOf h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨p, q, σ, τ, hp, hq, hpu, hr'⟩ := hπ ⟨i, hi⟩
    rw [hr'] at h1 h2
    dsimp only at h1 h2
    have hx := ((valueFunction_arrowRel hnf).1 x z h).1
    have e1 : Term.subst (fun v => Term.subst θ (σ v)) p.1 = x := by
      rw [← SourceDualDescent.subst_subst]
      exact h1
    have hxy := functionOf_of_matched hl hx (List.mem_of_getElem? hp) e1
    have hy := ((valueFunction_arrowRel hl).1 _ _ hxy).2
    have e2 : Term.subst (fun v => Term.subst θ (τ v)) q.1 =
        Term.subst (fun v => Term.subst θ (σ v)) p.2 := by
      rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, hpu.1]
    have hyz := functionOf_of_matched hm hy (List.mem_of_getElem? hq) e2
    have e3 : Term.subst (fun v => Term.subst θ (τ v)) q.2 = z := by
      rw [← SourceDualDescent.subst_subst]
      exact h2
    rw [e3] at hyz
    exact ⟨_, hxy, hyz⟩
  · -- a composite of pairs is a pair of the composite's function
    obtain ⟨y, hxy, hyz⟩ := h
    obtain ⟨p, hp, α, hα1, hα2⟩ := matched_of_functionOf hxy
    obtain ⟨q, hq, β, hβ1, hβ2⟩ := matched_of_functionOf hyz
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨i, σ, τ, hpu, hr⟩ := hpos k j p q hk hj ⟨α, β, hα2.trans hβ1.symm⟩
    obtain ⟨μ, hμσ, hμτ⟩ := principalUnifier_factor hpu (hα2.trans hβ1.symm)
    have hx := ((valueFunction_arrowRel hl).1 x y hxy).1
    have h' := functionOf_of_matched hnf hx (List.getElem_mem i.isLt) (σ := μ)
      (by rw [hr]; exact (hμσ p.1).symm.trans hα1)
    rw [hr] at h'
    dsimp only at h'
    rwa [← hμτ, hβ2] at h'
  · -- a block of the composite is a nonempty intersection
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨p, q, σ, τ, hp, hq, hpu, hr'⟩ := hπ ⟨i, hi⟩
    refine ⟨blockOf A p.1, blockOf B q.1, ⟨p, List.mem_of_getElem? hp, rfl⟩,
      ⟨q, List.mem_of_getElem? hq, rfl⟩, (blockBridge_holds A B C l m hl hm p
        (List.mem_of_getElem? hp) q (List.mem_of_getElem? hq)).mp ⟨σ, τ, hpu.1⟩, ?_⟩
    rw [hr']
    exact principalBlock_holds A B C l m hl hm p (List.mem_of_getElem? hp) q
      (List.mem_of_getElem? hq) σ τ hpu
  · -- a nonempty intersection is a block of the composite
    obtain ⟨U, V, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hne, rfl⟩ := h
    have hu := (blockBridge_holds A B C l m hl hm p hp q hq).mpr hne
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨i, σ, τ, hpu, hr⟩ := hpos k j p q hk hj hu
    refine ⟨n[(i : Nat)], List.getElem_mem i.isLt, ?_⟩
    rw [hr]
    exact (principalBlock_holds A B C l m hl hm p hp q hq σ τ hpu).symm

/-- **The guarded partition is a congruence for composition, proved** (generated; ledger G1.comp,
given S0.* and S1.wire; the statement `guardedPartitionCongruence`): the law on each side reads the
factors' guarded partitions only. Choice: through `CompositeExecution`. -/
theorem guardedPartitionCongruence_holds : guardedPartitionCongruence := by
  intro A B C l l' m m' hl hl' hm hm' hgl hgm b b' E E' hE hE' n n' hn hn'
  rw [guardedPartitionLaw_holds A B C l m hl hm b E hE n hn,
    guardedPartitionLaw_holds A B C l' m' hl' hm' b' E' hE' n' hn', hgl, hgm]

end Law

end ContextualCuts

end TranscendentalSyntax.MLL.CaseTyped
