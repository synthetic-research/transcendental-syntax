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
items 1 and 2 are proved, as stated: the mixed tests' admissibility, the class's containing the
split tests and the typed points against `ε`, and the pole's constancy; the joint forks' semantic
index, and the joint forks at a closed point.**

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

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyMixed`'s, from the review
of #571 (review 7409005871), next work item 1; its source contract is theirs. The facts used: from
#570 (`CaseTyped.ContextualSufficiencyFullProofs`): `testUniverse_familyConsumers` (l. 206). From
R_c⁺: `typeMembers_holds` (`CaseTyped.InternalCompleteness`, l. 627), `universeOne_point` and
`arrowSequentTests_holds` (`CaseTyped.Roles`, ll. 288 and 707), `coPoints_of_shape`
(`CaseTyped.CoPoints`, l. 537), `inT_X` (`CaseTyped.CopyLawExecutions`, l. 583),
`isValue_iff_inT_none` and `sortInhabited_gen` (`CaseTyped.Sorts`, ll. 475 and 961); from R00:
`ErasedEquivalent.refl` (`LocalisedStellar.ErasureCongruence`, l. 621).

**What is not claimed.** Anything beyond the statements proved, over the fragment of list
presentations and the mixed tests in G2′'s normal form. No closure of B1.5 or of C3; nothing about
HoTT, dependent or identity types; nothing at N.

**Choices made here.**
- *The split `[(x : B)]` is stated once* (`isSplit_var`), so that `ε` is a mixed test's co-point.

**Choice.** As the axiom probe reports: `mixedTestAdmissible_holds`, `mixedContains_holds` and
`mixedPoleConstant_holds` use `Classical.choice`, through `typeMembers_holds` and
`coPoints_of_shape`; `isSplit_var` rests on `propext` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`mixedTestAdmissible_holds`, `mixedContains_holds` and `mixedPoleConstant_holds` (G0.roles, given
S0.*); `jointForkSemantic_holds` and `jointForkClosed_holds` (G1.eqc, given S0.*). Support,
proved: the split with one variable guard (S0.sequent); a joint fork's two links and the joint fork
of a matched star (S0.exec). The private helpers have no rows.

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

end ContextualSufficiencyMixed

end TranscendentalSyntax.MLL.CaseTyped
