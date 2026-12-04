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
item 1 is proved, as stated: the mixed tests' admissibility, the class's containing the split tests
and the typed points against `ε`, and the pole's constancy.**

**What it proves.**
- *The test class* (`mixedTestAdmissible_holds`, `isSplit_var`, `mixedContains_holds`,
  `mixedPoleConstant_holds`): `[−i(p)]`, `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers_holds`),
  and an exhaustive disjoint split's consumers are a co-point of `B` (G2′'s (⇐),
  `coPoints_of_shape`), so a mixed test is a test of `⊢ A^⊥, B` (`arrowSequentTests_holds`); every
  arrow of the fragment passes it under `P_sh`. A closed value is a term of `T_A` under the empty
  context, and `[(x : B)]` is an exhaustive disjoint split whose consumer is `ε`.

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
S0.*). Support, proved: the split with one variable guard (S0.sequent). The private helpers have no
rows.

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

end ContextualSufficiencyMixed

end TranscendentalSyntax.MLL.CaseTyped
