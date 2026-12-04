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
namespace `ContextualSufficiencyFullTable`. **Status: `varPointTestAdmissible` is proved, as
stated.**

**What it proves.**
- *The typed points are tests of the sequent* (`varPointTestAdmissible_holds`): `[−i(p)]`,
  `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers_holds`, with `universeOne_point`), and `∅` and `ε`
  are co-points of every type, so `[−i(p)] ⊎ (Q ⊎ ∅)` is a test of `⊢ A^⊥, B`
  (`arrowSequentTests_holds`).

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyFull`'s, from the review of
#557 (review 6177802951), item 5, and the review of #570 (review 6184892318), item 1; their source
contract is theirs. The facts used: from #561 (`CaseTyped.BoundaryTestCensusProofs`):
`coPoints_empty` (l. 1341); from R_c⁺: `typeMembers_holds` (`CaseTyped.InternalCompleteness`,
l. 627), `universeOne_point`, `arrowSequentTests_holds` and `discardStar_coPoints`
(`CaseTyped.Roles`, ll. 288, 707 and 610), `sortInhabited_gen` (`CaseTyped.Sorts`, l. 961) and
`ErasedEquivalent.refl` (`LocalisedStellar.ErasedMatching`).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the typed points with `∅` or `ε`, and selections of both boundary sites' colours. No closure of
B1.5 or of C3; nothing about HoTT, dependent or identity types; nothing at N.

**Choices made here.** None beyond the statements'.

**Choice.** `varPointTestAdmissible_holds` rests on `propext` and `Quot.sound` at most, as the axiom
probe reports.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`varPointTestAdmissible_holds` (G0.roles, given S0.*).

**Imports.** `CaseTyped.ContextualSufficiencyFullProofs`, for #570's lemmas, and through it the
statements, #564's and #566's lemmas and the regime's roles and members. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency

/-- **Every typed point with `∅` or `ε` is a test of the sequent, proved** (generated; ledger
G0.roles, given S0.*; the statement `varPointTestAdmissible`): by `arrowSequentTests`, the point
`[−i(p)]`, `p ∈ T_A`, being a member of `⟦A⟧` (`typeMembers_holds`: a point of `T_A` in the
universe, `universeOne_point`), `∅` a co-point of every type (#561's `coPoints_empty`) and `ε` one
too (`discardStar_coPoints`). No choice. -/
theorem varPointTestAdmissible_holds : varPointTestAdmissible := by
  rintro A B _ ⟨Δ, p, e, hp, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) p, coPointAt e, (typeMembers_holds A (rootSite 0) _).mpr
      ⟨universeOne_point hp, Δ, p, hp, LocalisedStellar.ErasedEquivalent.refl _⟩, ?_, rfl⟩
  cases e with
  | false => exact coPoints_empty B
  | true => exact discardStar_coPoints (sortInhabited_gen B)

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
