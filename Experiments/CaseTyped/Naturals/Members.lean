import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Members

/-!
# R_c⁺ with N: the members of `⊢ A^⊥, B` between types of `M_c^N` (D1-a at N)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `arrowMembersRcShapedNat`, DT's
D1-a at N, one of P3's "base at N, by instance" targets, and the exact membership iff at N. It opens
P3's second proof wave, in the order the reviews of #509 and #518 set (issuecomment-7342955052,
item 7: "First generic D1-a + shaped/exhaustive membership and semantic normalization"; the review
of #518, 6154412543, item 7: "Land named D1-a and exact membership iff at N").

**What it proves.**
- *D1-a at N* (`arrowMembersRcShapedNat_holds`, the target `arrowMembersRcShapedNat`): every member
  of `⊢ A^⊥, B` between types of `M_c^N` is R_c-shaped at the arrows' placement and exhaustive at
  its input.
- *The members are exactly the exhaustive R_c-shaped arrows, at N*
  (`arrowSequent_iff_rcShaped_exhaustiveAt_nat`): D1-a as an iff, at every `κ`, for every
  constellation, on the nose.

Neither needs new mathematics. The base proves both over any sort signature with a value of each
sort (`CaseTyped.Members`' `arrowMembersRcShaped_at` and
`arrowSequent_iff_rcShaped_exhaustiveAt_at`, the signature generalisation of #518), and these are
their instances at N's values `natValue` (`z` at `N`).

**Source contract.** IK report §1.3, ll. 221–222 ("Where finiteness does not enter: D1-a uses closed
points against ∅ and ε"); VIK report §1.4, l. 138 ("None uses the size of a sort"); DT report §1.4,
ll. 168–191, the base's source. Read-only in the Gate 0 notes (reports/IK-final-report.md,
reports/VIK-final-report.md).

**What is not claimed.** That a member is case-defined: a member need not be determinate, and
determinacy up to `≃_c` is semantic determinacy at N (`semanticDeterminacyNat`, proved in
`CaseTyped.Naturals.Normalisation`). The criterion with two test families and the member classes
of `CaseTyped.Members`, which stay at the generated types; its K3 corollaries are stated over a
sort signature there, and are not restated at N. The five composition targets at N are proved in
`CaseTyped.Naturals.Composition`.

**Choices made here.** None: the statements are the base's general forms at `natSignature`.

**Choice.** Both theorems use `Classical.choice`, as the base's general forms do, through IC6 on
R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt_at`). The shape half alone
(`CaseTyped.rcShaped_of_arrowSequent_at`) uses none.

**Ledger** (plan §4). Scope: naturals. Generated here: `arrowMembersRcShapedNat_holds` and
`arrowSequent_iff_rcShaped_exhaustiveAt_nat` (G3.PM, given S0.* and S3.N). The target
`arrowMembersRcShapedNat` (G3.PM) is proved here.

**Imports.** `CaseTyped.Naturals.InternalCompletenessAt`, for N's values (`natValue`,
`isValue_natValue`), and through it the naturals' targets; `CaseTyped.Members`, for D1-a over any
sort signature with a value of each sort (`arrowMembersRcShaped_at`,
`arrowSequent_iff_rcShaped_exhaustiveAt_at`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **`arrowMembersRcShapedNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report
§1.3, ll. 221–222; VIK report §1.4, l. 138): DT's D1-a at N, the base's `arrowMembersRcShaped_at`
with N's values. Every member of `⊢ A^⊥, B` between types of `M_c^N` is R_c-shaped and exhaustive.
-/
theorem arrowMembersRcShapedNat_holds : arrowMembersRcShapedNat :=
  arrowMembersRcShaped_at natSignature isValue_natValue

/-- **The members of `⊢ A^⊥, B` between types of `M_c^N` are exactly its exhaustive R_c-shaped
arrows** (generated; ledger G3.PM, given S0.* and S3.N; DT report l. 173, D1-a as an iff; IK report
§1.3, ll. 221–222): the base's `arrowSequent_iff_rcShaped_exhaustiveAt_at` with N's values, at every
`κ`, for every constellation, on the nose. Not yet `CaseArrow`: determinacy is separate
(`semanticDeterminacyNat`). -/
theorem arrowSequent_iff_rcShaped_exhaustiveAt_nat
    {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
    {A B : CaseSort natSignature.Base} {f : RawConstellation signature}
    (ha : κ a = some A) (hb : κ b = some B) :
    arrowSequent κ a b f ↔ RcShaped κ (arrowPlacement a b) f ∧
      ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) A f :=
  arrowSequent_iff_rcShaped_exhaustiveAt_at isValue_natValue ha hb

end TranscendentalSyntax.MLL.CaseTyped.Naturals
