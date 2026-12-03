import Experiments.CaseTyped.Naturals.Instances
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.DeterminacyCriterion

/-!
# R_c⁺ with N: the observational normalisation at N, and semantic determinacy

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `semanticDeterminacyNat`, with a
named normalisation in the proof layer, as the reviews of #506 (issuecomment-7339544419, its P1:
"explicitly state semantic determinacy normalization at N (functional exhaustive RcShaped →
freshNormal CaseArrow, same relation and EquivC)"), #509 (issuecomment-7342955052, item 6 (i)) and
#518 (item 7) ask.

**What it proves.**
- *N's singleton sorts* (`natUnitLike`, `oneValueSort_nat_iff`, `not_oneValueSort_nat`,
  `eq_natValue_of_natUnitLike`): the explicit classifier of the one-value types of `M_c^N`, the
  base's structural classifier `unitLikeAt` with `N` itself not a singleton: `1`, and the products
  of singleton types. It is sound and complete: a type of `M_c^N` has at most one closed value iff
  the classifier accepts it. Its filler is `natValue`, at an accepted type `⋆` or a pair of fillers.
- *The normalisation at N, named* (`freshNormalNat`): the base's `freshNormalAt` with N's sort
  oracle `natOracle`, the classifier and the filler. Its properties, in the order the review of
  #509 sets ("Show guard preservation, no fresh output variables, typing and relation preservation
  before obtaining equivalence"): the guards are kept (`rayRef_freshNormalNat_plus_iff`); under the
  criterion `f°` has no fresh output variable, it is determinate (`determinate_freshNormalNat`);
  `f°` is typed (`typed_freshNormalNat`); it has the relation of `f`
  (`arrowRel_freshNormalNat_iff`); it is R_c-shaped (`rcShaped_freshNormalNat`); and then
  `f ≃_c f°` (`equivC_freshNormalNat`).
- *Semantic determinacy at N, with its witness named* (`caseArrow_freshNormalNat`): the normal form
  of an R_c-shaped arrow between types of `M_c^N` that is exhaustive at its input and whose relation
  is functional is a case-defined arrow, with the same relation, `≃_c` to it.
- *The target* (`semanticDeterminacyNat_holds`): `semanticDeterminacyNat`, whose statement stays
  existential; its witness is `freshNormalNat` at the output `(1, [])` and the output type.

None of this is new mathematics at N: each statement is the instance of the base's general form
over a sort signature (`CaseTyped.FreshNormalisation`, `CaseTyped.DeterminacyCriterion`) at N's
oracle, values and classifier. What is N's own is that `N` has two values.

**Source contract.** DT report §1.10, ll. 320–328 (D4; l. 324, "The admissible partner: f° = f with
every one-value fresh variable replaced by its value"; l. 327, "Then R_{f°} = R_f, so f ≃_c f° by
D1-b"), and l. 288 (the one-value sorts); IK report §1.3, ll. 216–229 (A3: "DT's D4 equivalences
hold up to ≃_c"; l. 228, "the one-value sorts are still the products of 1"); VIK report l. 27 and
l. 138 ("None uses the size of a sort"). The reviews of #506 (its P1), #509 (item 6 (i): "Generalize
freshNormal via an explicit constructive singleton-sort classifier and filler (one and products of
singleton sorts; Nat itself is not singleton) … do not use finite value enumeration on N") and #518
(items 5 (ii) and 7). Read-only in the Gate 0 notes (reports/DT-final-report.md,
reports/IK-final-report.md, reports/VIK-final-report.md).

**What is not claimed.**
- That every member of `⊢ A^⊥, B` at N is `≃_c` to a case-defined arrow: the relation must be
  functional. A genuine fresh variable at `N` is not (`CaseTyped.Naturals.NormalisationCalibration`,
  `freshArrow_nat_no_caseArrow`).
- D4's four-way statement or the K3 analogue at N as named theorems: the base's general arms
  (`copyLaw_tfae_at`, `equivC_caseArrow_iff_at`) and K3's general forms
  (`caseArrow_functional_at`, `equivC_caseArrow_iff_member_at`,
  `equivC_caseArrow_iff_member_copyLaw_at`, and `CaseTyped.Members`' for every member) apply at N
  with the data here.
- `parityNoMember`, which uses this target, `arrowsOutOfNat` (A2) and `pmAdequacy`: they are
  proved in P3's third proof wave (`CaseTyped.Naturals.Parity`, `CaseTyped.Naturals.UnaryArrows`,
  `CaseTyped.Naturals.PM`), not here.
- Anything on the nose: `f°` differs from `f` literally where it replaces a variable.

**Choices made here.**
- *The classifier is the base's structural one*, `unitLikeAt natSignature fun _ => false`, rather
  than a recursion of its own: `N` is the one base sort, and it is not a singleton.
- *The filler is `natValue`*, the value function of N's other instances (`caseValue` with `z`): at a
  type the classifier accepts it is the type's only value, `⋆` or a pair of fillers; its values at
  `N` and at sums are never used by the normalisation.
- *The lemmas at the arrows' placement ask no star*: an R_c-shaped arrow there has one
  (`exists_occurs_of_rcShaped`), as the target's hypotheses give.
- *No value of `N` is enumerated*, and no sort is asked to be finite: `N`'s only contribution is
  the two values `z` and `s(z)` that keep it out of the classifier.

**Choice.** `equivC_freshNormalNat`, `caseArrow_freshNormalNat` and `semanticDeterminacyNat_holds`
use `Classical.choice`, as the base's `equivC_freshNormal_at` and `caseArrow_freshNormalAt` do,
through D1-b and IC6. `rcShaped_freshNormalNat` uses it through `exists_occurs_of_rcShaped`. The
classifier and its lemmas, `freshNormalNat`, `rayRef_freshNormalNat_plus_iff`,
`determinate_freshNormalNat`, `typed_freshNormalNat` and `arrowRel_freshNormalNat_iff` use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `determinate_freshNormalNat`,
`arrowRel_freshNormalNat_iff`, `rcShaped_freshNormalNat`, `equivC_freshNormalNat`,
`caseArrow_freshNormalNat` and `semanticDeterminacyNat_holds` (G3.PM, given S0.* and S3.N).
Support: `natUnitLike` and `freshNormalNat` (S3.N), and, proved, `not_oneValueSort_nat` and
`oneValueSort_nat_iff` (S3.N), `eq_natValue_of_natUnitLike` (S0.pres),
`rayRef_freshNormalNat_plus_iff` (S0.sequent) and `typed_freshNormalNat` (S0.universe). The target
`semanticDeterminacyNat` (G3.PM) is proved here.

**Imports.** `CaseTyped.Naturals.Instances`, for N's sort oracle `natOracle`;
`CaseTyped.Naturals.InternalCompletenessAt`, for N's values (`natValue`, `isValue_natValue`); and
`CaseTyped.DeterminacyCriterion`, for semantic determinacy with its witness named over a sort
signature (`caseArrow_freshNormalAt`), and through it `CaseTyped.FreshNormalisation` (the
classifier `unitLikeAt`, `oneValueSort_iff_unitLikeAt`, `freshNormalAt` and its lemmas),
`CaseTyped.FreshVariables` (`OneValueSort`, `FreshOutputsOneValue`) and
`CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## N's singleton sorts: the classifier and the filler -/

/-- **`N` is not a singleton sort** (support; ledger S3.N; the review of #509,
issuecomment-7342955052, item 6 (i): "Nat itself is not singleton"): `z` and `s(z)` are two values
of `N`. No value of `N` is enumerated. -/
theorem not_oneValueSort_nat : ¬ OneValueSort natSignature sortNat := fun h =>
  zeroTerm_ne_succTerm zeroTerm
    (h _ _ isValue_zeroTerm (inTWith_succTerm (V := fun _ _ => False) isValue_zeroTerm))

/-- **N's singleton-sort classifier** (support; ledger S3.N; IK report §1.3, l. 228: "the one-value
sorts are still the products of 1"; the review of #509, item 6 (i): "an explicit constructive
singleton-sort classifier and filler (one and products of singleton sorts; Nat itself is not
singleton)"): the base's structural classifier `unitLikeAt` at N's signature, with `N` itself not a
singleton sort. So `1` is accepted, a product when both factors are, and neither a sum nor `N`.
Its filler is `natValue`, which at an accepted sort is `⋆` or a pair of fillers. -/
def natUnitLike : CaseSort natSignature.Base → Bool :=
  unitLikeAt natSignature fun _ => false

/-- **The one-value types of `M_c^N` are those the classifier accepts** (support; ledger S3.N; IK
report §1.3, l. 228; DT report l. 288): the products of `1`. The base's
`oneValueSort_iff_unitLikeAt` with N's values `natValue`, `N` having two values
(`not_oneValueSort_nat`). So the classifier is sound and complete. No choice. -/
theorem oneValueSort_nat_iff (τ : CaseSort natSignature.Base) :
    OneValueSort natSignature τ ↔ natUnitLike τ = true :=
  oneValueSort_iff_unitLikeAt isValue_natValue
    (fun b => by
      cases b
      exact ⟨fun h => absurd h not_oneValueSort_nat, fun h => nomatch h⟩) τ

/-- **The filler's value of an accepted type is its only value** (support; ledger S0.pres): at a
type that `natUnitLike` accepts, every value is `natValue`'s. -/
theorem eq_natValue_of_natUnitLike {τ : CaseSort natSignature.Base} (h : natUnitLike τ = true)
    {v : Term signature} (hv : IsValue natSignature τ v) : v = natValue τ :=
  (oneValueSort_nat_iff τ).mpr h _ _ hv (isValue_natValue τ)

/-! ## The normalisation at N, named -/

/-- **The observational normalisation `f°` at N** (support; ledger S3.N; DT report §1.10, l. 324:
"f° = f with every one-value fresh variable replaced by its value"; the review of #506,
issuecomment-7339544419, its P1; the review of #509, item 6 (i), "a named normalization in the proof
layer"): the base's `freshNormalAt` with N's sort oracle `natOracle`, its classifier `natUnitLike`
and its filler `natValue`. In each star, a variable of the output payload that occurs in none of the
star's other rays, at a position of a product of `1`s, becomes that type's value; a variable of sort
`N`, of a sum, or of a product with such a factor is kept. -/
def freshNormalNat (o : StableSite) (B : CaseSort natSignature.Base)
    (f : RawConstellation signature) : RawConstellation signature :=
  freshNormalAt natOracle natUnitLike natValue o B f

section Normalisation

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B : CaseSort natSignature.Base} {f : RawConstellation signature}

/-- **Guard preservation at N** (support; ledger S0.sequent; the review of #509, item 6 (i)): the
`+` rays of `f°` are those of `f`, for typed `f`. -/
theorem rayRef_freshNormalNat_plus_iff {L : Location natSignature} {o : StableSite}
    (hT : Typed natSignature L f) {k p : Nat} {ℓ : StableSite} {t : Term signature} :
    (freshNormalNat o B f).rayRef k p = some (LocalisedStellar.siteRay true ℓ t) ↔
      f.rayRef k p = some (LocalisedStellar.siteRay true ℓ t) :=
  rayRef_freshNormal_plus_iff_at natOracle natUnitLike natValue hT

/-- **No fresh output variables at N: under the criterion `f°` is determinate** (generated; ledger
G3.PM, given S0.* and S3.N; DT report §1.10, l. 324; the review of #509, item 6 (i)): if every fresh
output variable of `f` has a one-value type, every case-typed variable of a star of `f°` occurs in
its input payload (B19's determinacy). The base's `determinate_freshNormal_at`, the classifier being
complete (`oneValueSort_nat_iff`). -/
theorem determinate_freshNormalNat (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hfresh : FreshOutputsOneValue natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) (freshNormalNat (rootSite 1) B f) :=
  determinate_freshNormal_at natOracle isValue_natValue
    (fun τ h => (oneValueSort_nat_iff τ).mp h) ha hb hf hfresh

/-- **Typing at N** (support; ledger S0.universe; the review of #509, item 6 (i)): `f°` is typed
where `f` is, at a location where the output `o` has the type `B`. -/
theorem typed_freshNormalNat {L : Location natSignature} {o : StableSite}
    (ho : L.sortAt o = some B) (hT : Typed natSignature L f) :
    Typed natSignature L (freshNormalNat o B f) :=
  typed_freshNormal_at natOracle natUnitLike isValue_natValue ho hT

/-- **Relation preservation at N** (generated; ledger G3.PM, given S0.* and S3.N; DT report §1.10,
l. 327: "Then R_{f°} = R_f"; the review of #509, item 6 (i)): `f°` has the relation of `f`, for a
typed `f` at a location where the output has the type `B`. The base's
`arrowRel_freshNormal_iff_at`, the classifier being sound. No value of `N` is enumerated. -/
theorem arrowRel_freshNormalNat_iff {L : Location natSignature} {i o : StableSite}
    (ho : L.sortAt o = some B) (hT : Typed natSignature L f) {x y : Term signature} :
    ArrowRel natSignature L i o (freshNormalNat o B f) x y ↔ ArrowRel natSignature L i o f x y :=
  arrowRel_freshNormal_iff_at natOracle isValue_natValue
    (fun τ h => (oneValueSort_nat_iff τ).mpr h) ho hT

/-- **`f°` is R_c-shaped, at N** (generated; ledger G3.PM, given S0.* and S3.N; DT report §1.10,
l. 324): the base's `rcShaped_freshNormal_at`; an R_c-shaped arrow at the arrows' placement has a
star (`exists_occurs_of_rcShaped`). -/
theorem rcShaped_freshNormalNat (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    RcShaped κ (arrowPlacement a b) (freshNormalNat (rootSite 1) B f) :=
  rcShaped_freshNormal_at natOracle natUnitLike isValue_natValue ha hb hf
    (exists_occurs_of_rcShaped hf)

/-- **`f ≃_c f°`, at N** (generated; ledger G3.PM, given S0.* and S3.N; DT report §1.10, l. 327:
"Then R_{f°} = R_f, so f ≃_c f° by D1-b"): the base's `equivC_freshNormal_at`, after the guards,
the typing, the relation and the shape. -/
theorem equivC_freshNormalNat (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    EquivC (arrowLocation κ a b) f (freshNormalNat (rootSite 1) B f) :=
  equivC_freshNormal_at natOracle isValue_natValue
    (fun τ h => (oneValueSort_nat_iff τ).mpr h) ha hb hf (exists_occurs_of_rcShaped hf)

/-- **Semantic determinacy at N, with its witness named** (generated; ledger G3.PM, given S0.* and
S3.N; DT report §1.10, ll. 324–328; IK report §1.3, ll. 216–229; the review of #506, its P1:
"functional exhaustive RcShaped → freshNormal CaseArrow, same relation and EquivC"): between types
of `M_c^N`, the normal form `f°` of an R_c-shaped `f` that is exhaustive at its input and whose
relation is functional is a case-defined arrow, with the relation of `f`, and `f ≃_c f°`. The
base's `caseArrow_freshNormalAt` at N's oracle, values and classifier. -/
theorem caseArrow_freshNormalNat (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hex : ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) A f)
    (hfun : ∀ x y y', ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') :
    CaseArrow κ a b (freshNormalNat (rootSite 1) B f) ∧
      (∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          (freshNormalNat (rootSite 1) B f) x y ↔
        ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y) ∧
      EquivC (arrowLocation κ a b) f (freshNormalNat (rootSite 1) B f) :=
  caseArrow_freshNormalAt natOracle isValue_natValue oneValueSort_nat_iff ha hb hf hex hfun

end Normalisation

/-! ## The target -/

/-- **`semanticDeterminacyNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; the review
of #506, issuecomment-7339544419, its P1; DT report §1.10, ll. 320–328; IK report §1.3,
ll. 216–229; VIK report l. 27 and l. 138): between types of `M_c^N`, every R_c-shaped `f : A → B`
that is exhaustive at its input and whose relation is functional is `≃_c` to a case-defined arrow
with its relation. The witness is the named normalisation `freshNormalNat` at the output `(1, [])`
and the output type (`caseArrow_freshNormalNat`). -/
theorem semanticDeterminacyNat_holds : semanticDeterminacyNat :=
  fun _ _ _ _ B ha hb f hf hex hfun =>
    ⟨freshNormalNat (rootSite 1) B f, caseArrow_freshNormalNat ha hb hf hex hfun⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
