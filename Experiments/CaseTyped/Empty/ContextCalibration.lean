import Experiments.CaseTyped.EmptySortCalibration

/-!
# R_c⁰: the empty-sort convention needs inhabited contexts, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module keeps, as a regression, the example that the review
of #577 asks to keep beside the normalised-context convention (§1: "a context with an unused
variable of sort 0 has no global valuations, whereas its restriction may have one … retain that
unused-empty-sort example as a regression"; §4, item 1: "keep the unused-empty-variable
counterexample"). It states one calibration target, `contextComparisonNeedsInhabited`, and proves
it, the statement committed first. Nothing imports it: it is the one module of the scope `empty`
that imports a calibration module, `CaseTyped.EmptySortCalibration`, whose example it reads.

**What it states and proves.** `contextComparisonNeedsInhabited`, proved
(`contextComparisonNeedsInhabited_holds`): some sort context with an unused entry of an
uninhabited sort, a star, and a term whose variables are the star's, such that the term has a closed
instance under the context normalised to the star (`restrictCtx`) and none under the whole context;
so the comparison `Empty.contextComparison` without its premise, every sort of the context
inhabited, is false.

**Source contract.** The review of #577, §1 and §4, item 1 (above). The example is the review of
#480's, §3, in `CaseTyped.EmptySortCalibration` (ll. 182–211): `emptyBaseSignature`, whose base
sort has no value (`emptyBase_not_inhabited`, l. 75); `ctxBad`, which sorts `x` (the name `0`) by
`1` and the unused name `1` by the uninhabited base sort (l. 189); under it `⋆` has no closed
instance (`instanceSet_ctxBad_empty`, l. 199). The comparison is `Empty.contextComparison`,
proved in `CaseTyped.Empty.ConventionProofs`.

**What is not claimed.** Nothing about `normalisedInstances`, which needs no premise on the context:
its context is normalised. No Gate 0 definition changes.

**Choices made here.**
- *The star* is the one star of `ε = [+o(x)]` (`discardStar (rootSite 1)`), which `ctxBad` types at
  `{o : 1}` (`typed_discardStar_ctxBad`, l. 239), so that the unused entry is the typing context's;
  normalised to it, `ctxBad` sorts `x` by `1` alone.
- *The term* is `⋆`, as in `instanceSet_ctxBad_empty`: it has no variable, so it meets the
  comparison's premise on variables for every star.

**Choice.** The statement and its proof use no `Classical.choice`.

**Ledger** (plan §4). Scope: empty. Calibration, proved: `contextComparisonNeedsInhabited` and
its proof `contextComparisonNeedsInhabited_holds` (G2.T0, given S0.* and S2.zero). Supplied here:
nothing.

**Imports.** `CaseTyped.EmptySortCalibration`, for `ctxBad`, `emptyBase_not_inhabited` and
`instanceSet_ctxBad_empty`, and through it `CaseTyped.Grounding` (`restrictCtx`, `starVars`,
`mem_starVars`, `subst_unitTerm`, `ground_of_isValue`). Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-- **The statement: the comparison under inhabited contexts needs its premise** (calibration,
proved below: `contextComparisonNeedsInhabited_holds`; ledger G2.T0, given S0.* and S2.zero; the
review of #577, §1: "a context with an unused variable of sort 0 has no global valuations, whereas
its restriction may have one … retain that unused-empty-sort example as a regression"):
1. some sort context `Γ` sorts a name that is no variable of a star `s` by an uninhabited sort, and
   some term `t` whose variables are the star's has a closed instance `v` under `Γ` normalised to
   `s` (`restrictCtx Γ s`) and none under `Γ`;
2. so `Empty.contextComparison` without its premise that every sort of the context is inhabited is
   false. -/
def contextComparisonNeedsInhabited : Prop :=
  (∃ (S : SortSignature) (Γ : SortCtx S) (s : RawStar signature) (t v : Term signature),
    (∃ x τ, Γ x = some τ ∧ ¬ SortInhabited S τ ∧ x ∉ starVars s) ∧
    (∀ x, t.HasVar x → x ∈ starVars s) ∧
    ¬ InstanceSet S Γ t v ∧ InstanceSet S (restrictCtx Γ s) t v) ∧
  ¬ ∀ (S : SortSignature) (Γ : SortCtx S) (s : RawStar signature) (t v : Term signature),
    (∀ x, t.HasVar x → x ∈ starVars s) →
      (InstanceSet S Γ t v ↔ InstanceSet S (restrictCtx Γ s) t v)

/-- **The comparison needs its premise, proved** (calibration; ledger G2.T0, given S0.* and S2.zero;
the review of #577, §1): at `emptyBaseSignature`, `ctxBad` sorts the name `1`, no variable of the
star of `ε = [+o(x)]`, whose one variable is `x`, by the uninhabited base sort
(`emptyBase_not_inhabited`); `⋆`, which has no variable, has no closed instance under `ctxBad`
(`instanceSet_ctxBad_empty`), and under `ctxBad` normalised to the star, which sorts `x` alone, by
`1`, it has itself, every name sent to `⋆`. The second clause follows from the first. No choice. -/
theorem contextComparisonNeedsInhabited_holds : contextComparisonNeedsInhabited := by
  let s : RawStar signature := unaryStar (LocalisedStellar.siteRay true (rootSite 1) X)
  have hs : ∀ x, x ∈ starVars s → x = 0 := fun x hx => by
    obtain ⟨_, _, hj⟩ := mem_starVars.mp hx
    exact hj.symm
  have hgood : InstanceSet emptyBaseSignature (restrictCtx ctxBad s) unitTerm unitTerm := by
    refine ⟨fun _ => unitTerm, fun x τ hx => ?_, subst_unitTerm _⟩
    unfold restrictCtx at hx
    split at hx
    · rename_i hmem
      rw [hs x hmem] at hx
      cases hx
      exact InTWith.unit
    · cases hx
  have hground : Term.Ground unitTerm :=
    ground_of_isValue (S := emptyBaseSignature) (τ := .one) InTWith.unit
  have hfirst : ∃ (S : SortSignature) (Γ : SortCtx S) (s : RawStar signature)
      (t v : Term signature),
      (∃ x τ, Γ x = some τ ∧ ¬ SortInhabited S τ ∧ x ∉ starVars s) ∧
      (∀ x, t.HasVar x → x ∈ starVars s) ∧
      ¬ InstanceSet S Γ t v ∧ InstanceSet S (restrictCtx Γ s) t v :=
    ⟨emptyBaseSignature, ctxBad, s, unitTerm, unitTerm,
      ⟨1, .base (), rfl, emptyBase_not_inhabited, fun h => absurd (hs 1 h) (by decide)⟩,
      fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp hground x),
      instanceSet_ctxBad_empty unitTerm, hgood⟩
  refine ⟨hfirst, fun hall => ?_⟩
  obtain ⟨S, Γ, s', t, v, -, ht, hno, hyes⟩ := hfirst
  exact hno ((hall S Γ s' t v ht).mpr hyes)

end TranscendentalSyntax.MLL.CaseTyped.Empty
