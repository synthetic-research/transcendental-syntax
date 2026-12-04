import Experiments.CaseTyped.FibreComprehensionUniformProofs

/-!
# R_c⁺: fixtures for the uniform rule on the full ground split

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates the uniform rule of
`CaseTyped.FibreComprehensionUniform` on two concrete arrows of `M_c^gen`, against VTs's and #562's
numbers. Nothing imports it.

**What it proves.**
- `fixtureConstSplit`: along the constant class at `a` on `1 + 1`, every presentation gives the
  apex `(1 + 1) + (1 + 1)`. VTs's record (7230621504, §2, item 7): "const a gives (1+1)×(1+1) from
  one rule, and (1+1)+(1+1) from its full split"; the uniform rule reads the full split.
- `fixtureKernelApex`: along `p` itself, every presentation gives the apex
  `(1 + 1) + ((1 + 1) + 1)`, with five closed values, as #562's kernel pair's apex
  `(1 + 1) × (1 + 1) + 1 × 1` has: the two are distinct sorts of one size, which
  `instancesAgree`'s isomorphism over the legs relates.

**Source contract.** `CaseTyped.FibreComprehensionUniform`'s `uniformApex` and `Presents`, and its
`instancesAgree`; VTs's record (7230621504), §2, item 7, quoted above; #562's `kernelSort`
(Experiments/CaseTyped/FibreComprehension.lean, l. 240); the generated types' values
(`genValues`, Experiments/CaseTyped/PointBiorthogonals.lean, l. 172).

**What is not claimed.** That these fixtures exhaust the rule; anything about the one-rule
presentation `(1 + 1) × (1 + 1)`, which the uniform rule does not produce; anything beyond the
generated types.

**Choices made here.** The presentation is arbitrary, each fixture deriving its values on the
closed values from the presented class (`presents_eq`); the sizes are read off `genValues` by
computation.

**Choice.** By the axiom probe, no `Classical.choice` in `fixtureConstSplit`; `fixtureKernelApex`
uses it, through D1-b and IC6 in #562's relation lemmas of `p`.

**Ledger** (plan §4). Scope: base. Calibration: `fixtureConstSplit` and `fixtureKernelApex`
(G1.comp, given S0.* and S1.syntax).

**Imports.** `CaseTyped.FibreComprehensionUniformProofs`, for `presents_eq`, `basePoint_inj` and
`rel_display_fibreInj`, and through it #562's proofs (`rel_const`). No module of an extension and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open FibreComprehension

namespace FibreComprehensionUniform

/-- **The constant at `a` on `1 + 1`, split: the apex `(1 + 1) + (1 + 1)`** (calibration; ledger
G1.comp, given S0.* and S1.syntax; VTs record 7230621504, §2, item 7, "(1+1)+(1+1) from its full
split"): a presentation of the constant class sends both closed values of `1 + 1` to `true`
(#562's `rel_const`, `presents_eq`), so the uniform apex is `A(a) + A(a)`. -/
theorem fixtureConstSplit (hs : arrowQuotientSeparationAt genSignature)
    (ha : ConstAt genSignature (twoSort genSignature) (twoSort genSignature) (inlTerm unitTerm))
    (c : Term signature → Bool) (hσ : Presents hs (const ha) c) :
    uniformApex (twoSort genSignature) c = .sum (twoSort genSignature) (twoSort genSignature) := by
  have hca : ∀ δ, IsValue genSignature (twoSort genSignature) δ → c δ = true := fun δ hδ =>
    basePoint_inj (presents_eq hσ
      ((rel_const isValue_genValue hs ha (.inl .unit) δ _).mpr ⟨hδ, rfl⟩)).symm
  show sumSorts [fibreSort genSignature (c (inlTerm unitTerm)),
    fibreSort genSignature (c (inrTerm unitTerm))] = _
  rw [hca _ (.inl .unit), hca _ (.inr .unit)]
  rfl

/-- **The kernel pair's uniform apex, and its size** (calibration; ledger G1.comp, given S0.* and
S1.syntax; TS record 7229504670, §1, "TS covers all the listed cases, the kernel pair of p"): a
presentation of `p` sends `inl(inl ⋆)` and `inl(inr ⋆)` to `true` and `inr ⋆` to `false`
(`rel_display_fibreInj`, `presents_eq`), so the uniform apex is `(1 + 1) + ((1 + 1) + 1)`; it has
five closed values, and so does #562's `(1 + 1) × (1 + 1) + 1 × 1`. -/
theorem fixtureKernelApex (hs : arrowQuotientSeparationAt genSignature)
    (hp : DisplayAt genSignature) (c : Term signature → Bool) (hσ : Presents hs (display hp) c) :
    uniformApex (totalSort genSignature) c =
        .sum (twoSort genSignature) (.sum (twoSort genSignature) .one) ∧
      (genValues (uniformApex (totalSort genSignature) c)).length = 5 ∧
      (genValues (kernelSort genSignature)).length = 5 := by
  have h₀ : c (inlTerm (inlTerm unitTerm)) = true := basePoint_inj
    (presents_eq hσ (rel_display_fibreInj hs hp (b := true) (.inl .unit))).symm
  have h₁ : c (inlTerm (inrTerm unitTerm)) = true := basePoint_inj
    (presents_eq hσ (rel_display_fibreInj hs hp (b := true) (.inr .unit))).symm
  have h₂ : c (inrTerm unitTerm) = false := basePoint_inj
    (presents_eq hσ (rel_display_fibreInj hs hp (b := false) .unit)).symm
  have happ : uniformApex (totalSort genSignature) c =
      .sum (twoSort genSignature) (.sum (twoSort genSignature) .one) := by
    show sumSorts [fibreSort genSignature (c (inlTerm (inlTerm unitTerm))),
      fibreSort genSignature (c (inlTerm (inrTerm unitTerm))),
      fibreSort genSignature (c (inrTerm unitTerm))] = _
    rw [h₀, h₁, h₂]
    rfl
  exact ⟨happ, by rw [happ]; rfl, rfl⟩

end FibreComprehensionUniform

end TranscendentalSyntax.MLL.CaseTyped
