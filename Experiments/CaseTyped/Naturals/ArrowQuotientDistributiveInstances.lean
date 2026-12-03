import Experiments.CaseTyped.ArrowQuotientDistributiveProofs
import Experiments.CaseTyped.Naturals.Instances
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Naturals.Targets

/-!
# R_c⁺ with N: `M_c^N` is distributive, from the quotient owner

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's target `distributiveNat`
(`CaseTyped.Naturals.Targets`), as it is stated, from distributivity at the quotient owner over any
sort signature (`CaseTyped.ArrowQuotientDistributiveProofs`) at N's signature, sort oracle
(`natOracle`), code (`SortCode.nat`) and values (`isValue_natValue`): the review of #555's item 6
(a) (6176968952): "Prove existing distributiveNat at the generic owner first … instantiate at N".

**What it proves.** `distributiveNat` (`arrowQuotientDistributive_distributiveNat`): with `HMGU`, at
every assignment `κ` of `(A × B) + (A × C)` and `A × (B + C)` to two atoms, the canonical arrow by
actual constructions (`ArrowQuotientDistributive.exists_distributionExecution`, `HMGU` for the
existence of its composites and pairing executions) and the written-out inverse
(`ArrowQuotientDistributive.undistArrow`) are inverse case-defined arrows up to `≃_c`
(`IsoArrows`): both are case-defined (`distributionExecution_caseArrow`, `caseArrow_undistArrow`),
and every composite of the two, in either order, cut at either atom, is `≃_c` to the identity star
(`undist_comp_of_rel`, `comp_undist_of_rel`, through Lemma A at N); and the canonical arrow's
relation is exactly the distribution's (`distributionExecution_caseArrow`). All at the fixed typing,
carried to every assignment by the typing transport (`arrowQuotientCaseArrow_typing_iff`,
`arrowQuotientLocation_typing`), a cut's atom being immaterial
(`arrowQuotientTypingImmaterial_holds`). The target as stated, with no restatement and nothing
missing.

**Source contract.** P3's target, `CaseTyped.Naturals.Targets` ll. 1099–1112, from IK's report,
l. 88 and l. 333 ("the category is distributive"), and VIK's report, l. 184 ("Distributivity: the
inverse map is PM") and l. 191 ("N×(2+N) ≅ N×2+N×N: both composites equal the identity exactly").
Read-only in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md). The review
of #555 (6176968952), item 6 (a).

**What is not claimed.**
- *That the target's `HMGU` is needed for the laws*: it gives the existence of the canonical arrow's
  composites and pairing executions only; the laws hold for every supplied execution.
- *Exponentials*, a natural-number object, recursion, an initial object or algebra, or anything
  about dependent types, identity types or univalence.

**Choices made here.**
- *The module is in the naturals scope*, beside P3's targets, since the base may not import a
  module of an extension.
- *The witness `f` is an actual construction of the canonical arrow*, the review's "canonical
  distribution arrow built from injections/pairings", not a written-out arrow with the same
  relation; `g` is the written-out inverse.
- *The name begins with `arrowQuotientDistributive_`*, the target keeping its name and its
  statement.

**Choice.** `Classical.choice` enters through the owner's theorems and the statement's executions.

**Ledger** (plan §4). Scope: naturals. The target `Naturals.distributiveNat` is marked proved, its
row otherwise unchanged. Generated here: `arrowQuotientDistributive_distributiveNat` (G3.PM, given
S0.*, S1.syntax, S1.wire, L.hMGU and S3.N). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientDistributiveProofs`, for the owner's distributivity, and
through it the typing transport (`CaseTyped.ArrowQuotientProofs`); `CaseTyped.Naturals.Instances`,
for `natOracle` and `SortCode.nat`; `CaseTyped.Naturals.InternalCompletenessAt`, for
`isValue_natValue`; `CaseTyped.Naturals.Targets`, for the target. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **`distributiveNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU
and S3.N; IK report l. 88 and l. 333; VIK report ll. 184 and 191; the review of #555, 6176968952,
item 6 (a)): with `HMGU`, an actual construction `F` of the canonical arrow exists
(`ArrowQuotientDistributive.exists_distributionExecution`), case-defined with the distribution's
relation at the fixed typing (`ArrowQuotientDistributive.distributionExecution_caseArrow`); the
written-out inverse is case-defined (`ArrowQuotientDistributive.caseArrow_undistArrow`); every
composite of the two, in either order, is `≃_c` to the identity star
(`ArrowQuotientDistributive.undist_comp_of_rel`, `ArrowQuotientDistributive.comp_undist_of_rel`),
all at N's sort oracle, code and values, carried to every assignment by the typing transport, a
cut's atom being immaterial. `HMGU` is used for the existence of `F` only. -/
theorem arrowQuotientDistributive_distributiveNat : distributiveNat := by
  intro hMGU κ a b A B C ha hb
  have hd := isValue_natValue
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat hd
  obtain ⟨F, hF⟩ :=
    ArrowQuotientDistributive.exists_distributionExecution hMGU natOracle SortCode.nat hd
  obtain ⟨hFc, hFrel⟩ :=
    ArrowQuotientDistributive.distributionExecution_caseArrow natOracle SortCode.nat hd A B C hF
  have cut : ∀ (n : Nat) (φ ψ E : RawConstellation signature),
      CompositeExecution n φ ψ E → CompositeExecution 1 φ ψ E :=
    fun n φ ψ E => (arrowQuotientTypingImmaterial_holds.2 n 1 φ ψ E).mp
  refine ⟨F, ArrowQuotientDistributive.undistArrow, ?_, fun x y => ?_⟩
  · unfold IsoArrows
    refine ⟨(arrowQuotientCaseArrow_typing_iff ha hb).mpr hFc,
      (arrowQuotientCaseArrow_typing_iff hb ha).mpr
        (ArrowQuotientDistributive.caseArrow_undistArrow hd A B C), fun E hE => ?_, fun E hE => ?_⟩
    · rw [arrowQuotientLocation_typing ha ha]
      exact ArrowQuotientDistributive.undist_comp_of_rel natOracle hd hA hFc hFrel
        (cut _ _ _ _ hE)
    · rw [arrowQuotientLocation_typing hb hb]
      exact ArrowQuotientDistributive.comp_undist_of_rel natOracle hd hA hFc hFrel
        (cut _ _ _ _ hE)
  · rw [arrowQuotientLocation_typing ha hb]
    exact hFrel x y

end TranscendentalSyntax.MLL.CaseTyped.Naturals
