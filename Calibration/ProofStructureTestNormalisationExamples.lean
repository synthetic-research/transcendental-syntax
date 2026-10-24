import Calibration.ProofStructureTestExecutionExamples
import TranscendentalSyntax.ProofStructureTestNormalisation

/-!
# The tests of `⊢ X⊥ ⅋ X` are normalising

A calibration of `ProofStructureTestNormalisation` on the cut-free proof-structure
`ProofStructureTestExecutionExamples.parAxiom`, a proof of `⊢ X⊥ ⅋ X`: the axiom
`(0, 1)` and the par `2 = 0 ⅋ 1`.
- **It is well formed** (`parAxiom_wellFormed`): ES2022 Def 4.1's constraints hold,
  by computation.
- **Its tests have unique partners and are normalising** for `{±c}`, for either
  switching (`parAxiom_uniquePartners`, `parAxiom_normalising`). Switched left, its
  test is `[−t.p₂(l·X), +c.p₀(g·X)] + [−t.p₂(r·X), +c.p₁(g·X)] +
  [−c.p₀(g·X), +c.p₂(g·X)] + [−c.p₁(g·X)] + [−c.p₂(g·X), p₂(X)]`, whose `c`-rays pair
  `p₀`, `p₁` and `p₂` once each.
- **So Lemma 5.2's identity holds for its tests against its vehicle, as sets, with
  no hypothesis left** (`parAxiom_entries_of_wellFormed`), and so does ⊥₁ read on the
  sets of entries (`parAxiom_oneEntry_iff`). #201's `parAxiom_entries` assumed H2.

Scope: as in `ProofStructureTestNormalisation`: the ray-injective reconstruction of
ES2022's execution, under `hMGU`; the identity is of sets of entries.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestNormalisationExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples

/-- **`⊢ X⊥ ⅋ X` is well formed** (ES2022 Def 4.1). -/
theorem parAxiom_wellFormed : parAxiom.WellFormed = true := by decide

/-- **Its tests have unique partners for `{±c}`.** -/
theorem parAxiom_uniquePartners {b : Bool} {Φ : RawConstellation signature}
    (h : parAxiom.test? [b] = some Φ) : Φ.UniquePartners selectC :=
  test?_uniquePartners parAxiom_wellFormed parAxiom_cutFree h

/-- **Its tests are normalising for `{±c}`** (H2). -/
theorem parAxiom_normalising {b : Bool} {Φ : RawConstellation signature}
    (h : parAxiom.test? [b] = some Φ) : Φ.Normalising selectC :=
  test?_normalising parAxiom_wellFormed parAxiom_cutFree h

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for its tests against its vehicle, as sets**, with H2
proved rather than assumed. -/
theorem parAxiom_entries_of_wellFormed (b : Bool) :
    ∃ Φ Ψ : RawConstellation signature,
      parAxiom.test? [b] = some Φ ∧ parAxiom.testVehicle? = some Ψ ∧
        rayInjectiveExecutionEntries hMGU
            ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
          rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, _, hΦ, parAxiom_testVehicle,
    test_vehicle_entries_of_wellFormed hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle⟩

/-- **And ⊥₁, read on the sets of entries, transfers.** -/
theorem parAxiom_oneEntry_iff (b : Bool) :
    ∃ Φ Ψ : RawConstellation signature,
      parAxiom.test? [b] = some Φ ∧ parAxiom.testVehicle? = some Ψ ∧
        (SingleEntry (rayInjectiveExecutionEntries hMGU
            ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT) ↔
          SingleEntry (rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT)) := by
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := parAxiom_test_complete b
  exact ⟨Φ, _, hΦ, parAxiom_testVehicle,
    test_vehicle_oneEntry_iff_of_wellFormed hMGU parAxiom_wellFormed parAxiom_cutFree hΦ
      parAxiom_testVehicle⟩

end TranscendentalSyntax.MLL.ProofStructureTestNormalisationExamples
