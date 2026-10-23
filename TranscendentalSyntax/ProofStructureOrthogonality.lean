import TranscendentalSyntax.Orthogonality
import TranscendentalSyntax.ProofStructureTestNormalisation

/-!
# Lemma 5.2 for the tests of a proof-structure, on sets of entries

ES2022 Lemma 5.2 and thesis Lemma 69.8 state that orthogonality is invariant under
execution: `Φ ⊥ Φ′` exactly when `Ex(Φ) ⊥ Φ′`, for `⊥^1`, `⊥^fin` and `⊥^R` (Def 5.1,
§69.4, `Orthogonality`). As printed, under Def 3.15's condition, it fails for `⊥^1`
read on sets of entries (#194). ES2022 Prop 5.9's proof applies it to the test of a
cut-free proof-structure against the vehicle `+t.Φ^ax_S` (Def 4.27). This module proves
it there, for `⊥^fin` and `⊥^1` read on sets of entries, with `Ex` executing for all
colours `{±c} ∪ {±t}`:
- **The test, then the vehicle** (Def 5.1's orientation, `Φ₁ ⊎ Φ₂` with the test first):
  for a well-formed cut-free proof-structure, its test `Φ` for a switching and the
  vehicle `Ψ`, `Φ ⊥ Ψ` exactly when `Ex(Φ) ⊥ Ψ`
  (`ProofStructure.test_vehicle_orthogonalFin_iff`,
  `ProofStructure.test_vehicle_orthogonalOne_iff`), since the two executions have the
  same entries (`ProofStructure.test_vehicle_entries_of_wellFormed`).
- **The vehicle, then the test**, by symmetry (`orthogonalFin_comm`,
  `orthogonalOne_comm`): `Ψ ⊥ Φ` exactly when `Ψ ⊥ Ex(Φ)`
  (`ProofStructure.vehicle_test_orthogonalFin_iff`,
  `ProofStructure.vehicle_test_orthogonalOne_iff`).
- #201's `OneEntry` is `SingleEntry` for this signature (`oneEntry_iff_singleEntry`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for
well-formed cut-free proof-structures, on sets of entries. Counting classes, the same
identities, which #192 shows can fail in general, hold for these tests too
(`ProofStructureTestClasses`: `ProofStructure.test_vehicle_orthogonalFinClasses_iff`,
`ProofStructure.test_vehicle_orthogonalOneClasses_iff`, and the like). Prop 5.9's other
instance, Def 5.4's tests of a sequent with Prop 5.7's adapters, is in
`SequentTestCorrespondence` (`ProofStructure.sequentTest_vehicle_orthogonalFin_iff`, and
the like). Not here: `⊥^R`, whose star of uncoloured rays is taken in a given presentation
and is not shown to agree between `Ex(Φ) ⊎ Ψ` and `Φ ⊎ Ψ`. For structures with cuts, see
`ProofStructureTestCuts` (`ProofStructure.test_vehicle_orthogonalFin_iff_withCuts`, and the
like).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat} {p : ProofStructure n}

/-- **#201's `OneEntry` is `SingleEntry`**, for this signature. -/
theorem oneEntry_iff_singleEntry (E : UnorderedAlphaStar signature → Prop) :
    OneEntry E ↔ SingleEntry E :=
  Iff.rfl

namespace ProofStructure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2 for `⊥^fin`, on sets of entries, for a test against its vehicle**: for a
well-formed cut-free proof-structure, `Φ ⊥^fin Ψ` exactly when `Ex(Φ) ⊥^fin Ψ`. -/
theorem test_vehicle_orthogonalFin_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFin hMGU selectCT Φ Ψ ↔
      OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ := by
  unfold OrthogonalFin
  rw [test_vehicle_entries_of_wellFormed hMGU hwf hcut hΦ hΨ]

/-- **Lemma 5.2 for `⊥^1`, on sets of entries, for a test against its vehicle.** -/
theorem test_vehicle_orthogonalOne_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOne hMGU selectCT Φ Ψ ↔
      OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ := by
  unfold OrthogonalOne
  rw [test_vehicle_entries_of_wellFormed hMGU hwf hcut hΦ hΨ]

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^fin`. -/
theorem vehicle_test_orthogonalFin_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFin hMGU selectCT Ψ Φ ↔
      OrthogonalFin hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalFin_comm hMGU selectCT Ψ Φ,
    orthogonalFin_comm hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalFin_iff hMGU hwf hcut hΦ hΨ

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^1`. -/
theorem vehicle_test_orthogonalOne_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOne hMGU selectCT Ψ Φ ↔
      OrthogonalOne hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalOne_comm hMGU selectCT Ψ Φ,
    orthogonalOne_comm hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalOne_iff hMGU hwf hcut hΦ hΨ

end ProofStructure

end TranscendentalSyntax.MLL
