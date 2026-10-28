import Calibration.ProofStructureExamples
import TranscendentalSyntax.ProofStructureTestClasses
import TranscendentalSyntax.ProofStructureTestCuts

/-!
# Tests with a cut

A calibration of the tests with cuts (#135, T5: `ProofStructureTestNormalisation`,
`ProofStructureTestCuts`, `ProofStructureTestTrees` and `ProofStructureTestClasses`) on two
structures with a cut.

- **The ax/cut redex** (`axCut`): the axioms `(0, 1)` and `(2, 3)` and the cut `(1, 2)`, the
  shape of ES2022 Lemma 4.18's ax/cut case. It is well formed (`axCut_wellFormed`, by
  `decide`). Its test is the four atoms' stars `[−t.p_v(X), +c.p_v(g·X)]`, the conclusions'
  stars for `0` and `3`, and the cut star `[−c.p₁(X), −c.p₂(X)]` (`axCut_test`, by `rfl`),
  and its vehicle is `[+t.p₀(X), +t.p₁(X)] + [+t.p₂(X), +t.p₃(X)]` (`axCut_vehicle`).
  - Its test has unique partners (`axCut_uniquePartners`).
  - The cut star's links are not renamings, so #199's condition fails
    (`axCut_not_renamingLinked`), and #201–#203's cut-free route does not apply.
  - They are absorbed links (`axCut_absorbedLinked`), so H1′ and H2 hold
    (`axCut_renamesSelected`, `axCut_normalising`), and the components are trees
    (`axCut_dependencyAcyclic`).
  - Lemma 5.2's instance (ii) holds as sets of entries (`axCut_entries`) and counting
    classes (`axCut_executions`), so `⊥^fin` and `⊥^1` transfer in both readings
    (`axCut_orthogonal`).
- **ES2022 Example 4.20** (`ProofStructureExamples.example420`), whose cut joins the par
  `7 = 1 ⅋ 2` to the tensor `8 = 4 ⊗ 5`: for either switching, its test and vehicle exist and
  Lemma 5.2's instance (ii) holds counting classes (`example420_instance_ii`), with nothing
  computed beyond `decide` on the structure.

Every statement comes from the general theorems; only the structures' facts are checked by
`decide` and `rfl`.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestCutsExamples

open SourceStellar ProofStructure

/-! ## The ax/cut redex -/

/-- **The ax/cut redex**: the axioms `(0, 1)` and `(2, 3)` and the cut `(1, 2)`. -/
def axCut : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := [(1, 2)]

theorem axCut_wellFormed : axCut.WellFormed = true := by decide

/-- The star of the atom `v`, its own root: `[−t.p_v(X), +c.p_v(g·X)]`. -/
def atomStar (v : Fin 4) : RawStar signature :=
  binaryStar (colouredWith .t false (located v X)) (coloured true (located v gX))

/-- **The test** of `axCut`, for the empty switching. -/
def axCutTest : RawConstellation signature :=
  RawConstellation.ofList [atomStar 0, atomStar 1, atomStar 2, atomStar 3,
    conclusionTestStar (0 : Fin 4), conclusionTestStar (3 : Fin 4),
    cutStar ((1 : Fin 4), (2 : Fin 4))]

theorem axCut_test : axCut.test? [] = some axCutTest := rfl

/-- **The vehicle** `+t.Φ^ax_S` of `axCut`. -/
def axCutVehicle : RawConstellation signature :=
  RawConstellation.ofList
    [binaryStar (colouredWith .t true (located (0 : Fin 4) X))
        (colouredWith .t true (located (1 : Fin 4) X)),
      binaryStar (colouredWith .t true (located (2 : Fin 4) X))
        (colouredWith .t true (located (3 : Fin 4) X))]

theorem axCut_vehicle : axCut.testVehicle? = some axCutVehicle := rfl

/-- **Unique partners**: every `c`-ray of the test, the cut star's included, has exactly
one partner. -/
theorem axCut_uniquePartners : axCutTest.UniquePartners selectC :=
  test?_uniquePartners_withCuts axCut_wellFormed axCut_test

/-- **The cut star's links are not renamings**: `−c.p₁(X)` links to `+c.p₁(g·X)`. -/
theorem axCut_not_renamingLinked : ¬ axCutTest.RenamingLinked selectC :=
  test?_not_renamingLinked axCut_wellFormed axCut_test (e := ((1 : Fin 4), (2 : Fin 4)))
    (by decide)

/-- **They are absorbed links**, with the cut star's rays absorbed and `τ = g·X`. -/
theorem axCut_absorbedLinked : axCutTest.AbsorbedLinked selectC (CutRay (n := 4)) gX :=
  test?_absorbedLinked axCut_test

/-- **H1′**: executing the test for `c` only renames its `t`-rays. -/
theorem axCut_renamesSelected : axCutTest.RenamesSelected selectT selectC :=
  test?_renamesSelected_withCuts axCut_test

/-- **H2**: every star of the test lies in a correct saturated class for `c`. -/
theorem axCut_normalising : axCutTest.Normalising selectC :=
  test?_normalising_withCuts axCut_wellFormed axCut_test

/-- **The components are trees**: the cut star joins the atoms `1` and `2`. -/
theorem axCut_dependencyAcyclic : DependencyAcyclic axCutTest selectC :=
  test?_dependencyAcyclic_withCuts axCut_wellFormed axCut_test

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's instance (ii), as sets of entries.** -/
theorem axCut_entries :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU axCutTest selectCT).disjointUnion axCutVehicle) selectCT =
      rayInjectiveExecutionEntries hMGU (axCutTest.disjointUnion axCutVehicle) selectCT :=
  test_vehicle_entries_withCuts hMGU axCut_wellFormed axCut_test axCut_vehicle

/-- **Lemma 5.2's instance (ii), counting classes**: equivalent presentations,
multiplicities included. -/
theorem axCut_executions :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU axCutTest selectCT).disjointUnion axCutVehicle)
        selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (axCutTest.disjointUnion axCutVehicle) selectCT) :=
  test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU axCut_wellFormed axCut_test
    axCut_vehicle

/-- **`⊥^fin` and `⊥^1` transfer to the execution**, on sets and counting classes. -/
theorem axCut_orthogonal :
    (OrthogonalFin hMGU selectCT axCutTest axCutVehicle ↔
        OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU axCutTest selectCT)
          axCutVehicle) ∧
      (OrthogonalOne hMGU selectCT axCutTest axCutVehicle ↔
        OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU axCutTest selectCT)
          axCutVehicle) ∧
      (OrthogonalFinClasses selectCT axCutTest axCutVehicle ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU axCutTest selectCT)
          axCutVehicle) ∧
      (OrthogonalOneClasses selectCT axCutTest axCutVehicle ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU axCutTest selectCT)
          axCutVehicle) :=
  ⟨test_vehicle_orthogonalFin_iff_withCuts hMGU axCut_wellFormed axCut_test axCut_vehicle,
    test_vehicle_orthogonalOne_iff_withCuts hMGU axCut_wellFormed axCut_test axCut_vehicle,
    test_vehicle_orthogonalFinClasses_iff_withCuts hMGU axCut_wellFormed axCut_test
      axCut_vehicle,
    test_vehicle_orthogonalOneClasses_iff_withCuts hMGU axCut_wellFormed axCut_test
      axCut_vehicle⟩

/-! ## ES2022 Example 4.20 -/

open ProofStructureExamples in
/-- **Example 4.20's instance (ii), counting classes**: for either switching of its par,
the test and the vehicle exist, and `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent
presentations. Its cut joins the par `7` to the tensor `8`. -/
theorem example420_instance_ii (b : Bool) :
    ∃ Φ Ψ : RawConstellation signature, example420.test? [b] = some Φ ∧
      example420.testVehicle? = some Ψ ∧
      (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp
    (show (example420.test? [b]).isSome = true by cases b <;> decide)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp
    (show example420.testVehicle?.isSome = true by decide)
  exact ⟨Φ, Ψ, hΦ, hΨ,
    test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU (by decide) hΦ hΨ⟩

end TranscendentalSyntax.MLL.ProofStructureTestCutsExamples
