import Calibration.SequentTestsExamples
import TranscendentalSyntax.SequentTestCorrespondence

/-!
# A structure's tests against its sequent's: `⊢ X⊥ ⅋ X`

A calibration of `SequentTestCorrespondence` (ES2022 Prop 5.7 and Prop 5.9's instance (i)
of Lemma 5.2, #135), on #201's `parAxiom`, the axiom `(0, 1)` under the par `2 = 0 ⅋ 1`,
whose conclusion is labelled by the sequent `⊢ X⊥ ⅋ X` (`SequentTestsExamples`).

- **The renaming `μ`** exchanges each position's symbol with its name's
  (`parAxiom_renaming`): `p₀ ↔ q_{(0,l)}`, `p₁ ↔ q_{(0,r)}` and `p₂ ↔ q_{(0,ε)}`, the symbols
  `6 ↔ 21`, `8 ↔ 29` and `10 ↔ 13`.
- **Prop 5.7, up to the renaming of roots** (`parAxiom_prop_5_7`): for each switching,
  the entries of `Ex(Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ)`, with `parAxiom`'s adapters `Φ`, are those of
  `Ex(Φ_S^{test(ϕ)})` renamed by `μ`.
- **Lemma 5.2 in Prop 5.9's instance (i)** (`parAxiom_instance_i`): for each switching,
  `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ` is `⊥^fin` (and `⊥^1`) to the vehicle `+t.Φ^ax_S` exactly when its
  execution is, read on sets of entries.
- **Instance (i) against instance (ii)** (`parAxiom_instances`): for each switching,
  `Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ` is `⊥^fin` (and `⊥^1`) to the vehicle exactly when the structure's
  test `Φ_S^{test(ϕ)}` is.

No execution is computed: the hypotheses are checked by `decide` and `rfl`, and the general
theorems do the rest.
-/

namespace TranscendentalSyntax.MLL.SequentTestCorrespondenceExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples SequentTestsExamples

/-- The renaming of `parAxiom`'s positions into its sequent's vertices. -/
noncomputable abbrev μ : HeadRenaming signature :=
  testRenaming parAxiom_wellFormed parAxiom_cutFree

/-- **The renaming exchanges positions' and names' symbols**: `p₂ ↔ q_{(0,ε)}`,
`p₀ ↔ q_{(0,l)}` and `p₁ ↔ q_{(0,r)}`, the symbols `10 ↔ 13`, `6 ↔ 21` and `8 ↔ 29`. -/
theorem parAxiom_renaming :
    μ.map 10 = 13 ∧ μ.map 13 = 10 ∧ μ.map 6 = 21 ∧ μ.map 21 = 6 ∧ μ.map 8 = 29 ∧
      μ.map 29 = 8 := by
  have hlive : ∀ v : Fin 3, v ∈ parAxiom.live := by decide
  have h₂ : parAxiom.nameOf 2 = (0, []) := nameOf_eq parAxiom_names.2.2
  have h₀ : parAxiom.nameOf 0 = (0, [.left]) := nameOf_eq parAxiom_names.1
  have h₁ : parAxiom.nameOf 1 = (0, [.right]) := nameOf_eq parAxiom_names.2.1
  have hpos : ∀ v : Fin 3, μ.map (positionSymbol v.val) =
      sequentSymbol (parAxiom.nameOf v).code := fun v =>
    testRenaming_position parAxiom_wellFormed parAxiom_cutFree (hlive v) (by revert v; decide)
  have hname : ∀ v : Fin 3, μ.map (sequentSymbol (parAxiom.nameOf v).code) =
      positionSymbol v.val := fun v =>
    renameMap_name parAxiom_wellFormed parAxiom_cutFree ⟨hlive v, by revert v; decide, rfl⟩
  have e₂ := hpos 2
  have e₀ := hpos 0
  have e₁ := hpos 1
  have f₂ := hname 2
  have f₀ := hname 0
  have f₁ := hname 1
  rw [h₂, parAxiom_symbols.1] at e₂ f₂
  rw [h₀, parAxiom_symbols.2.1] at e₀ f₀
  rw [h₁, parAxiom_symbols.2.2] at e₁ f₁
  exact ⟨e₂, f₂, e₀, f₀, e₁, f₁⟩

/-- `parAxiom`'s adapters. -/
def parAxiomAdapters : RawConstellation signature :=
  RawConstellation.ofList
    [adapterStar (2 : Fin 3) [.left] (0, [.left]), adapterStar (2 : Fin 3) [.right] (0, [.right])]

/-- `parAxiom`'s vehicle `+t.Φ^ax_S`. -/
def parAxiomVehicle : RawConstellation signature :=
  RawConstellation.ofList
    [binaryStar (colouredWith .t true (located (2 : Fin 3) (pathTerm [.left])))
      (colouredWith .t true (located (2 : Fin 3) (pathTerm [.right])))]

/-- **The structure's switching that a constant switching of the sequent gives.** -/
theorem parAxiom_switchingOf (b : Bool) : parAxiom.switchingOf (fun _ => b) = [b] :=
  rfl

/-- Each switching gives a test of the structure. -/
theorem parAxiom_test (b : Bool) : ∃ R, parAxiom.test? (parAxiom.switchingOf fun _ => b) = some R := by
  rw [parAxiom_switchingOf]
  exact (parAxiom_test_complete b).1

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Prop 5.7 for `⊢ X⊥ ⅋ X`, up to the renaming of roots**: for each switching, the entries
of `Ex(Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ)` are those of `Ex(Φ_S^{test(ϕ)})`, renamed by `μ`. -/
theorem parAxiom_prop_5_7 (b : Bool) :
    ∃ R, parAxiom.test? [b] = some R ∧ ∀ s,
      rayInjectiveExecutionEntries hMGU
          ((sequentTest parAxiomSequent fun _ => b).disjointUnion parAxiomAdapters) selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧ UnorderedAlphaStar.mapHeads μ t = s := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  refine ⟨R, hR, sequentTest_entries hMGU parAxiom_wellFormed parAxiom_cutFree
    parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters⟩

/-- **Lemma 5.2 in Prop 5.9's instance (i), for `⊢ X⊥ ⅋ X`**: for each switching,
`Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ` is `⊥^fin`, and `⊥^1`, to the vehicle exactly when its execution is. -/
theorem parAxiom_instance_i (b : Bool) :
    (OrthogonalFin hMGU selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
        parAxiomAdapters) parAxiomVehicle ↔
      OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent fun _ => b).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle) ∧
    (OrthogonalOne hMGU selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
        parAxiomAdapters) parAxiomVehicle ↔
      OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU
        ((sequentTest parAxiomSequent fun _ => b).disjointUnion parAxiomAdapters) selectCT)
        parAxiomVehicle) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨sequentTest_vehicle_orthogonalFin_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    sequentTest_vehicle_orthogonalOne_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle⟩

/-- **Instance (i) against instance (ii), for `⊢ X⊥ ⅋ X`**: for each switching,
`Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ` is `⊥^fin`, and `⊥^1`, to the vehicle exactly when the structure's test
is. -/
theorem parAxiom_instances (b : Bool) :
    ∃ R, parAxiom.test? [b] = some R ∧
      (OrthogonalFin hMGU selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
          parAxiomAdapters) parAxiomVehicle ↔ OrthogonalFin hMGU selectCT R parAxiomVehicle) ∧
      (OrthogonalOne hMGU selectCT ((sequentTest parAxiomSequent fun _ => b).disjointUnion
          parAxiomAdapters) parAxiomVehicle ↔ OrthogonalOne hMGU selectCT R parAxiomVehicle) := by
  obtain ⟨R, hR⟩ := parAxiom_test b
  exact ⟨R, hR,
    sequentTest_test_orthogonalFin_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle,
    sequentTest_test_orthogonalOne_iff hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 (fun _ => b) hR parAxiom_adapters
      parAxiom_testVehicle⟩

end TranscendentalSyntax.MLL.SequentTestCorrespondenceExamples
