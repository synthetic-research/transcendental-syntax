import Calibration.SequentTestsExamples
import TranscendentalSyntax.ProofStructureTestExistence

/-!
# The constellations of `⊢ X⊥ ⅋ X`, with nothing computed by hand

A calibration of `ProofStructureTestExistence` (#135) on #201's `parAxiom`, the axiom `(0, 1)`
under the par `2 = 0 ⅋ 1`, whose conclusion is labelled by `⊢ X⊥ ⅋ X`
(`SequentTestsExamples`). Only well-formedness, cut-freeness and the typing are checked, by
`decide` and `rfl`; the constellations' existence then follows from the general theorems, with
none computed.

- **The constellations exist** (`parAxiom_constructed`): its vehicles `+c.Φ^ax_S` and
  `+t.Φ^ax_S`, its computational content, its adapters, and its test for each switching.
- **Every switching of the structure comes from one of the sequent**
  (`parAxiom_switching`).
- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
  to the renaming of roots** (`parAxiom_prop_5_7`): for each switching, a switching of
  `⊢ X⊥ ⅋ X`, the test and the adapters, adapters for the vehicle beside the sequent's test,
  whose executions' entries correspond by `μ`.
- **Lemma 5.2 in Prop 5.9's instance (i)** (`parAxiom_instance_i`): for every switching `ϕ` of
  the sequent, the identity of entries, and `⊥^fin` and `⊥^1` against the vehicle carried to
  the execution and to the structure's test.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestExistenceExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples SequentTestsExamples

/-- **`⊢ X⊥ ⅋ X`'s constellations exist**, from its well-formedness and typing alone: the
vehicles with either colour, the computational content, the adapters and the test of each
switching. -/
theorem parAxiom_constructed :
    parAxiom.vehicle?.isSome ∧ parAxiom.testVehicle?.isSome ∧
      parAxiom.computationalContent?.isSome ∧ parAxiom.adapters?.isSome ∧
      ∀ b : Bool, (parAxiom.test? [b]).isSome :=
  ⟨vehicle?_isSome parAxiom_wellFormed parAxiom_wellTyped.1,
    testVehicle?_isSome parAxiom_wellFormed parAxiom_wellTyped.1,
    computationalContent?_isSome_of_wellTyped parAxiom_wellFormed parAxiom_wellTyped.1,
    adapters?_isSome parAxiom_wellFormed parAxiom_wellTyped.1,
    fun _ => test?_isSome parAxiom_wellFormed parAxiom_wellTyped.1 rfl⟩

/-- **Each switching of `parAxiom` comes from a switching of its sequent.** -/
theorem parAxiom_switching (b : Bool) : ∃ ϕ : SequentVertex → Bool, parAxiom.switchingOf ϕ = [b] :=
  exists_switchingOf parAxiom_wellFormed parAxiom_cutFree parAxiom_wellTyped.1 rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
to the renaming of roots, for `⊢ X⊥ ⅋ X`**: for each switching of the structure, a switching
`ϕ` of the sequent that gives it, the test, the adapters and the vehicle, the adapters being
adapters for the vehicle beside `Test(⊢ X⊥ ⅋ X)^ϕ`, and the entries of
`Ex(Test(⊢ X⊥ ⅋ X)^ϕ ⊎ Φ)` those of `Ex(Φ_S^{test(ϕ)})` renamed. -/
theorem parAxiom_prop_5_7 (b : Bool) :
    ∃ (ϕ : SequentVertex → Bool) (R A V : RawConstellation signature),
      parAxiom.switchingOf ϕ = [b] ∧ parAxiom.test? [b] = some R ∧ parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      (∀ {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest parAxiomSequent ϕ)).IsAdapter s) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
          selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
          UnorderedAlphaStar.mapHeads (testRenaming parAxiom_wellFormed parAxiom_cutFree) t = s :=
  exists_sequentTest_entries hMGU parAxiom_wellFormed parAxiom_cutFree parAxiom_wellTyped.1
    parAxiom_wellTyped.2 rfl

/-- **Lemma 5.2 in Prop 5.9's instance (i) for `⊢ X⊥ ⅋ X`, with nothing computed**: for every
switching `ϕ` of the sequent, the identity of entries, and `⊥^fin` and `⊥^1` against the vehicle
carried to the execution and to the structure's test. -/
theorem parAxiom_instance_i (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, parAxiom.adapters? = some A ∧
      parAxiom.testVehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest parAxiomSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT =
        rayInjectiveExecutionEntries hMGU
          (((sequentTest parAxiomSequent ϕ).disjointUnion A).disjointUnion V) selectCT) ∧
    (∃ R A V : RawConstellation signature, parAxiom.test? (parAxiom.switchingOf ϕ) = some R ∧
      parAxiom.adapters? = some A ∧ parAxiom.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT R V)) ∧
    (∃ R A V : RawConstellation signature, parAxiom.test? (parAxiom.switchingOf ϕ) = some R ∧
      parAxiom.adapters? = some A ∧ parAxiom.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest parAxiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT R V)) :=
  ⟨sequentTest_vehicle_entries_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_test_orthogonalFin_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ,
    sequentTest_test_orthogonalOne_of_wellTyped hMGU parAxiom_wellFormed parAxiom_cutFree
      parAxiom_wellTyped.1 parAxiom_wellTyped.2 ϕ⟩

end TranscendentalSyntax.MLL.ProofStructureTestExistenceExamples
