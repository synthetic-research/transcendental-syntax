import Calibration.SequentTestsExamples
import TranscendentalSyntax.ProofStructureTestExistence

/-!
# Three typed cut-free structures, with nothing computed by hand

A calibration of `ProofStructureTestExistence` (#135) on three structures: #201's `parAxiom`,
the axiom `(0, 1)` under the par `2 = 0 ⅋ 1`, whose conclusion is labelled by `⊢ X⊥ ⅋ X`
(`SequentTestsExamples`); the axiom `(0, 1)` alone, whose conclusions are labelled by
`⊢ X⊥, X`; and `tensorUnderPar`, whose conclusions are labelled by `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`.
Only well-formedness, cut-freeness and the typing are checked, by `decide` and `rfl`; the
constellations' existence then follows from the general theorems, with none computed.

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
- **`⊢ X⊥, X` under `SequentTests`' reading** (#216's review). Prop 5.7's existential form
  holds, up to the renaming of roots (`axiom_prop_5_7`), and so does Lemma 5.2 in instance (i)
  (`axiom_instance_i`). Both formulas are atomic, and `SequentTests` keeps their conclusion
  stars. Read literally, Def 5.4 removes those stars too, the test is empty, and Prop 5.7
  fails even up to a renaming of heads (`SequentTestsLiteralExamples.literal_prop_5_7_fails`).
- **A nested fixture with two conclusions** (#224's review). `tensorUnderPar` has the axioms
  `(0, 1)` and `(2, 3)`, the tensor `4 = 1 ⊗ 2`, and the par `5 = 0 ⅋ 4` above it; its
  conclusions `3` and `5` are labelled by `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` (`tensorUnderPar_facts`). Its
  constellations exist (`tensorUnderPar_constructed`), and Prop 5.7
  (`tensorUnderPar_prop_5_7`) and Lemma 5.2 in instance (i) (`tensorUnderPar_instance_i`)
  hold for it. `ProofStructureTestClassesExamples` gives its instances counting classes.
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

/-! ## `⊢ X⊥, X`, under `SequentTests`' reading -/

/-- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
to the renaming of roots, for `⊢ X⊥, X` under `SequentTests`' reading** (#216's review): the
axiom `(0, 1)` with both ends conclusions (`SequentTestsExamples.axiomStructure`) has no par,
so its one switching is the empty one. A switching `ϕ` of the sequent gives it, the adapters
are adapters for the vehicle beside `Test(⊢ X⊥, X)^ϕ`, and the entries of
`Ex(Test(⊢ X⊥, X)^ϕ ⊎ Φ)` are those of `Ex(Φ_S^{test})` renamed. Read literally, Def 5.4
rejects both atomic formulas, conclusion stars included, and no renaming makes the entries
correspond (`SequentTestsLiteralExamples.literal_prop_5_7_fails`). -/
theorem axiom_prop_5_7 :
    ∃ (ϕ : SequentVertex → Bool) (R A V : RawConstellation signature),
      axiomStructure.switchingOf ϕ = [] ∧ axiomStructure.test? [] = some R ∧
      axiomStructure.adapters? = some A ∧ axiomStructure.testVehicle? = some V ∧
      (∀ {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest axiomSequent ϕ)).IsAdapter s) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((sequentTest axiomSequent ϕ).disjointUnion A)
          selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
          UnorderedAlphaStar.mapHeads (testRenaming axiomStructure_facts.1 rfl) t = s :=
  exists_sequentTest_entries hMGU axiomStructure_facts.1 rfl axiomStructure_facts.2.1
    axiomStructure_facts.2.2 rfl

/-- **Lemma 5.2 in Prop 5.9's instance (i) for `⊢ X⊥, X`, with nothing computed**: for every
switching `ϕ` of the sequent, the identity of entries, and `⊥^fin` and `⊥^1` against the
vehicle carried to the structure's test. -/
theorem axiom_instance_i (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, axiomStructure.adapters? = some A ∧
      axiomStructure.testVehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest axiomSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT =
        rayInjectiveExecutionEntries hMGU
          (((sequentTest axiomSequent ϕ).disjointUnion A).disjointUnion V) selectCT) ∧
    (∃ R A V : RawConstellation signature,
      axiomStructure.test? (axiomStructure.switchingOf ϕ) = some R ∧
      axiomStructure.adapters? = some A ∧ axiomStructure.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest axiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT R V)) ∧
    (∃ R A V : RawConstellation signature,
      axiomStructure.test? (axiomStructure.switchingOf ϕ) = some R ∧
      axiomStructure.adapters? = some A ∧ axiomStructure.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest axiomSequent ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT R V)) :=
  ⟨sequentTest_vehicle_entries_of_wellTyped hMGU axiomStructure_facts.1 rfl
      axiomStructure_facts.2.1 axiomStructure_facts.2.2 ϕ,
    sequentTest_test_orthogonalFin_of_wellTyped hMGU axiomStructure_facts.1 rfl
      axiomStructure_facts.2.1 axiomStructure_facts.2.2 ϕ,
    sequentTest_test_orthogonalOne_of_wellTyped hMGU axiomStructure_facts.1 rfl
      axiomStructure_facts.2.1 axiomStructure_facts.2.2 ϕ⟩

/-! ## A nested fixture with two conclusions: `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` -/

/-- **`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`**: the axioms `(0, 1)` and `(2, 3)`, the tensor `4 = 1 ⊗ 2`, and
the par `5 = 0 ⅋ 4` above it, with no cut. -/
def tensorUnderPar : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 1), (2, 3)]
  tensors := [⟨4, 1, 2⟩]
  pars := [⟨5, 0, 4⟩]
  cuts := []

theorem tensorUnderPar_cutFree : tensorUnderPar.cuts = [] := rfl

/-- The labels `X⊥`, `X`, `Y`, `Y⊥`, `X ⊗ Y` and `X⊥ ⅋ (X ⊗ Y)`. -/
def tensorUnderParLabel (v : Fin 6) : Formula :=
  if v.val = 0 then .negAtom 0 else if v.val = 1 then .atom 0 else if v.val = 2 then .atom 1
  else if v.val = 3 then .negAtom 1 else if v.val = 4 then .tensor (.atom 0) (.atom 1)
  else .par (.negAtom 0) (.tensor (.atom 0) (.atom 1))

/-- The sequent `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`. -/
def tensorUnderParSequent : List Formula :=
  [.negAtom 1, .par (.negAtom 0) (.tensor (.atom 0) (.atom 1))]

/-- **It is well formed and well typed**, its conclusions labelled by
`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`. -/
theorem tensorUnderPar_facts :
    tensorUnderPar.WellFormed = true ∧ tensorUnderPar.WellTyped tensorUnderParLabel = true ∧
      tensorUnderPar.conclusions.map tensorUnderParLabel = tensorUnderParSequent := by
  decide

/-- **`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`'s constellations exist**, from its well-formedness and typing
alone: the vehicles with either colour, the computational content, the adapters and the test
of each switching. -/
theorem tensorUnderPar_constructed :
    tensorUnderPar.vehicle?.isSome ∧ tensorUnderPar.testVehicle?.isSome ∧
      tensorUnderPar.computationalContent?.isSome ∧ tensorUnderPar.adapters?.isSome ∧
      ∀ b : Bool, (tensorUnderPar.test? [b]).isSome :=
  ⟨vehicle?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1,
    testVehicle?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1,
    computationalContent?_isSome_of_wellTyped tensorUnderPar_facts.1 tensorUnderPar_facts.2.1,
    adapters?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1,
    fun _ => test?_isSome tensorUnderPar_facts.1 tensorUnderPar_facts.2.1 rfl⟩

/-- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
to the renaming of roots, for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`**: for each switching of the structure, a
switching `ϕ` of the sequent that gives it, the test, the adapters and the vehicle, the adapters
being adapters for the vehicle beside `Test(⊢ Y⊥, X⊥ ⅋ (X ⊗ Y))^ϕ`, and the entries of
`Ex(Test(⊢ Y⊥, X⊥ ⅋ (X ⊗ Y))^ϕ ⊎ Φ)` those of `Ex(Φ_S^{test(ϕ)})` renamed. -/
theorem tensorUnderPar_prop_5_7 (b : Bool) :
    ∃ (ϕ : SequentVertex → Bool) (R A V : RawConstellation signature),
      tensorUnderPar.switchingOf ϕ = [b] ∧ tensorUnderPar.test? [b] = some R ∧
      tensorUnderPar.adapters? = some A ∧ tensorUnderPar.testVehicle? = some V ∧
      (∀ {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest tensorUnderParSequent ϕ)).IsAdapter s) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU
          ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
          UnorderedAlphaStar.mapHeads
            (testRenaming tensorUnderPar_facts.1 tensorUnderPar_cutFree) t = s :=
  exists_sequentTest_entries hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
    tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 rfl

/-- **Lemma 5.2 in Prop 5.9's instance (i) for `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)`, with nothing
computed**: for every switching `ϕ` of the sequent, the identity of entries, and `⊥^fin` and
`⊥^1` against the vehicle carried to the structure's test. -/
theorem tensorUnderPar_instance_i (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, tensorUnderPar.adapters? = some A ∧
      tensorUnderPar.testVehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest tensorUnderParSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT =
        rayInjectiveExecutionEntries hMGU
          (((sequentTest tensorUnderParSequent ϕ).disjointUnion A).disjointUnion V) selectCT) ∧
    (∃ R A V : RawConstellation signature,
      tensorUnderPar.test? (tensorUnderPar.switchingOf ϕ) = some R ∧
      tensorUnderPar.adapters? = some A ∧ tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT R V)) ∧
    (∃ R A V : RawConstellation signature,
      tensorUnderPar.test? (tensorUnderPar.switchingOf ϕ) = some R ∧
      tensorUnderPar.adapters? = some A ∧ tensorUnderPar.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest tensorUnderParSequent ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT R V)) :=
  ⟨sequentTest_vehicle_entries_of_wellTyped hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ,
    sequentTest_test_orthogonalFin_of_wellTyped hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ,
    sequentTest_test_orthogonalOne_of_wellTyped hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 tensorUnderPar_facts.2.2 ϕ⟩

end TranscendentalSyntax.MLL.ProofStructureTestExistenceExamples
