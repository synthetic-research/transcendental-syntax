import TranscendentalSyntax.SequentTestClasses

/-!
# Two pars, three conclusions: `⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`

A second end-to-end fixture for Prop 5.7 and Lemma 5.2's two instances, which the reviews of
#217 and #222 asked for: several conclusions, two pars whose switchings vary independently, a
tensor above a par, and repeated labels. `X⊥ ⅋ X` labels both a conclusion and a premise of
the tensor, which lies in another conclusion, so the sequent's names must tell the two copies
apart by their formula's index as well as by their path.

- **The structure** (`twoPars`): the axioms `(0, 1)`, `(3, 4)` and `(6, 7)`, the pars
  `2 = 0 ⅋ 1` and `5 = 3 ⅋ 4`, and the tensor `8 = 6 ⊗ 5`, with no cut. Its conclusions `2`, `7`
  and `8` are labelled by `⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)` (`twoPars_facts`, by `decide`).
- **The repeated label is named apart** (`twoPars_names`, by `decide`): the conclusion `2` is
  the sequent's vertex `(0, ε)` and the tensor's right premise `5` is `(2, r)`, both labelled
  `X⊥ ⅋ X`. This checks the naming directly, not through the theorems it serves.
- **Its constellations exist** (`twoPars_constructed`), for each of its four switchings.
- **Prop 5.7's existential form, up to the renaming of roots** (`twoPars_prop_5_7`): for each
  switching of the structure, a switching of the sequent gives it, and the entries of the
  sequent's test with its adapters are those of the structure's test, renamed.
- **Lemma 5.2's instance (i)**, for every switching of the sequent: on sets of entries
  (`twoPars_instance_i`), and counting classes through #228 (`twoPars_instance_i_classes`).
- **Lemma 5.2's instance (ii), counting classes** (#224), for each switching of the structure
  (`twoPars_instance_ii_classes`), and the comparison of the two instances
  (`twoPars_instances_classes`).

The structure is correct for MLL+MIX but not for MLL (`twoPars_correctness`): the component
of its first conclusion is apart from the rest. Prop 5.7 and Lemma 5.2's instances do not need
correctness. No execution is computed: the hypotheses are checked by `decide` and `rfl`, and
the general theorems do the rest.
-/

namespace TranscendentalSyntax.MLL.TwoParsExamples

open SourceStellar ProofStructure

/-- **`⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`**: the axioms `(0, 1)`, `(3, 4)` and `(6, 7)`, the pars
`2 = 0 ⅋ 1` and `5 = 3 ⅋ 4`, and the tensor `8 = 6 ⊗ 5`, with no cut. -/
def twoPars : ProofStructure 9 where
  live := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  axioms := [(0, 1), (3, 4), (6, 7)]
  tensors := [⟨8, 6, 5⟩]
  pars := [⟨2, 0, 1⟩, ⟨5, 3, 4⟩]
  cuts := []

theorem twoPars_cutFree : twoPars.cuts = [] := rfl

/-- The labels: `X⊥` and `X` at `0`, `1` and again at `3`, `4`; `X⊥ ⅋ X` at both pars `2` and
`5`; `Y` and `Y⊥` at `6` and `7`; and `Y ⊗ (X⊥ ⅋ X)` at `8`. -/
def twoParsLabel (v : Fin 9) : Formula :=
  if v.val = 0 ∨ v.val = 3 then .negAtom 0 else if v.val = 1 ∨ v.val = 4 then .atom 0
  else if v.val = 2 ∨ v.val = 5 then .par (.negAtom 0) (.atom 0)
  else if v.val = 6 then .atom 1 else if v.val = 7 then .negAtom 1
  else .tensor (.atom 1) (.par (.negAtom 0) (.atom 0))

/-- The sequent `⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`. -/
def twoParsSequent : List Formula :=
  [.par (.negAtom 0) (.atom 0), .negAtom 1, .tensor (.atom 1) (.par (.negAtom 0) (.atom 0))]

/-- **It is well formed and well typed**, its conclusions labelled by
`⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`. -/
theorem twoPars_facts :
    twoPars.WellFormed = true ∧ twoPars.WellTyped twoParsLabel = true ∧
      twoPars.conclusions.map twoParsLabel = twoParsSequent := by
  decide

/-- **The two occurrences of `X⊥ ⅋ X` are named apart** (#239's review): the conclusion `2`
is the sequent's vertex `(0, ε)` and the tensor's right premise `5` is `(2, r)`, although
both are labelled `X⊥ ⅋ X`; their atoms are named below them, `0` and `1` as `(0, l)` and
`(0, r)`, `3` and `4` as `(2, r·l)` and `(2, r·r)`. -/
theorem twoPars_names :
    twoParsLabel 2 = twoParsLabel 5 ∧
      twoPars.name? 2 = some (0, []) ∧ twoPars.name? 5 = some (2, [.right]) ∧
      twoPars.name? 0 = some (0, [.left]) ∧ twoPars.name? 1 = some (0, [.right]) ∧
      twoPars.name? 3 = some (2, [.right, .left]) ∧
      twoPars.name? 4 = some (2, [.right, .right]) := by
  decide

/-- **It is correct for MLL+MIX but not for MLL**: its switching graphs are forests, but the
component of the conclusion `2` is apart from that of `7` and `8`. -/
theorem twoPars_correctness : twoPars.CorrectMLL = false ∧ twoPars.CorrectMIX = true := by
  decide +kernel

/-- **Its constellations exist**, from its well-formedness and typing alone: the vehicles with
either colour, the computational content, the adapters and the test of each of its four
switchings. -/
theorem twoPars_constructed :
    twoPars.vehicle?.isSome ∧ twoPars.testVehicle?.isSome ∧
      twoPars.computationalContent?.isSome ∧ twoPars.adapters?.isSome ∧
      ∀ b₁ b₂ : Bool, (twoPars.test? [b₁, b₂]).isSome :=
  ⟨vehicle?_isSome twoPars_facts.1 twoPars_facts.2.1,
    testVehicle?_isSome twoPars_facts.1 twoPars_facts.2.1,
    computationalContent?_isSome_of_wellTyped twoPars_facts.1 twoPars_facts.2.1,
    adapters?_isSome twoPars_facts.1 twoPars_facts.2.1,
    fun _ _ => test?_isSome twoPars_facts.1 twoPars_facts.2.1 rfl⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
to the renaming of roots, for `⊢ X⊥ ⅋ X, Y⊥, Y ⊗ (X⊥ ⅋ X)`**: for each of the structure's four
switchings `[b₁, b₂]`, a switching `ϕ` of the sequent that gives it, the test, the adapters and
the vehicle, the adapters being adapters for the vehicle beside the sequent's test, and the
entries of the sequent's test with its adapters those of the structure's test, renamed. -/
theorem twoPars_prop_5_7 (b₁ b₂ : Bool) :
    ∃ (ϕ : SequentVertex → Bool) (R A V : RawConstellation signature),
      twoPars.switchingOf ϕ = [b₁, b₂] ∧ twoPars.test? [b₁, b₂] = some R ∧
      twoPars.adapters? = some A ∧ twoPars.testVehicle? = some V ∧
      (∀ {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest twoParsSequent ϕ)).IsAdapter s) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((sequentTest twoParsSequent ϕ).disjointUnion A)
          selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
          UnorderedAlphaStar.mapHeads (testRenaming twoPars_facts.1 twoPars_cutFree) t = s :=
  exists_sequentTest_entries hMGU twoPars_facts.1 twoPars_cutFree twoPars_facts.2.1
    twoPars_facts.2.2 rfl

/-- **Lemma 5.2 in Prop 5.9's instance (i), on sets of entries**: for every switching `ϕ` of
the sequent, the identity of entries, and `⊥^fin` and `⊥^1` against the vehicle carried to the
structure's test. -/
theorem twoPars_instance_i (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, twoPars.adapters? = some A ∧
      twoPars.testVehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest twoParsSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT =
        rayInjectiveExecutionEntries hMGU
          (((sequentTest twoParsSequent ϕ).disjointUnion A).disjointUnion V) selectCT) ∧
    (∃ R A V : RawConstellation signature, twoPars.test? (twoPars.switchingOf ϕ) = some R ∧
      twoPars.adapters? = some A ∧ twoPars.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT R V)) ∧
    (∃ R A V : RawConstellation signature, twoPars.test? (twoPars.switchingOf ϕ) = some R ∧
      twoPars.adapters? = some A ∧ twoPars.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT R V)) :=
  ⟨sequentTest_vehicle_entries_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ,
    sequentTest_test_orthogonalFin_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ,
    sequentTest_test_orthogonalOne_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ⟩

/-- **Lemma 5.2's instance (i), counting classes** (#228): for every switching `ϕ` of the
sequent, with `T` the sequent's test with its adapters, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are
equivalent presentations, and `T` is `⊥^fin`, and `⊥^1`, to the vehicle, counting classes,
exactly when `Ex(T)` is. -/
theorem twoPars_instance_i_classes (ϕ : SequentVertex → Bool) :
    (∃ A V : RawConstellation signature, twoPars.adapters? = some A ∧
      twoPars.testVehicle? = some V ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest twoParsSequent ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU
          (((sequentTest twoParsSequent ϕ).disjointUnion A).disjointUnion V) selectCT)) ∧
    (∃ A V : RawConstellation signature, twoPars.adapters? = some A ∧
      twoPars.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest twoParsSequent ϕ).disjointUnion A)
            selectCT) V)) ∧
    (∃ A V : RawConstellation signature, twoPars.adapters? = some A ∧
      twoPars.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest twoParsSequent ϕ).disjointUnion A)
            selectCT) V)) :=
  ⟨sequentTest_vehicle_executionRaw_presentationEquivalent_of_wellTyped hMGU twoPars_facts.1
      twoPars_cutFree twoPars_facts.2.1 twoPars_facts.2.2 ϕ,
    sequentTest_vehicle_orthogonalFinClasses_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ,
    sequentTest_vehicle_orthogonalOneClasses_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ⟩

/-- **Lemma 5.2's instance (ii), counting classes** (#224): for each of the structure's four
switchings, with `Φ` the test and `Ψ` the vehicle, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are
equivalent presentations, and `Φ` is `⊥^fin`, and `⊥^1`, to `Ψ`, counting classes, exactly when
`Ex(Φ)` is. -/
theorem twoPars_instance_ii_classes (b₁ b₂ : Bool) :
    (∃ Φ Ψ : RawConstellation signature, twoPars.test? [b₁, b₂] = some Φ ∧
      twoPars.testVehicle? = some Ψ ∧
      (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT)) ∧
    (∃ Φ Ψ : RawConstellation signature, twoPars.test? [b₁, b₂] = some Φ ∧
      twoPars.testVehicle? = some Ψ ∧
      (OrthogonalFinClasses selectCT Φ Ψ ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ)) ∧
    (∃ Φ Ψ : RawConstellation signature, twoPars.test? [b₁, b₂] = some Φ ∧
      twoPars.testVehicle? = some Ψ ∧
      (OrthogonalOneClasses selectCT Φ Ψ ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ)) :=
  ⟨test_vehicle_executionRaw_presentationEquivalent_of_wellTyped hMGU twoPars_facts.1
      twoPars_cutFree twoPars_facts.2.1 rfl,
    test_vehicle_orthogonalFinClasses_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 rfl,
    test_vehicle_orthogonalOneClasses_of_wellTyped hMGU twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 rfl⟩

/-- **Instance (i) against instance (ii), counting classes** (#224): for every switching `ϕ`
of the sequent, the sequent's test with its adapters is `⊥^fin`, and `⊥^1`, to the vehicle,
counting classes, exactly when the structure's test for the switching that `ϕ` gives is. -/
theorem twoPars_instances_classes (ϕ : SequentVertex → Bool) :
    (∃ R A V : RawConstellation signature, twoPars.test? (twoPars.switchingOf ϕ) = some R ∧
      twoPars.adapters? = some A ∧ twoPars.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT R V)) ∧
    (∃ R A V : RawConstellation signature, twoPars.test? (twoPars.switchingOf ϕ) = some R ∧
      twoPars.adapters? = some A ∧ twoPars.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest twoParsSequent ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT R V)) :=
  ⟨sequentTest_test_orthogonalFinClasses_of_wellTyped twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ,
    sequentTest_test_orthogonalOneClasses_of_wellTyped twoPars_facts.1 twoPars_cutFree
      twoPars_facts.2.1 twoPars_facts.2.2 ϕ⟩

end TranscendentalSyntax.MLL.TwoParsExamples
