import Calibration.ProofStructureTestCutsExamples
import TranscendentalSyntax.ProofStructureTestUnionCuts

/-!
# Tests with cuts beside their vehicles

A calibration of `CorrectionGraphsCuts` and `ProofStructureTestUnionCuts` (#135, T5): ES2022
Lemma 4.28 and Thm 4.31 for structures with cuts.

- **The ax/cut redex** (#236's `axCut`: the axioms `(0, 1)` and `(2, 3)`, the cut `(1, 2)`).
  It is well typed and MLL-correct (`axCut_correctMLL`): its switching graph is the path
  `0 – 1 – 2 – 3`, the cut's edge joining `1` and `2`.
  - By Lemma 4.28 with cuts, the dependency graph of its test beside its vehicle is acyclic and
    connected (`axCut_union_dependency`).
  - The union's links are #232's matchings (`axCut_cutMatched`).
  - It passes its test: one class, whose entry is `[p₀(X), p₃(X)]` (`axCut_entries`,
    `axCut_conclusionRoots`), also on sets of entries (`axCut_entries_eq`).
- **ES2022 Example 4.20**, whose cut joins a par to a tensor, passes both its tests, with the
  entry `[p₃(X), p₆(X)]` (`example420_passes`).
- **The vicious circle** (`vicious`): the axiom `(0, 1)` cut against itself. The library's
  Def 4.1 admits it (`vicious_wellFormed`): the cut's two ends are the axiom's two positions,
  each used once. It is well typed, has no conclusion, and is not MLL-correct.
  - Its test is computed (`vicious_test`), and the union's dependency graph has a cycle
    (`vicious_not_dependencyAcyclic`), so infinitely many classes.
  - Every class has the empty entry (`vicious_entry`), so on sets of entries `⊥^R` and `⊥^fin`
    hold while counting classes `⊥^fin` fails (`vicious_orthogonal`).
  - So on sets of entries it passes each of its tests (`vicious_set_reading`): Thm 4.31 (⇐)
    fails on sets for a structure with no conclusion. So does the MLL+MIX criterion on sets,
    which #242 proves without cuts: the vicious circle is not MLL+MIX-correct, yet its one
    test has finitely many entries (`vicious_mix_set_reading`).
- **ES2022 Example 4.21**, not even MLL+MIX-correct and with no conclusion, passes each test on
  sets of entries (`example421_set_reading`). Counting classes some test fails
  (`example421_class_reading`).
- **A proof-net beside a vicious circle** (`axCutVicious`) has the conclusions `0` and `3`, so
  Thm 4.31 holds on sets of entries, and its test fails (`axCutVicious_fails`): the closed
  cycle's classes add the entry `[]`.

Every statement comes from the general theorems; only the structures' facts are checked by
`decide` and `rfl`.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestUnionCutsExamples

open SourceStellar ProofStructure ProofStructureExamples ProofStructureTestCutsExamples

/-! ## The ax/cut redex -/

/-- The labels of `axCut`: `X₀` at `0` and `2`, `X₀⊥` at `1` and `3`. -/
def axCutLabel (v : Fin 4) : Formula := if v.val % 2 = 0 then .atom 0 else .negAtom 0

theorem axCut_wellTyped : axCut.WellTyped axCutLabel = true := by decide

/-- **`axCut` is MLL-correct**: its one switching graph is the path `0 – 1 – 2 – 3`, the cut
edge joining `1` and `2`. -/
theorem axCut_correctMLL : axCut.CorrectMLL = true := by decide

/-- Its conclusions' roots, `p₀(X)` and `p₃(X)`. -/
theorem axCut_conclusionRoots :
    conclusionRoots axCut = [located (0 : Fin 4) X, located (3 : Fin 4) X] := rfl

/-- **Lemma 4.28 with cuts, on `axCut`**: the dependency graph of its test beside its vehicle is
acyclic and connected, as its switching graph is a tree. The cut edge passes through the cut
star. -/
theorem axCut_union_dependency :
    DependencyAcyclic (axCutTest.disjointUnion axCutVehicle) selectCT ∧
      (axCutTest.disjointUnion axCutVehicle).LinkConnected selectCT :=
  ⟨(dependencyAcyclic_iff_forest_withCuts axCut_wellFormed axCut_test axCut_vehicle).mpr
      (by decide),
    (linkConnected_iff_connected_withCuts axCut_wellFormed axCut_test axCut_vehicle).mpr
      (by decide)⟩

/-- **The union's links are #232's matchings**, with the cut star for `C` and `g·X` for `ρ`. -/
theorem axCut_cutMatched :
    (axCutTest.disjointUnion axCutVehicle).CutMatched selectCT
      (axCut.cutStarAt (axCutTest.disjointUnion axCutVehicle)) fun _ => gX :=
  test_vehicle_cutMatched_withCuts axCut_wellFormed axCut_test axCut_vehicle

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`axCut` passes its test** (ES2022 Thm 4.31 (⇒) with cuts): the union has one class,
whose entry is `[p₀(X), p₃(X)]`. -/
theorem axCut_entries :
    ∃ N, (axCutTest.disjointUnion axCutVehicle).SupportBelow N ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (axCutTest.disjointUnion axCutVehicle)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar axCut :=
  test_vehicle_entries_of_correctMLL_withCuts hMGU axCut_wellFormed axCut_wellTyped
    axCut_correctMLL axCut_test axCut_vehicle

/-- **The same on sets of entries.** -/
theorem axCut_entries_eq (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (axCutTest.disjointUnion axCutVehicle) selectCT s ↔
      s = rootsStar axCut :=
  (correctMLL_iff_entries_withCuts hMGU axCut_wellFormed axCut_wellTyped (by decide)).mp
    axCut_correctMLL [] _ _ axCut_test axCut_vehicle s

/-! ## ES2022 Example 4.20 -/

/-- Its conclusions' roots, `p₃(X)` and `p₆(X)`. -/
theorem example420_conclusionRoots :
    conclusionRoots example420 = [located (3 : Fin 9) X, located (6 : Fin 9) X] := rfl

/-- **Example 4.20 passes each of its tests**: for either switching of its par, the union has
one class, whose entry is `[p₃(X), p₆(X)]`. Its cut joins the par `7` to the tensor `8`. -/
theorem example420_passes (b : Bool) :
    ∃ R V : RawConstellation signature, example420.test? [b] = some R ∧
      example420.testVehicle? = some V ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar example420 := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (show (example420.test? [b]).isSome = true by cases b <;> decide)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show example420.testVehicle?.isSome = true by decide)
  obtain ⟨-, -, hd⟩ := test_vehicle_entries_of_correctMLL_withCuts hMGU (by decide)
    example420_wellTyped example420_correctMLL hR hV
  exact ⟨R, V, hR, hV, hd⟩

/-! ## The vicious circle -/

/-- **The vicious circle**: the axiom `(0, 1)` cut against itself, the shape of each half of
Example 4.21's ⊗/⅋ reduct. It is well formed: the cut's two ends are the two positions. -/
def vicious : ProofStructure 2 where
  live := [0, 1]
  axioms := [(0, 1)]
  tensors := []
  pars := []
  cuts := [(0, 1)]

theorem vicious_wellFormed : vicious.WellFormed = true := by decide

/-- The labels of `vicious`: `X₀` and `X₀⊥`. -/
def viciousLabel (v : Fin 2) : Formula := if v.val = 0 then .atom 0 else .negAtom 0

theorem vicious_wellTyped : vicious.WellTyped viciousLabel = true := by decide

/-- It has no conclusion. -/
theorem vicious_conclusions : vicious.conclusions = [] := rfl

/-- **It is not MLL-correct**: the axiom edge and the cut edge both join `0` and `1`, a cycle of
its switching graph. -/
theorem vicious_not_correctMLL : vicious.CorrectMLL = false := by decide

/-- The star of the atom `v`, its own root: `[−t.p_v(X), +c.p_v(g·X)]`. -/
def viciousAtom (v : Fin 2) : RawStar signature :=
  binaryStar (colouredWith .t false (located v X)) (coloured true (located v gX))

/-- **The test** of `vicious`: its atoms' stars and the cut star `[−c.p₀(X), −c.p₁(X)]`. -/
def viciousTest : RawConstellation signature :=
  RawConstellation.ofList [viciousAtom 0, viciousAtom 1, cutStar ((0 : Fin 2), (1 : Fin 2))]

theorem vicious_test : vicious.test? [] = some viciousTest := rfl

/-- **The vehicle** `[+t.p₀(X), +t.p₁(X)]`. -/
def viciousVehicle : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (colouredWith .t true (located (0 : Fin 2) X))
    (colouredWith .t true (located (1 : Fin 2) X))]

theorem vicious_vehicle : vicious.testVehicle? = some viciousVehicle := rfl

/-- **Lemma 4.28 with cuts**: the union's dependency graph has a cycle, through the vehicle
star, an atom's star, the cut star and the other atom's star. -/
theorem vicious_not_dependencyAcyclic :
    ¬ DependencyAcyclic (viciousTest.disjointUnion viciousVehicle) selectCT := fun h =>
  absurd ((dependencyAcyclic_iff_forest_withCuts vicious_wellFormed vicious_test
    vicious_vehicle).mp h) (by decide)

/-- **So the union has infinitely many classes** (#238), every diagram being correct. -/
theorem vicious_not_orthogonalFinClasses :
    ¬ OrthogonalFinClasses selectCT viciousTest viciousVehicle := by
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow vicious_test vicious_vehicle
  exact RawConstellation.not_finiteClasses_of_not_acyclic_of_diagramsCorrect hN
    (test_vehicle_uniquePartners_withCuts vicious_wellFormed vicious_test vicious_vehicle)
    (test_vehicle_diagramsCorrect_withCuts vicious_wellFormed vicious_test vicious_vehicle)
    vicious_not_dependencyAcyclic

/-- **Every class has the empty entry**, the star of the conclusions' roots: the union has no
free ray. -/
theorem vicious_entry
    (d : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (viciousTest.disjointUnion viciousVehicle)) selectCT) :
    rayInjectiveExecution hMGU d = rootsStar vicious :=
  test_vehicle_entry_of_conclusions_eq_nil hMGU vicious_wellFormed vicious_test vicious_vehicle
    vicious_conclusions d

/-- **On sets of entries the vicious circle passes its test**: `⊥^R` holds, and so `⊥^fin`,
while counting classes `⊥^fin` fails. -/
theorem vicious_orthogonal :
    OrthogonalRoots hMGU selectCT viciousTest viciousVehicle ∧
      OrthogonalFin hMGU selectCT viciousTest viciousVehicle ∧
      ¬ OrthogonalFinClasses selectCT viciousTest viciousVehicle := by
  obtain ⟨o⟩ := union_occurrence_of_live_withCuts vicious_wellFormed vicious_test vicious_vehicle
    (by decide)
  have h := test_vehicle_orthogonalRoots_of_conclusions_eq_nil hMGU vicious_wellFormed
    vicious_test vicious_vehicle vicious_conclusions o
  refine ⟨h, ?_, vicious_not_orthogonalFinClasses⟩
  obtain ⟨N, -, hN⟩ := h
  exact ⟨[(viciousTest.disjointUnion viciousVehicle).roots N],
    fun s hs => List.mem_singleton.mpr ((hN s).mp hs)⟩

/-- **ES2022 Thm 4.31 (⇐) fails on sets of entries with cuts**: the vicious circle is not
MLL-correct, yet it passes each of its tests on sets of entries. Counting classes it fails
them (`vicious_orthogonal`), as `correctMLL_iff_tests_withCuts` says it must. -/
theorem vicious_set_reading :
    vicious.CorrectMLL = false ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        vicious.test? choices = some R → vicious.testVehicle? = some V →
          OrthogonalRoots hMGU selectCT R V :=
  ⟨vicious_not_correctMLL, fun _ _ _ hR hV =>
    let ⟨o⟩ := union_occurrence_of_live_withCuts vicious_wellFormed hR hV (by decide)
    test_vehicle_orthogonalRoots_of_conclusions_eq_nil hMGU vicious_wellFormed hR hV
      vicious_conclusions o⟩

/-- **The MLL+MIX criterion fails on sets of entries with cuts** (#243's review): the vicious
circle has no par, so one switching, and it is not MLL+MIX-correct, yet that switching's test
has finitely many entries, the one entry `[]`. So #242's criterion on sets does not extend to
structures with cuts without a further hypothesis; counting classes it does
(`correctMIX_iff_orthogonalFinClasses_withCuts`). -/
theorem vicious_mix_set_reading :
    vicious.CorrectMIX = false ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        vicious.test? choices = some R → vicious.testVehicle? = some V →
          OrthogonalFin hMGU selectCT R V := by
  refine ⟨by decide, fun choices R V hR hV => ?_⟩
  obtain ⟨s, hs⟩ := OrthogonalRoots.orthogonalOne hMGU selectCT
    ((vicious_set_reading hMGU).2 choices R V hR hV)
  exact ⟨[s], fun s' hs' => List.mem_singleton.mpr ((hs s').mp hs')⟩

/-! ## ES2022 Example 4.21 -/

/-- The labels of Example 4.21: `X₀` at `1` and `3`, `X₀⊥` at `2` and `4`, `X₀ ⅋ X₀` at `5`
and `X₀⊥ ⊗ X₀⊥` at `6`. -/
def label421 (v : Fin 7) : Formula :=
  match v.val with
  | 1 | 3 => .atom 0
  | 2 | 4 => .negAtom 0
  | 5 => .par (.atom 0) (.atom 0)
  | _ => .tensor (.negAtom 0) (.negAtom 0)

theorem example421_wellTyped : example421.WellTyped label421 = true := by decide

/-- It has no conclusion. -/
theorem example421_conclusions : example421.conclusions = [] := rfl

/-- **Example 4.21 passes each of its tests on sets of entries**, though it is not even
MLL+MIX-correct (`example421_not_correctMIX`): it has no conclusion. -/
theorem example421_set_reading (b : Bool) :
    ∃ R V : RawConstellation signature, example421.test? [b] = some R ∧
      example421.testVehicle? = some V ∧ OrthogonalRoots hMGU selectCT R V := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (show (example421.test? [b]).isSome = true by cases b <;> decide)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show example421.testVehicle?.isSome = true by decide)
  obtain ⟨o⟩ := union_occurrence_of_live_withCuts (by decide) hR hV (by decide)
  exact ⟨R, V, hR, hV, test_vehicle_orthogonalRoots_of_conclusions_eq_nil hMGU (by decide) hR hV
    example421_conclusions o⟩

/-- **Counting classes, some test of Example 4.21 fails**, as Thm 4.31 with cuts says. -/
theorem example421_class_reading :
    ¬ ∀ (choices : List Bool) (R V : RawConstellation signature),
      example421.test? choices = some R → example421.testVehicle? = some V →
        (R.disjointUnion V).SingleClass selectCT := fun h =>
  absurd (correctMLL_of_singleClass_withCuts (by decide) example421_wellTyped (by decide) h)
    (by decide)

/-! ## A proof-net beside a vicious circle -/

/-- **`axCut` beside a vicious circle**: the axioms `(0, 1)`, `(2, 3)` and `(4, 5)`, and the
cuts `(1, 2)` and `(4, 5)`. Its conclusions are `0` and `3`. -/
def axCutVicious : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 1), (2, 3), (4, 5)]
  tensors := []
  pars := []
  cuts := [(1, 2), (4, 5)]

theorem axCutVicious_wellFormed : axCutVicious.WellFormed = true := by decide

/-- The labels of `axCutVicious`: `X₀` at the even positions, `X₀⊥` at the odd ones. -/
def axCutViciousLabel (v : Fin 6) : Formula := if v.val % 2 = 0 then .atom 0 else .negAtom 0

theorem axCutVicious_wellTyped : axCutVicious.WellTyped axCutViciousLabel = true := by decide

theorem axCutVicious_not_correctMLL : axCutVicious.CorrectMLL = false := by decide

/-- **On sets of entries it fails its test**: with a conclusion, Thm 4.31 holds on sets of
entries (`correctMLL_iff_entries_withCuts`). The vicious circle's classes add the entry
`[]`. -/
theorem axCutVicious_fails {R V : RawConstellation signature}
    (hR : axCutVicious.test? [] = some R) (hV : axCutVicious.testVehicle? = some V) :
    ¬ ∀ s, rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT s ↔
      s = rootsStar axCutVicious := by
  intro h
  refine absurd ((correctMLL_iff_entries_withCuts hMGU axCutVicious_wellFormed
    axCutVicious_wellTyped (by decide)).mpr fun choices R' V' hR' hV' => ?_) (by decide)
  obtain ⟨hlen, -⟩ := test?_stars hR'
  have hc : choices = [] := List.eq_nil_of_length_eq_zero hlen
  subst hc
  rw [hR] at hR'
  rw [hV] at hV'
  cases hR'
  cases hV'
  exact h

end TranscendentalSyntax.MLL.ProofStructureTestUnionCutsExamples
