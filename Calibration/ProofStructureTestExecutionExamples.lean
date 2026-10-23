import TranscendentalSyntax.ProofStructureTestExecution

/-!
# A cut-free test against its vehicle

A calibration of `ProofStructureTestExecution`. Example 4.20 has a cut, `(7, 8)`, so
the renaming links of a cut-free test do not apply to it; the calibration uses the
smallest cut-free structure with a par link instead, `⊢ X⊥ ⅋ X`: the axiom `(0, 1)`
and the par `2 = 0 ⅋ 1` (`parAxiom`).

- **Its tests.** Both switchings are complete (`parAxiom_choices`), every atom has
  an address (`parAxiom_atoms`), so each gives a test, whose par link gives two
  stars (`parAxiom_test_complete`). Switched left, the test is
  `[−t.p₂(l·X), +c.p₀(g·X)] + [−t.p₂(r·X), +c.p₁(g·X)] + [−c.p₀(g·X), +c.p₂(g·X)] +
  [−c.p₁(g·X)] + [−c.p₂(g·X), p₂(X)]` (`parAxiom_test_left`).
- **H1′.** The structure has no cut (`parAxiom_cutFree`), so each of its tests is
  renaming-linked for `{±c}`, and executing it for `c` only renames its `t`-rays
  (`parAxiom_renamesSelected`).
- **Lemma 5.2's identity**, as sets, against the vehicle `[+t.p₂(l·X), +t.p₂(r·X)]`
  (`parAxiom_testVehicle`), given normalisation (H2) for the test, which is left as
  a hypothesis here (`parAxiom_entries`).
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestExecutionExamples

open SourceStellar ProofStructure

/-- **`⊢ X⊥ ⅋ X`**: the axiom `(0, 1)` and the par `2 = 0 ⅋ 1`, with no cut. -/
def parAxiom : ProofStructure 3 where
  live := [0, 1, 2]
  axioms := [(0, 1)]
  tensors := []
  pars := [⟨2, 0, 1⟩]
  cuts := []

theorem parAxiom_cutFree : parAxiom.cuts = [] := rfl

/-- `−t.p₂(path · X)`. -/
private def tRay (path : List Branch) : Term signature :=
  colouredWith .t false (located (2 : Fin 3) (pathTerm path))

/-- `±c.p_v(g·X)`. -/
private def cRay (positive : Bool) (v : Fin 3) : Term signature :=
  coloured positive (located v gX)

/-- **The atoms' stars**: `[−t.p₂(l·X), +c.p₀(g·X)]` and `[−t.p₂(r·X), +c.p₁(g·X)]`,
the atoms `0` and `1` lying left and right above the conclusion `2`. -/
theorem parAxiom_atoms :
    (parAxiom.axioms.flatMap fun e => [e.1, e.2]).mapM parAxiom.atomTestStar? =
      some [binaryStar (tRay [.left]) (cRay true 0), binaryStar (tRay [.right]) (cRay true 1)] :=
  rfl

/-- **Both switchings are complete**: one choice for the one par link. -/
theorem parAxiom_choices (b : Bool) : [b] ∈ allChoices parAxiom.pars.length := by
  cases b <;> decide

/-- **Each switching gives a test, whose par link gives two stars.** -/
theorem parAxiom_test_complete (b : Bool) :
    (∃ Φ, parAxiom.test? [b] = some Φ) ∧
      ((parAxiom.pars.zip [b]).flatMap (fun lc => parTestStars lc.1 lc.2)).length = 2 := by
  obtain ⟨h, hlen⟩ := test?_complete (parAxiom_choices b) parAxiom_atoms
  exact ⟨⟨_, h⟩, hlen⟩

/-- **The test switched left**, as Def 4.27 gives it. -/
theorem parAxiom_test_left :
    parAxiom.test? [false] = some (RawConstellation.ofList
      [binaryStar (tRay [.left]) (cRay true 0), binaryStar (tRay [.right]) (cRay true 1),
        binaryStar (cRay false 0) (cRay true 2), unaryStar (cRay false 1),
        binaryStar (cRay false 2) (located (2 : Fin 3) X)]) :=
  rfl

/-- **The vehicle**, `[+t.p₂(l·X), +t.p₂(r·X)]`. -/
theorem parAxiom_testVehicle :
    parAxiom.testVehicle? = some (RawConstellation.ofList
      [binaryStar (colouredWith .t true (located (2 : Fin 3) (pathTerm [.left])))
        (colouredWith .t true (located (2 : Fin 3) (pathTerm [.right])))]) :=
  rfl

/-- **H1′ for its tests**, with `A = {±t}` and `B = {±c}`. -/
theorem parAxiom_renamesSelected {b : Bool} {Φ : RawConstellation signature}
    (h : parAxiom.test? [b] = some Φ) : Φ.RenamesSelected selectT selectC :=
  test?_renamesSelected parAxiom_cutFree h

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for its tests, as sets**, given H2 for the test. -/
theorem parAxiom_entries {b : Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : parAxiom.test? [b] = some Φ) (hΨ : parAxiom.testVehicle? = some Ψ)
    (hnorm : Φ.Normalising selectC) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT :=
  test_vehicle_entries hMGU parAxiom_cutFree hΦ hΨ hnorm

end TranscendentalSyntax.MLL.ProofStructureTestExecutionExamples
