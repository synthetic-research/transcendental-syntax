import Calibration.ProofStructureExamples
import TranscendentalSyntax.ProofStructureTests

/-!
# Tests of ES2022's proof-structures

A calibration of `ProofStructureTests` (ES2022 Def 4.27 and §4.3's colours), with
ES2022's numbering of positions (position `0` is unused), as in
`ProofStructureExamples`.

- **Figure 29.** `figure29` has the axiom `(1, 2)` and the tensor `3 = 1 ⊗ 2`: an
  incorrect structure, whose correctness hypergraph has a cycle. Its test, with no
  par link to switch, is the one Figure 29 prints (`figure29_test`):
  `[−t.p₃(l·X), +c.p₁(g·X)] + [−t.p₃(r·X), +c.p₂(g·X)] + [−c.p₁(g·X), −c.p₂(g·X),
  +c.p₃(g·X)] + [−c.p₃(g·X), p₃(X)]`. Figure 29 prints the second star with `+t`, a
  misprint for Def 4.27's `−t.addr_S(2, X)`. The vehicle it faces is
  `[+t.p₃(l·X), +t.p₃(r·X)]` (`figure29_testVehicle`).
- **Example 4.20, both switchings.** `ProofStructureExamples.example420` has every
  kind of link: three axioms, the tensor `8 = 4 ⊗ 5`, the par `7 = 1 ⅋ 2`, the cut
  `(7, 8)`, and the conclusions `3` and `6`. Its test switched left
  (`example420_test_left`) and right (`example420_test_right`) has six atom stars,
  `[−t.addr_S(v, X), +c.p_v(g·X)]` with the addresses of Def 4.9, the tensor's
  star, the par's two stars, which differ between the switchings, the two
  conclusions' stars, and the cut's star `[−c.p₇(X), −c.p₈(X)]`.
- **The facts of `ProofStructureTests` apply.** For both switchings the test and the
  vehicle are objective, no ray of the vehicle has a colour in `{±c}`, and
  `{±c} ∪ {±t}` and `{±c}` give the same links on the test
  (`example420_test_facts`).
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestExamples

open SourceStellar ProofStructure ProofStructureExamples

/-- `−t.p_v(path · X)`, an atom's address coloured `−t`. -/
private def tRay {n : Nat} (v : Fin n) (path : List Branch) : Term signature :=
  colouredWith .t false (located v (pathTerm path))

/-- `+t.p_v(path · X)`, an end of an axiom in the vehicle the tests face. -/
private def vRay {n : Nat} (v : Fin n) (path : List Branch) : Term signature :=
  colouredWith .t true (located v (pathTerm path))

/-- `±c.p_v(g·X)`. -/
private def cRay {n : Nat} (positive : Bool) (v : Fin n) : Term signature :=
  coloured positive (located v gX)

/-! ## Figure 29 -/

/-- ES2022 Figure 29's proof-structure: the axiom `(1, 2)` and the tensor
`3 = 1 ⊗ 2`. -/
def figure29 : ProofStructure 4 where
  live := [1, 2, 3]
  axioms := [(1, 2)]
  tensors := [⟨3, 1, 2⟩]
  pars := []
  cuts := []

/-- **Its test is the printed one** (with `−t` on the second star). -/
theorem figure29_test :
    figure29.test? [] = some (RawConstellation.ofList
      [binaryStar (tRay (3 : Fin 4) [.left]) (cRay true (1 : Fin 4)),
        binaryStar (tRay (3 : Fin 4) [.right]) (cRay true (2 : Fin 4)),
        ternaryStar (cRay false (1 : Fin 4)) (cRay false (2 : Fin 4)) (cRay true (3 : Fin 4)),
        binaryStar (cRay false (3 : Fin 4)) (located (3 : Fin 4) X)]) := rfl

/-- **The vehicle it faces is the printed one**: `[+t.p₃(l·X), +t.p₃(r·X)]`. -/
theorem figure29_testVehicle :
    figure29.testVehicle? = some (RawConstellation.ofList
      [binaryStar (vRay (3 : Fin 4) [.left]) (vRay (3 : Fin 4) [.right])]) := rfl

/-- **Figure 29's structure is not correct**, even for MLL+MIX: its switching graph
has the cycle of the axiom and the tensor. -/
theorem figure29_not_correctMIX : figure29.CorrectMIX = false := by decide

/-! ## Example 4.20 -/

/-- The six atom stars of Example 4.20's test: `1` and `2` lie above the par `7`, `4`
and `5` above the tensor `8`, and `3` and `6` are conclusions. -/
private def atoms420 : List (RawStar signature) :=
  [binaryStar (tRay (7 : Fin 9) [.left]) (cRay true (1 : Fin 9)),
    binaryStar (tRay (7 : Fin 9) [.right]) (cRay true (2 : Fin 9)),
    binaryStar (tRay (3 : Fin 9) []) (cRay true (3 : Fin 9)),
    binaryStar (tRay (8 : Fin 9) [.left]) (cRay true (4 : Fin 9)),
    binaryStar (tRay (8 : Fin 9) [.right]) (cRay true (5 : Fin 9)),
    binaryStar (tRay (6 : Fin 9) []) (cRay true (6 : Fin 9))]

/-- The stars after the par's: the conclusions `3` and `6`, then the cut `(7, 8)`. -/
private def rest420 : List (RawStar signature) :=
  [binaryStar (cRay false (3 : Fin 9)) (located (3 : Fin 9) X),
    binaryStar (cRay false (6 : Fin 9)) (located (6 : Fin 9) X),
    binaryStar (coloured false (located (7 : Fin 9) X)) (coloured false (located (8 : Fin 9) X))]

/-- **Its test switched left** (`⅋L`): the par's stars are
`[−c.p₁(g·X), +c.p₇(g·X)]` and `[−c.p₂(g·X)]`. -/
theorem example420_test_left :
    example420.test? [false] = some (RawConstellation.ofList (atoms420 ++
      [ternaryStar (cRay false (4 : Fin 9)) (cRay false (5 : Fin 9)) (cRay true (8 : Fin 9)),
        binaryStar (cRay false (1 : Fin 9)) (cRay true (7 : Fin 9)),
        unaryStar (cRay false (2 : Fin 9))] ++ rest420)) := rfl

/-- **Its test switched right** (`⅋R`): the par's stars are `[−c.p₁(g·X)]` and
`[−c.p₂(g·X), +c.p₇(g·X)]`. -/
theorem example420_test_right :
    example420.test? [true] = some (RawConstellation.ofList (atoms420 ++
      [ternaryStar (cRay false (4 : Fin 9)) (cRay false (5 : Fin 9)) (cRay true (8 : Fin 9)),
        unaryStar (cRay false (1 : Fin 9)),
        binaryStar (cRay false (2 : Fin 9)) (cRay true (7 : Fin 9))] ++ rest420)) := rfl

/-- **An incomplete switching gives no test**: Example 4.20 has one par link, so with
no choice for it `test?` is `none`, not a test without par stars. -/
theorem example420_test_missing : example420.test? [] = none := rfl

/-- **Nor does a surplus choice**: Figure 29's structure has no par link. -/
theorem figure29_test_surplus : figure29.test? [true] = none := rfl

/-- **The facts of `ProofStructureTests`, on Example 4.20**: for each switching, the
test is objective and gives the same links for `{±c} ∪ {±t}` as for `{±c}`, and the
vehicle it faces is objective with no ray coloured `c`. -/
theorem example420_test_facts (right : Bool) :
    ∃ Φ Ψ, example420.test? [right] = some Φ ∧ example420.testVehicle? = some Ψ ∧
      Φ.Objective ∧ Φ.SameLinks (fun b f => selectC b f ∨ selectT b f) selectC ∧
      Ψ.Objective ∧ Ψ.NoSelectedRay selectC := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, example420.test? [right] = some Φ := by
    cases right
    · exact ⟨_, example420_test_left⟩
    · exact ⟨_, example420_test_right⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, example420.testVehicle? = some Ψ := ⟨_, rfl⟩
  exact ⟨Φ, Ψ, hΦ, hΨ, test?_objective hΦ, test?_sameLinks hΦ, vehicleWith?_objective hΨ,
    testVehicle?_noSelectedRay hΨ⟩

end TranscendentalSyntax.MLL.ProofStructureTestExamples
