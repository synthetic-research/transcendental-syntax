import Calibration.ProofStructureTestExecutionExamples
import TranscendentalSyntax.SequentTests

/-!
# Tests of sequents, and adapters

A calibration of `SequentTests` (ES2022 Defs 5.4 and 5.6, #135). Vertices of a sequent's
syntax hypergraph are named `(i, π)`, the formula's index and the route from its root;
`q_{(i, π)}` is the symbol `9 + 4m` for the code `m` of `(i, π)`.

- **`⊢ X⊥ ⅋ X`** (`parAxiomSequent`). Its test switched left is
  `[−c.q_{(0,l)}(g·X), +c.q_{(0,ε)}(g·X)] + [−c.q_{(0,r)}(g·X)] +
  [−c.q_{(0,ε)}(g·X), q_{(0,ε)}(X)]` (`parAxiom_sequentTest_left`), and switched right
  `[−c.q_{(0,l)}(g·X)] + [−c.q_{(0,r)}(g·X), +c.q_{(0,ε)}(g·X)] +
  [−c.q_{(0,ε)}(g·X), q_{(0,ε)}(X)]` (`parAxiom_sequentTest_right`): #198's test of
  `parAxiom` without its atom stars, with `q` for `p`. The symbols are `13`, `21` and
  `29` (`parAxiom_symbols`).
- **Figure 31's `⊢ X1 ⊗ X2, X1⊥ ⅋ X2⊥`** (`figure31Sequent`): the tensor's star, the par's
  two stars and the two conclusion stars, for each switching (`figure31_sequentTest`).
- **The adapters of `parAxiom`** (`parAxiom_adapters`): `[−t.p₂(l·X), +c.q_{(0,l)}(g·X)]`
  and `[−t.p₂(r·X), +c.q_{(0,r)}(g·X)]`. The structure is well typed for `X⊥ ⅋ X`
  (`parAxiom_wellTyped`), so they are adapters for its vehicle beside each test of its
  sequent (`parAxiom_isAdapter`).
- **The names of `parAxiom`'s positions** (`parAxiom_names`): `0 ↦ (0, l)`, `1 ↦ (0, r)`,
  `2 ↦ (0, ε)`, as `name?_injective` and `name?_isVertex` say.
- **An atomic sequent, `⊢ X⊥, X`** (`axiomSequent`, the note's second reading point). Its
  syntax trees have no non-atomic vertex, but its test keeps the two conclusion stars
  (`axiom_sequentTest`), under the reading of Def 5.4 taken here. The adapters of the one
  axiom (`axiomStructure`) link to them (`axiom_isAdapter`). Had "reject the translation
  of atomic formulas" removed the conclusion stars too, the test would be empty and the
  adapters' `+c` rays unpartnered.
-/

namespace TranscendentalSyntax.MLL.SequentTestsExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples

/-! ## `⊢ X⊥ ⅋ X` -/

/-- The sequent `⊢ X⊥ ⅋ X`. -/
def parAxiomSequent : List Formula := [.par (.negAtom 0) (.atom 0)]

/-- `±c.q_w(g·X)`. -/
private def qRay (positive : Bool) (i : Nat) (π : List Branch) : Term signature :=
  vertexRay positive (i, π)

/-- **Its test switched left.** -/
theorem parAxiom_sequentTest_left :
    sequentTest parAxiomSequent (fun _ => false) = RawConstellation.ofList
      [binaryStar (qRay false 0 [.left]) (qRay true 0 []), unaryStar (qRay false 0 [.right]),
        binaryStar (qRay false 0 []) (vertexTerm (0, []) X)] :=
  rfl

/-- **Its test switched right.** -/
theorem parAxiom_sequentTest_right :
    sequentTest parAxiomSequent (fun _ => true) = RawConstellation.ofList
      [unaryStar (qRay false 0 [.left]), binaryStar (qRay false 0 [.right]) (qRay true 0 []),
        binaryStar (qRay false 0 []) (vertexTerm (0, []) X)] :=
  rfl

/-- **The symbols of its vertices**: `13` for the root, `21` and `29` for its premises. -/
theorem parAxiom_symbols :
    sequentSymbol (SequentVertex.code (0, [])) = 13 ∧
      sequentSymbol (SequentVertex.code (0, [.left])) = 21 ∧
      sequentSymbol (SequentVertex.code (0, [.right])) = 29 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Figure 31 -/

/-- ES2022 Figure 31's sequent, `⊢ X1 ⊗ X2, X1⊥ ⅋ X2⊥`. -/
def figure31Sequent : List Formula :=
  [.tensor (.atom 1) (.atom 2), .par (.negAtom 1) (.negAtom 2)]

/-- **Its tests**: the tensor's star, the par's two stars switched by `b`, and the two
conclusion stars. -/
theorem figure31_sequentTest (b : Bool) :
    sequentTest figure31Sequent (fun _ => b) = RawConstellation.ofList
      ([ternaryStar (qRay false 0 [.left]) (qRay false 0 [.right]) (qRay true 0 [])] ++
        parVertexStars 1 [] b ++
        [binaryStar (qRay false 0 []) (vertexTerm (0, []) X),
          binaryStar (qRay false 1 []) (vertexTerm (1, []) X)]) := by
  cases b <;> rfl

/-! ## The adapters of `parAxiom` -/

/-- The labels of `parAxiom`: `X⊥`, `X` and `X⊥ ⅋ X`. -/
def parAxiomLabel (v : Fin 3) : Formula :=
  if v.val = 0 then .negAtom 0 else if v.val = 1 then .atom 0 else .par (.negAtom 0) (.atom 0)

theorem parAxiom_wellFormed : parAxiom.WellFormed = true := by decide

/-- **`parAxiom` is well typed**, its conclusion labelled by `⊢ X⊥ ⅋ X`. -/
theorem parAxiom_wellTyped :
    parAxiom.WellTyped parAxiomLabel = true ∧
      parAxiom.conclusions.map parAxiomLabel = parAxiomSequent := by
  decide

/-- **Its adapters**: `[−t.p₂(l·X), +c.q_{(0,l)}(g·X)]` and `[−t.p₂(r·X), +c.q_{(0,r)}(g·X)]`. -/
theorem parAxiom_adapters :
    parAxiom.adapters? = some (RawConstellation.ofList
      [adapterStar (2 : Fin 3) [.left] (0, [.left]),
        adapterStar (2 : Fin 3) [.right] (0, [.right])]) :=
  rfl

/-- **They are adapters** for its vehicle beside each test of its sequent. -/
theorem parAxiom_isAdapter (ϕ : SequentVertex → Bool) {V : RawConstellation signature}
    (hV : parAxiom.testVehicle? = some V) {i : Nat} {s : RawStar signature}
    (hs : RawConstellation.ofList
      [adapterStar (2 : Fin 3) [.left] (0, [.left]),
        adapterStar (2 : Fin 3) [.right] (0, [.right])] i = some s) :
    (V.disjointUnion (sequentTest parAxiomSequent ϕ)).IsAdapter s :=
  adapters_isAdapter_of_typed parAxiom_wellFormed parAxiom_cutFree parAxiom_wellTyped.1
    parAxiom_wellTyped.2 hV parAxiom_adapters ϕ hs

/-- **The names of its positions**: `0 ↦ (0, l)`, `1 ↦ (0, r)`, `2 ↦ (0, ε)`. -/
theorem parAxiom_names :
    parAxiom.name? 0 = some (0, [.left]) ∧ parAxiom.name? 1 = some (0, [.right]) ∧
      parAxiom.name? 2 = some (0, []) :=
  ⟨rfl, rfl, rfl⟩

/-! ## An atomic sequent -/

/-- The sequent `⊢ X⊥, X`. -/
def axiomSequent : List Formula := [.negAtom 0, .atom 0]

/-- **Its test keeps the conclusion stars**, whatever the switching: its trees have no
non-atomic vertex. -/
theorem axiom_sequentTest (ϕ : SequentVertex → Bool) :
    sequentTest axiomSequent ϕ = RawConstellation.ofList
      [binaryStar (qRay false 0 []) (vertexTerm (0, []) X),
        binaryStar (qRay false 1 []) (vertexTerm (1, []) X)] :=
  rfl

/-- The axiom `(0, 1)`, with both ends conclusions. -/
def axiomStructure : ProofStructure 2 where
  live := [0, 1]
  axioms := [(0, 1)]
  tensors := []
  pars := []
  cuts := []

/-- The labels `X⊥` and `X`. -/
def axiomLabel (v : Fin 2) : Formula := if v.val = 0 then .negAtom 0 else .atom 0

theorem axiomStructure_facts :
    axiomStructure.WellFormed = true ∧ axiomStructure.WellTyped axiomLabel = true ∧
      axiomStructure.conclusions.map axiomLabel = axiomSequent := by
  decide

/-- **Its adapters**: `[−t.p₀(X), +c.q_{(0,ε)}(g·X)]` and `[−t.p₁(X), +c.q_{(1,ε)}(g·X)]`. -/
theorem axiom_adapters :
    axiomStructure.adapters? = some (RawConstellation.ofList
      [adapterStar (0 : Fin 2) [] (0, []), adapterStar (1 : Fin 2) [] (1, [])]) :=
  rfl

/-- **They are adapters** for the vehicle beside the sequent's test: their `+c` rays face
the conclusion stars. -/
theorem axiom_isAdapter (ϕ : SequentVertex → Bool) {V : RawConstellation signature}
    (hV : axiomStructure.testVehicle? = some V) {i : Nat} {s : RawStar signature}
    (hs : RawConstellation.ofList
      [adapterStar (0 : Fin 2) [] (0, []), adapterStar (1 : Fin 2) [] (1, [])] i = some s) :
    (V.disjointUnion (sequentTest axiomSequent ϕ)).IsAdapter s :=
  adapters_isAdapter_of_typed axiomStructure_facts.1 rfl axiomStructure_facts.2.1
    axiomStructure_facts.2.2 hV axiom_adapters ϕ hs

end TranscendentalSyntax.MLL.SequentTestsExamples
