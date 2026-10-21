import TranscendentalSyntax.ProofStructureReduction
import TranscendentalSyntax.ProofStructureVehicle

/-!
# ES2022 Examples 4.20 and 4.21

A calibration of `ProofStructures` and `ProofStructureVehicle`, with ES2022's
own numbering of positions (position `0` is unused).

- **Example 4.20, correct cut elimination.** `example420` has the axioms
  `(1, 2)`, `(3, 4)` and `(5, 6)`, the par `7 = 1 ⅋ 2`, the tensor `8 = 4 ⊗ 5`,
  and the cut `(7, 8)`. It is well typed, with conclusions `X₁` and `X₁⊥`
  (`example420_wellTyped`), and correct for MLL (`example420_correctMLL`): a
  ⊗/⅋ cut in an MLL proof-net. Its computational content is the one printed
  (`example420_vehicle`, `example420_cuts`). One ⊗/⅋ step and two ax/cut steps
  (`example420_reduces`) reach the single axiom `(3, 6)`, keeping the conclusions
  `3` and `6` (`example420_normal`). Each step keeps the structure well formed
  and typed by the same labelling, as the general theorems say
  (`example420_steps_typed`).
- **Example 4.21, incorrect cut elimination.** `example421` has the axioms
  `(1, 2)` and `(3, 4)`, the par `5 = 1 ⅋ 3`, the tensor `6 = 2 ⊗ 4`, and the cut
  `(5, 6)`. Its computational content is the one printed (`example421_vehicle`),
  and it is not correct even for MLL+MIX (`example421_not_correctMIX`). Its ⊗/⅋
  step (`example421_step`) gives two axioms, each cut against itself: vicious
  circles. No cut step applies to them (`example421_irreducible`); the reduct that
  #65's cut step allowed is not even well formed (`viciousReduct_not_wellFormed`).
- **MIX.** Two unconnected axioms are correct for MLL+MIX but not for MLL
  (`mix_only`).
- **Cut elimination needs the typing.** `untypable` is well formed
  (`untypable_wellFormed`), but no labelling types it
  (`untypable_not_wellTyped`): its cut joins the tensor `9 = 7 ⊗ 5` to the par
  `10 = 8 ⅋ 6`, whose left premise `8 = 2 ⊗ 4` is a tensor too. Its ⊗/⅋ step
  (`untypable_step`) cuts `7` against `8`, two tensor conclusions, so the reduct
  breaks Def 4.1's constraint on cuts (`untypable₁_not_wellFormed`). From a
  well-typed structure, no step does (`CutStep.wellFormed`).
-/

namespace TranscendentalSyntax.MLL.ProofStructureExamples

open SourceStellar ProofStructure

/-- A ray `±c.p_v(path · X)`. -/
private def ray {n : Nat} (positive : Bool) (v : Fin n) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-! ## Example 4.20 -/

/-- ES2022 Example 4.20's proof-structure. -/
def example420 : ProofStructure 9 where
  live := [1, 2, 3, 4, 5, 6, 7, 8]
  axioms := [(1, 2), (3, 4), (5, 6)]
  tensors := [⟨8, 4, 5⟩]
  pars := [⟨7, 1, 2⟩]
  cuts := [(7, 8)]

/-- Its typing: `X₁` at `1`, `3` and `5`, `X₁⊥` at `2`, `4` and `6`. -/
def label420 (v : Fin 9) : Formula :=
  match v.val with
  | 1 | 3 | 5 => .atom 1
  | 2 | 4 | 6 => .negAtom 1
  | 7 => .par (.atom 1) (.negAtom 1)
  | 8 => .tensor (.negAtom 1) (.atom 1)
  | _ => .atom 0

theorem example420_wellTyped : example420.WellTyped label420 = true := by decide

set_option maxRecDepth 4096 in
/-- **Example 4.20 is an MLL proof-net**, with a cut between a par and a tensor. -/
theorem example420_correctMLL : example420.CorrectMLL = true := by decide

/-- **Its vehicle is the printed one**: `[+c.p₇(l·X), +c.p₇(r·X)]`,
`[+c.p₃(X), +c.p₈(l·X)]` and `[+c.p₈(r·X), +c.p₆(X)]`. -/
theorem example420_vehicle :
    example420.vehicle? = some (RawConstellation.ofList
      [binaryStar (ray true (7 : Fin 9) [.left]) (ray true (7 : Fin 9) [.right]),
        binaryStar (ray true (3 : Fin 9) []) (ray true (8 : Fin 9) [.left]),
        binaryStar (ray true (8 : Fin 9) [.right]) (ray true (6 : Fin 9) [])]) := rfl

/-- **Its cuts are the printed one**: `[−c.p₇(X), −c.p₈(X)]`. -/
theorem example420_cuts :
    example420.cutConstellation =
      RawConstellation.ofList [binaryStar (ray false (7 : Fin 9) []) (ray false (8 : Fin 9) [])] := rfl

/-- The ⊗/⅋ step: the cuts `(4, 1)` and `(5, 2)` replace `(7, 8)`. -/
def example420₁ : ProofStructure 9 := example420.reduceTensorPar ⟨8, 4, 5⟩ ⟨7, 1, 2⟩

/-- The first ax/cut step: the cut `(4, 1)` contracts, giving the axiom `(2, 3)`. -/
def example420₂ : ProofStructure 9 := example420₁.reduceAxiom 1 2 4 3

/-- The second ax/cut step: the cut `(5, 2)` contracts, giving the axiom `(3, 6)`. -/
def example420₃ : ProofStructure 9 := example420₂.reduceAxiom 2 3 5 6

/-- **The three cut steps of Example 4.20.** -/
theorem example420_reduces :
    CutStep example420 example420₁ ∧ CutStep example420₁ example420₂ ∧
      CutStep example420₂ example420₃ :=
  ⟨.tensorPar _ _ _ (by decide) (by decide) (by decide) (by decide),
    .axiomCut _ 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    .axiomCut _ 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- **Each step keeps the structure well formed and well typed, and keeps its
conclusions** (`CutStep.wellFormed`, `CutStep.wellTyped`, `CutStep.conclusions`):
the positive side of `untypable`'s failure, starting with a typed ⊗/⅋ step. -/
theorem example420_steps_typed :
    example420₁.WellFormed = true ∧ example420₁.WellTyped label420 = true ∧
      example420₂.WellFormed = true ∧ example420₂.WellTyped label420 = true ∧
      example420₃.WellFormed = true ∧ example420₃.WellTyped label420 = true ∧
      example420₃.conclusions = example420.conclusions := by
  obtain ⟨s₁, s₂, s₃⟩ := example420_reduces
  have t₁ := s₁.wellTyped example420_wellTyped
  have t₂ := s₂.wellTyped t₁
  exact ⟨s₁.wellFormed example420_wellTyped, t₁, s₂.wellFormed t₁, t₂, s₃.wellFormed t₂,
    s₃.wellTyped t₂, (s₃.conclusions.trans s₂.conclusions).trans s₁.conclusions⟩

/-- **They end at the axiom `(3, 6)`**, with no cut, the conclusions `3` and `6`
kept, and an MLL proof-net. -/
theorem example420_normal :
    example420₃.axioms = [(3, 6)] ∧ example420₃.cuts = [] ∧
      example420₃.conclusions = example420.conclusions ∧
      example420₃.CorrectMLL = true := by decide

/-! ## Example 4.21 -/

/-- ES2022 Example 4.21's proof-structure. -/
def example421 : ProofStructure 7 where
  live := [1, 2, 3, 4, 5, 6]
  axioms := [(1, 2), (3, 4)]
  tensors := [⟨6, 2, 4⟩]
  pars := [⟨5, 1, 3⟩]
  cuts := [(5, 6)]

/-- **Its vehicle is the printed one**: `[+c.p₅(l·X), +c.p₆(l·X)]` and
`[+c.p₅(r·X), +c.p₆(r·X)]`. -/
theorem example421_vehicle :
    example421.vehicle? = some (RawConstellation.ofList
      [binaryStar (ray true (5 : Fin 7) [.left]) (ray true (6 : Fin 7) [.left]),
        binaryStar (ray true (5 : Fin 7) [.right]) (ray true (6 : Fin 7) [.right])]) := rfl

/-- **Example 4.21 is not correct**, even for MLL+MIX: a switching has a cycle. -/
theorem example421_not_correctMIX : example421.CorrectMIX = false := by decide

/-- Its ⊗/⅋ reduct: two axioms, each cut against itself. -/
def example421₁ : ProofStructure 7 := example421.reduceTensorPar ⟨6, 2, 4⟩ ⟨5, 1, 3⟩

theorem example421_step : CutStep example421 example421₁ :=
  .tensorPar _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- In the reduct, the axiom partner of a cut's end is the cut's other end. -/
private theorem example421₁_circle :
    ∀ x u y : Fin 7, hasUndirectedEdge example421₁.axioms x u = true →
      hasUndirectedEdge example421₁.cuts x y = true → u = y := by decide

/-- **The vicious circles do not reduce**: no cut step applies to the reduct. -/
theorem example421_irreducible (q : ProofStructure 7) : ¬ CutStep example421₁ q := by
  intro h
  cases h with
  | axiomCut x u y v _ hLeft _ hCut hCircle => exact hCircle (example421₁_circle x u y hLeft hCut)
  | tensorPar t _ _ hTensor _ _ =>
      have h : example421₁.tensors = [] := by decide
      rw [h] at hTensor
      exact absurd hTensor (List.not_mem_nil)

/-- The reduct that #65's cut step allowed for a vicious circle leaves an axiom
between removed positions: it is not well formed. -/
theorem viciousReduct_not_wellFormed : (example421₁.reduceAxiom 1 2 2 1).WellFormed = false := by
  decide

/-! ## MIX -/

/-- Two axioms, not connected. -/
def mixOnly : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := []

/-- **Correct for MLL+MIX, not for MLL**: its switching graph is a forest, not a
tree. -/
theorem mix_only : mixOnly.CorrectMIX = true ∧ mixOnly.CorrectMLL = false := by decide

/-! ## Cut elimination without a typing -/

/-- A well-formed structure that no labelling types: the axioms `(1, 2)`, `(3, 4)`
and `(5, 6)`, the tensors `7 = 1 ⊗ 3`, `8 = 2 ⊗ 4` and `9 = 7 ⊗ 5`, the par
`10 = 8 ⅋ 6`, and the cut `(9, 10)`. -/
def untypable : ProofStructure 11 where
  live := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  axioms := [(1, 2), (3, 4), (5, 6)]
  tensors := [⟨7, 1, 3⟩, ⟨8, 2, 4⟩, ⟨9, 7, 5⟩]
  pars := [⟨10, 8, 6⟩]
  cuts := [(9, 10)]

/-- **It is well formed** (ES2022 Def 4.1): its cut joins a tensor conclusion to
a par conclusion. -/
theorem untypable_wellFormed : untypable.WellFormed = true := by decide

/-- **No labelling types it**: the cut makes the par's left premise `8` dual to
the tensor's left premise `7`, but both are tensor conclusions. -/
theorem untypable_not_wellTyped (label : Fin 11 → Formula) :
    untypable.WellTyped label = false := by
  cases h : untypable.WellTyped label with
  | false => rfl
  | true =>
      obtain ⟨-, hten, hpar, hcut⟩ := (wellTyped_iff untypable label).mp h
      have h7 : label 7 = .tensor (label 1) (label 3) := hten ⟨7, 1, 3⟩ (by decide)
      have h8 : label 8 = .tensor (label 2) (label 4) := hten ⟨8, 2, 4⟩ (by decide)
      have h9 : label 9 = .tensor (label 7) (label 5) := hten ⟨9, 7, 5⟩ (by decide)
      have h10 : label 10 = .par (label 8) (label 6) := hpar ⟨10, 8, 6⟩ (by decide)
      have hc : label 10 = (label 9).dual := hcut (9, 10) (by decide)
      rw [h10, h9] at hc
      injection hc with h87
      rw [h8, h7] at h87
      cases h87

/-- Its ⊗/⅋ reduct: the cuts `(7, 8)` and `(5, 6)` replace `(9, 10)`. -/
def untypable₁ : ProofStructure 11 := untypable.reduceTensorPar ⟨9, 7, 5⟩ ⟨10, 8, 6⟩

theorem untypable_step : CutStep untypable untypable₁ :=
  .tensorPar _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- **The reduct is not well formed**: its cut `(7, 8)` joins two tensor
conclusions, which Def 4.1 does not allow. -/
theorem untypable₁_not_wellFormed :
    untypable₁.WellFormed = false ∧ (7, 8) ∈ untypable₁.cuts ∧
      untypable₁.IsTensorConclusion 7 = true ∧ untypable₁.IsTensorConclusion 8 = true := by
  decide

end TranscendentalSyntax.MLL.ProofStructureExamples
