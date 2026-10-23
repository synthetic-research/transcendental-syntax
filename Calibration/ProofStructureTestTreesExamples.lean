import Calibration.ProofStructureTestNormalisationExamples
import TranscendentalSyntax.ProofStructureTestTrees

/-!
# The components of a test are trees: two structures

A calibration of `ProofStructureTestTrees`.

- **`⊢ X⊥ ⅋ X`** (#201's `parAxiom`): for either switching, its test is acyclic for `{±c}`
  (`parAxiom_dependencyAcyclic`), so every component is a tree (`parAxiom_treeComponent`).
- **A tensor above a tensor.** `tensorTensor` has the axioms `(0, 1)`, `(2, 3)` and
  `(4, 5)`, the tensors `6 = 0 ⊗ 2` and `7 = 6 ⊗ 4`, and the conclusions `1`, `3`, `5` and
  `7`; it is well formed (`tensorTensor_wellFormed`). Its test (`tensorTensor_test`) links
  the first tensor's star `[−c.p₀(g·X), −c.p₂(g·X), +c.p₆(g·X)]` to the second's
  `[−c.p₆(g·X), −c.p₄(g·X), +c.p₇(g·X)]`, two stars with three `c`-rays each.
  - So #207's leaf-end criterion, which asks every link to have an end at a star with at
    most one ray for `B`, does not apply (`tensorTensor_not_leafEnd`).
  - The oriented criterion does: the test is acyclic (`tensorTensor_dependencyAcyclic`),
    and every component is a tree (`tensorTensor_treeComponent`).
- **A parent cycle** (#221's review). `parentCycle` has the axiom `(0, 1)`, the tensor
  `2 = 3 ⊗ 0` and the par `3 = 2 ⅋ 1`. It is well formed (`parentCycle_wellFormed`), but
  `2` and `3` are each other's parent (`parentCycle_parentIter`), so it has no conclusion
  (`parentCycle_conclusions`) and no typing (`parentCycle_not_wellTyped`), its atoms have
  no address (`parentCycle_address`), and it has no test for any choice of premises
  (`parentCycle_test`). So `parentIter_ne_self`'s
  premise that every atom has an address does not follow from well-formedness
  (`parentCycle_address_needed`); in `test?_upAcyclic`, a constructed test supplies it.

Scope: as in `ProofStructureTestTrees`: the ray-injective reconstruction of ES2022's
dependency graphs, for well-formed cut-free proof-structures whose tests are constructed.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestTreesExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples
  ProofStructureTestNormalisationExamples

/-! ## `⊢ X⊥ ⅋ X` -/

/-- **The tests of `⊢ X⊥ ⅋ X` are acyclic for `{±c}`.** -/
theorem parAxiom_dependencyAcyclic {b : Bool} {Φ : RawConstellation signature}
    (h : parAxiom.test? [b] = some Φ) : DependencyAcyclic Φ selectC :=
  test?_dependencyAcyclic parAxiom_wellFormed parAxiom_cutFree h

/-- **So their components are trees.** -/
theorem parAxiom_treeComponent {b : Bool} {Φ : RawConstellation signature}
    (h : parAxiom.test? [b] = some Φ) (N o : Nat) : Φ.TreeComponent selectC N o :=
  test?_treeComponent parAxiom_wellFormed parAxiom_cutFree h N o

/-! ## A tensor above a tensor -/

/-- **A tensor above a tensor**: the axioms `(0, 1)`, `(2, 3)` and `(4, 5)`, the tensors
`6 = 0 ⊗ 2` and `7 = 6 ⊗ 4`, and no cut. -/
def tensorTensor : ProofStructure 8 where
  live := [0, 1, 2, 3, 4, 5, 6, 7]
  axioms := [(0, 1), (2, 3), (4, 5)]
  tensors := [⟨6, 0, 2⟩, ⟨7, 6, 4⟩]
  pars := []
  cuts := []

/-- **It is well formed** (ES2022 Def 4.1). -/
theorem tensorTensor_wellFormed : tensorTensor.WellFormed = true := by decide

theorem tensorTensor_cutFree : tensorTensor.cuts = [] := rfl

/-- `−t.p_c(path · X)`. -/
private def tRay (c : Fin 8) (path : List Branch) : Term signature :=
  colouredWith .t false (located c (pathTerm path))

/-- `±c.p_v(g·X)`. -/
private def cRay (positive : Bool) (v : Fin 8) : Term signature :=
  coloured positive (located v gX)

/-- Its test, as Def 4.27 gives it: the atoms' stars, the two tensors' stars and the four
conclusions' stars. -/
def tensorTensorTest : RawConstellation signature :=
  RawConstellation.ofList
    [binaryStar (tRay 7 [.left, .left]) (cRay true 0), binaryStar (tRay 1 []) (cRay true 1),
      binaryStar (tRay 7 [.left, .right]) (cRay true 2), binaryStar (tRay 3 []) (cRay true 3),
      binaryStar (tRay 7 [.right]) (cRay true 4), binaryStar (tRay 5 []) (cRay true 5),
      tensorTestStar (⟨6, 0, 2⟩ : BinaryLink 8), tensorTestStar (⟨7, 6, 4⟩ : BinaryLink 8),
      conclusionTestStar (1 : Fin 8), conclusionTestStar (3 : Fin 8),
      conclusionTestStar (5 : Fin 8), conclusionTestStar (7 : Fin 8)]

/-- **The test of `tensorTensor`**, with no par link to switch. -/
theorem tensorTensor_test : tensorTensor.test? [] = some tensorTensorTest := rfl

/-- **#207's leaf-end criterion does not apply**: the two tensors' stars, each with three
`c`-rays, are linked through `p₆`. -/
theorem tensorTensor_not_leafEnd :
    ¬ ∀ d : DependencyEdge tensorTensorTest selectC,
      tensorTensorTest.AtMostOneSelected selectC d.source ∨
        tensorTensorTest.AtMostOneSelected selectC d.target := by
  intro hleaf
  let r₆ : IndexedRay tensorTensorTest 6 :=
    ⟨3, (tensorTestStar (⟨6, 0, 2⟩ : BinaryLink 8)).2, rfl, 2⟩
  let r₇ : IndexedRay tensorTensorTest 7 :=
    ⟨3, (tensorTestStar (⟨7, 6, 4⟩ : BinaryLink 8)).2, rfl, 0⟩
  have hd : Dual selectC r₆.value r₇.value := dual_c true (6 : Fin 8)
  rcases hleaf ⟨6, 7, r₆, r₇, hd⟩ with h | h
  · have := h ⟨3, (tensorTestStar (⟨6, 0, 2⟩ : BinaryLink 8)).2, rfl, 0⟩
      ⟨3, (tensorTestStar (⟨6, 0, 2⟩ : BinaryLink 8)).2, rfl, 1⟩ (Or.inl rfl) (Or.inl rfl)
    exact absurd this (show ¬ (0 : Nat) = 1 by decide)
  · have := h ⟨3, (tensorTestStar (⟨7, 6, 4⟩ : BinaryLink 8)).2, rfl, 0⟩
      ⟨3, (tensorTestStar (⟨7, 6, 4⟩ : BinaryLink 8)).2, rfl, 1⟩ (Or.inl rfl) (Or.inl rfl)
    exact absurd this (show ¬ (0 : Nat) = 1 by decide)

/-- **The oriented criterion does apply**: the test is acyclic for `{±c}`. -/
theorem tensorTensor_dependencyAcyclic : DependencyAcyclic tensorTensorTest selectC :=
  test?_dependencyAcyclic tensorTensor_wellFormed tensorTensor_cutFree tensorTensor_test

/-- **So its components are trees.** -/
theorem tensorTensor_treeComponent (N o : Nat) : tensorTensorTest.TreeComponent selectC N o :=
  test?_treeComponent tensorTensor_wellFormed tensorTensor_cutFree tensorTensor_test N o

/-! ## A parent cycle -/

/-- **A parent cycle**: the axiom `(0, 1)`, the tensor `2 = 3 ⊗ 0` and the par `3 = 2 ⅋ 1`,
and no cut. Each of `2` and `3` is a premise of the other's link. -/
def parentCycle : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1)]
  tensors := [⟨2, 3, 0⟩]
  pars := [⟨3, 2, 1⟩]
  cuts := []

/-- **It is well formed** (ES2022 Def 4.1): every position is the target of exactly one link
and the source of exactly one. -/
theorem parentCycle_wellFormed : parentCycle.WellFormed = true := by decide

theorem parentCycle_cutFree : parentCycle.cuts = [] := rfl

/-- **It has no conclusion.** -/
theorem parentCycle_conclusions : parentCycle.conclusions = [] := by decide

/-- **No labelling types it**: the label of `2` would be a proper subformula of itself. -/
theorem parentCycle_not_wellTyped (label : Fin 4 → Formula) :
    parentCycle.WellTyped label = false := by
  cases h : parentCycle.WellTyped label with
  | false => rfl
  | true =>
    simp [WellTyped, parentCycle] at h
    obtain ⟨⟨-, h2⟩, h3⟩ := h
    rw [h3] at h2
    have hs := congrArg sizeOf h2
    simp at hs
    omega

/-- **Iterated parents return**: two steps below `2` is `2` again. -/
theorem parentCycle_parentIter : parentCycle.parentIter 2 2 = some 2 := rfl

/-- **So its atoms have no address**: climbing from them never reaches a conclusion. -/
theorem parentCycle_address : parentCycle.address? 0 = none ∧ parentCycle.address? 1 = none :=
  ⟨rfl, rfl⟩

/-- **And it has no test**, for any choice of premises. -/
theorem parentCycle_test (choices : List Bool) : parentCycle.test? choices = none := by
  match choices with
  | [] => exact test?_eq_none_of_length_ne (by decide)
  | [b] => cases b <;> rfl
  | _ :: _ :: _ => exact test?_eq_none_of_length_ne (by simp [parentCycle])

/-- **`parentIter_ne_self` needs its address premise** (#221's review): `parentCycle` is
well formed, an iterated parent returns to its start, and some atom has no address. So
well-formedness alone does not give the premise, which `test? = some Φ` supplies in
`test?_upAcyclic`. -/
theorem parentCycle_address_needed :
    parentCycle.WellFormed = true ∧ parentCycle.parentIter (1 + 1) 2 = some 2 ∧
      ¬ ∀ a : Fin 4, parentCycle.IsAtom a = true → (parentCycle.address? a).isSome :=
  ⟨parentCycle_wellFormed, parentCycle_parentIter, fun h => by
    have h0 := h 0 rfl
    rw [parentCycle_address.1] at h0
    exact absurd h0 (by decide)⟩

end TranscendentalSyntax.MLL.ProofStructureTestTreesExamples
