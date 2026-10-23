import Calibration.ProofStructurePerCutExamples
import TranscendentalSyntax.ProofStructureTensorPar

/-!
# The tensor/par step of Example 4.20, and of an untypable structure

A calibration of `ProofStructureTensorPar` (#135, ES2022 Lemma 4.18's ⊗/⅋ case), with
ES2022's numbering of positions (position `0` is unused), as in `ProofStructureExamples`.

- **Example 4.20.** Its cut `(7, 8)` joins the par `7 = 1 ⅋ 2` to the tensor `8 = 4 ⊗ 5`,
  stored with the par's conclusion first, so the redex's cut star moves with its rays
  swapped. The ⊗/⅋ step (`ProofStructureExamples.example420₁`) replaces the cut by
  `(4, 1)` and `(5, 2)` and relocates the atoms. The computational content
  `[+c.p₇(l·X), +c.p₇(r·X)] + [+c.p₃(X), +c.p₈(l·X)] + [+c.p₈(r·X), +c.p₆(X)]
  + [−c.p₇(X), −c.p₈(X)]` (`ProofStructurePerCutExamples.content420`) becomes
  `[+c.p₁(X), +c.p₂(X)] + [+c.p₃(X), +c.p₄(X)] + [+c.p₅(X), +c.p₆(X)]
  + [−c.p₄(X), −c.p₁(X)] + [−c.p₅(X), −c.p₂(X)]` (`example420₁_computationalContent`, by
  `rfl`). The two execute to equivalent presentations, with the same set of entries
  (`example420_tensorPar_executionRaw`, `example420_tensorPar_executionEntries`).
- **Without a typing.** In `ProofStructureExamples.untypable`, the tensor `9 = 7 ⊗ 5` is cut
  against the par `10 = 8 ⅋ 6`, whose left premise `8 = 2 ⊗ 4` is a tensor too. Its ⊗/⅋
  step cuts `7` against `8`, two tensor conclusions, so the reduct is not a proof-structure
  in Def 4.1's sense (`ProofStructureExamples.untypable₁_not_wellFormed`). Both
  computational contents are constructed (`untypable_computationalContent`,
  `untypable₁_computationalContent`), and they still execute alike
  (`untypable_tensorPar_executionRaw`, `untypable_tensorPar_executionEntries`): the theorem
  needs neither a typing nor a well-formed reduct.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTensorParExamples

open SourceStellar ProofStructure ProofStructureExamples ProofStructurePerCutExamples

/-- A ray `±c.p_v(path · X)`. -/
private def ray {n : Nat} (positive : Bool) (v : Fin n) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-! ## Example 4.20 -/

/-- The computational content after Example 4.20's ⊗/⅋ step. -/
def content420₁ : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (ray true (1 : Fin 9) []) (ray true (2 : Fin 9) []),
        binaryStar (ray true (3 : Fin 9) []) (ray true (4 : Fin 9) []),
        binaryStar (ray true (5 : Fin 9) []) (ray true (6 : Fin 9) [])])
    (RawConstellation.ofList
      [binaryStar (ray false (4 : Fin 9) []) (ray false (1 : Fin 9) []),
        binaryStar (ray false (5 : Fin 9) []) (ray false (2 : Fin 9) [])])

/-- **After the ⊗/⅋ step**, the atoms are at the conclusions `1`, `2`, `4` and `5` of the
removed links, cut against each other. -/
theorem example420₁_computationalContent :
    example420₁.computationalContent? = some content420₁ := rfl

section Example420

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Example 4.20's ⊗/⅋ step keeps the execution**, up to equivalence of presentations,
multiplicities included. -/
theorem example420_tensorPar_executionRaw :
    (rayInjectiveExecutionRaw hMGU content420 selectC).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU content420₁ selectC) :=
  executionRaw_tensorPar hMGU example420_wellFormed (by decide) (by decide) (by decide)
    example420_computationalContent example420₁_computationalContent

/-- **And the set of entries.** -/
theorem example420_tensorPar_executionEntries :
    rayInjectiveExecutionEntries hMGU content420 selectC =
      rayInjectiveExecutionEntries hMGU content420₁ selectC :=
  executionEntries_tensorPar hMGU example420_wellFormed (by decide) (by decide) (by decide)
    example420_computationalContent example420₁_computationalContent

end Example420

/-! ## Without a typing -/

/-- `untypable`'s computational content: the atoms `1`, `3` and `5` above the tensor's
conclusion `9`, at `l·l`, `l·r` and `r`, and `2`, `4` and `6` above the par's conclusion
`10`, at the same routes. -/
def untypableContent : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (ray true (9 : Fin 11) [.left, .left]) (ray true (10 : Fin 11) [.left, .left]),
        binaryStar (ray true (9 : Fin 11) [.left, .right])
          (ray true (10 : Fin 11) [.left, .right]),
        binaryStar (ray true (9 : Fin 11) [.right]) (ray true (10 : Fin 11) [.right])])
    (RawConstellation.ofList [binaryStar (ray false (9 : Fin 11) []) (ray false (10 : Fin 11) [])])

/-- Its reduct's content: the atoms relocated to the premises `7`, `8`, `5` and `6`, and
the cuts `(7, 8)` and `(5, 6)`. -/
def untypable₁Content : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (ray true (7 : Fin 11) [.left]) (ray true (8 : Fin 11) [.left]),
        binaryStar (ray true (7 : Fin 11) [.right]) (ray true (8 : Fin 11) [.right]),
        binaryStar (ray true (5 : Fin 11) []) (ray true (6 : Fin 11) [])])
    (RawConstellation.ofList
      [binaryStar (ray false (7 : Fin 11) []) (ray false (8 : Fin 11) []),
        binaryStar (ray false (5 : Fin 11) []) (ray false (6 : Fin 11) [])])

theorem untypable_computationalContent :
    untypable.computationalContent? = some untypableContent := rfl

theorem untypable₁_computationalContent :
    untypable₁.computationalContent? = some untypable₁Content := rfl

section Untypable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`untypable`'s ⊗/⅋ step keeps the execution**, although its reduct cuts two tensor
conclusions. -/
theorem untypable_tensorPar_executionRaw :
    (rayInjectiveExecutionRaw hMGU untypableContent selectC).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU untypable₁Content selectC) :=
  executionRaw_tensorPar hMGU untypable_wellFormed (by decide) (by decide) (by decide)
    untypable_computationalContent untypable₁_computationalContent

/-- **And the set of entries.** -/
theorem untypable_tensorPar_executionEntries :
    rayInjectiveExecutionEntries hMGU untypableContent selectC =
      rayInjectiveExecutionEntries hMGU untypable₁Content selectC :=
  executionEntries_tensorPar hMGU untypable_wellFormed (by decide) (by decide) (by decide)
    untypable_computationalContent untypable₁_computationalContent

end Untypable

end TranscendentalSyntax.MLL.ProofStructureTensorParExamples
