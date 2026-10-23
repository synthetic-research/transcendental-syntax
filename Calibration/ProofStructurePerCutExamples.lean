import Calibration.ProofStructureExamples
import TranscendentalSyntax.ProofStructurePerCut

/-!
# Example 4.20 coloured per cut

A calibration of `ProofStructurePerCut` on ES2022 Example 4.20
(`ProofStructureExamples.example420`), with ES2022's numbering of positions (position
`0` is unused), as in `ProofStructureExamples`.

- **The per-cut translation.** Example 4.20's one cut, `(7, 8)`, is keyed by its first
  premise `7`, so it is coloured `c₇` (symbol `21`). The rays at the cut's premises `7`
  and `8` take that colour, and the others keep `c`. So the computational content
  `[+c.p₇(l·X), +c.p₇(r·X)] + [+c.p₃(X), +c.p₈(l·X)] + [+c.p₈(r·X), +c.p₆(X)]
  + [−c.p₇(X), −c.p₈(X)]` (`example420_computationalContent`) is translated to
  `[+c₇.p₇(l·X), +c₇.p₇(r·X)] + [+c.p₃(X), +c₇.p₈(l·X)] + [+c₇.p₈(r·X), +c.p₆(X)]
  + [−c₇.p₇(X), −c₇.p₈(X)]` (`example420_perCutContent`), both by `rfl`.
- **The recolouring.** Example 4.20 is well formed (`example420_wellFormed`), so the
  cut's premises have atoms above them (`cutsCovered_of_wellFormed`): `1` above `7` and
  `4` above `8`, as `decide` also checks (`example420_cutsCovered`). So the per-cut
  translation is a recolouring of the computational content, for `{±c}` on the
  original and `{±c}` with every cut colour on the translation
  (`example420_recolouring`), and the two execute to equivalent presentations with the
  same set of entries (`example420_executionRaw`, `example420_executionEntries`).
- **Keys are stable.** The ⊗/⅋ step (`ProofStructureExamples.example420₁`) replaces
  the cut by `(4, 1)` and `(5, 2)`, coloured `c₄` and `c₅`
  (`example420₁_perCutContent`). The first ax/cut step
  (`ProofStructureExamples.example420₂`) removes `(4, 1)` and keeps `(5, 2)`, still
  coloured `c₅` (`example420₂_perCutContent`).
-/

namespace TranscendentalSyntax.MLL.ProofStructurePerCutExamples

open SourceStellar ProofStructure ProofStructureExamples

/-- A ray `±c.p_v(path · X)`. -/
private def ray {n : Nat} (positive : Bool) (v : Fin n) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-- A ray `±c_k.p_v(path · X)`, coloured by the cut keyed by `k`. -/
private def cutRay {n : Nat} (k : Nat) (positive : Bool) (v : Fin n) (path : List Branch) :
    Term signature :=
  colouredBy (cutColour k) (cutColour_colourable k) positive (located v (pathTerm path))

/-! ## Example 4.20 -/

/-- Example 4.20's computational content, as printed. -/
def content420 : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (ray true (7 : Fin 9) [.left]) (ray true (7 : Fin 9) [.right]),
        binaryStar (ray true (3 : Fin 9) []) (ray true (8 : Fin 9) [.left]),
        binaryStar (ray true (8 : Fin 9) [.right]) (ray true (6 : Fin 9) [])])
    (RawConstellation.ofList [binaryStar (ray false (7 : Fin 9) []) (ray false (8 : Fin 9) [])])

/-- Its per-cut translation, with the cut's colour `c₇`. -/
def perCut420 : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (cutRay 7 true (7 : Fin 9) [.left]) (cutRay 7 true (7 : Fin 9) [.right]),
        binaryStar (ray true (3 : Fin 9) []) (cutRay 7 true (8 : Fin 9) [.left]),
        binaryStar (cutRay 7 true (8 : Fin 9) [.right]) (ray true (6 : Fin 9) [])])
    (RawConstellation.ofList
      [binaryStar (cutRay 7 false (7 : Fin 9) []) (cutRay 7 false (8 : Fin 9) [])])

/-- **The computational content of Example 4.20** is the printed one. -/
theorem example420_computationalContent :
    example420.computationalContent? = some content420 := rfl

/-- **Its per-cut translation**: the rays at `7` and `8` are coloured `c₇`. -/
theorem example420_perCutContent : example420.perCutContent? = some perCut420 := rfl

/-- Example 4.20 is well formed (Def 4.1). -/
theorem example420_wellFormed : example420.WellFormed = true := by decide

/-- **Its cut premises have atoms above them**: `1`, with the address `p₇(l·X)`, above `7`,
and `4`, with the address `p₈(l·X)`, above `8`. Def 4.1 gives this in general
(`cutsCovered_of_wellFormed`); here it is computed. -/
theorem example420_cutsCovered : example420.CutsCovered := by
  unfold CutsCovered
  decide

/-- **The per-cut translation of Example 4.20 is a recolouring** of its computational
content. -/
theorem example420_recolouring : content420.Recolouring perCut420 selectC selectPerCut :=
  recolouring_perCutContent example420_wellFormed example420_computationalContent
    example420_perCutContent

section Executions

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **So the executions agree**, multiplicities included. -/
noncomputable def example420_executionRaw :
    (rayInjectiveExecutionRaw hMGU content420 selectC).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU perCut420 selectPerCut) :=
  executionRaw_perCutContent hMGU example420_wellFormed example420_computationalContent
    example420_perCutContent

/-- **And they have the same set of entries.** -/
theorem example420_executionEntries :
    rayInjectiveExecutionEntries hMGU content420 selectC =
      rayInjectiveExecutionEntries hMGU perCut420 selectPerCut :=
  executionEntries_perCutContent hMGU example420_wellFormed example420_computationalContent
    example420_perCutContent

end Executions

/-! ## Keys across cut steps -/

/-- **After the ⊗/⅋ step**, the cuts `(4, 1)` and `(5, 2)` are coloured `c₄` and `c₅`. -/
theorem example420₁_perCutContent :
    example420₁.perCutContent? = some (RawConstellation.disjointUnion
      (RawConstellation.ofList
        [binaryStar (cutRay 4 true (1 : Fin 9) []) (cutRay 5 true (2 : Fin 9) []),
          binaryStar (ray true (3 : Fin 9) []) (cutRay 4 true (4 : Fin 9) []),
          binaryStar (cutRay 5 true (5 : Fin 9) []) (ray true (6 : Fin 9) [])])
      (RawConstellation.ofList
        [binaryStar (cutRay 4 false (4 : Fin 9) []) (cutRay 4 false (1 : Fin 9) []),
          binaryStar (cutRay 5 false (5 : Fin 9) []) (cutRay 5 false (2 : Fin 9) [])])) := rfl

/-- **After the first ax/cut step**, the remaining cut `(5, 2)` is still coloured `c₅`. -/
theorem example420₂_perCutContent :
    example420₂.perCutContent? = some (RawConstellation.disjointUnion
      (RawConstellation.ofList
        [binaryStar (cutRay 5 true (5 : Fin 9) []) (ray true (6 : Fin 9) []),
          binaryStar (cutRay 5 true (2 : Fin 9) []) (ray true (3 : Fin 9) [])])
      (RawConstellation.ofList
        [binaryStar (cutRay 5 false (5 : Fin 9) []) (cutRay 5 false (2 : Fin 9) [])])) := rfl

end TranscendentalSyntax.MLL.ProofStructurePerCutExamples
