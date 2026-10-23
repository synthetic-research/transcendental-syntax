import Calibration.ProofStructurePerCutExamples
import TranscendentalSyntax.ProofStructureAxiomCut

/-!
# Example 4.20's ax/cut steps, executed

A calibration of `ProofStructureAxiomCut` on ES2022 Example 4.20
(`ProofStructureExamples.example420`), with ES2022's numbering of positions.

- **The two ax/cut steps keep the entries.** After the ⊗/⅋ step, Example 4.20 is
  `example420₁`, with the axioms `(1, 2)`, `(3, 4)`, `(5, 6)` and the cuts `(4, 1)` and
  `(5, 2)`; every atom is a conclusion of the structure without its cuts, so its address
  is `p_v(X)`. Its computational content is `content420₁` (by `rfl`). The step at
  `(4, 1)` gives `example420₂`, with the axioms `(5, 6)`, `(2, 3)` and the cut `(5, 2)`
  (`content420₂`), and the step at `(5, 2)` gives `example420₃`, the axiom `(3, 6)` alone
  (`content420₃`). By Lemma 4.18's ax/cut case
  (`executionEntries_reduceAxiom`), each step keeps the set of entries of the execution for
  `{±c}` (`example420₁_step`, `example420₂_step`), so the first and the last have the same
  entries (`example420₁_entries`).
- **Unique partners fail at a ⊗/⅋ cut.** In Example 4.20's per-cut content
  (`ProofStructurePerCutExamples.perCut420`), the cut `(7, 8)` is a ⊗/⅋ cut coloured `c₇`,
  and its ray `−c₇.p₇(X)` is linked for `{±c₇}` to both `+c₇.p₇(l·X)` and `+c₇.p₇(r·X)`.
  So `UniquePartners` fails for that colour (`perCut420_not_uniquePartners`): #207's census,
  which the ax/cut case uses at a cut between two atoms, does not apply to a ⊗/⅋ cut's
  colour, and Lemma 4.18's ⊗/⅋ case takes another route (`ProofStructureTensorPar`, #213).
-/

namespace TranscendentalSyntax.MLL.ProofStructureAxiomCutExamples

open SourceStellar ProofStructure ProofStructureExamples ProofStructurePerCutExamples

/-- A ray `±c.p_v(X)`. -/
private def rayX {n : Nat} (positive : Bool) (v : Fin n) : Term signature :=
  coloured positive (located v X)

/-! ## The ax/cut steps -/

/-- The computational content after the ⊗/⅋ step: `[+c.p₁(X), +c.p₂(X)]`,
`[+c.p₃(X), +c.p₄(X)]`, `[+c.p₅(X), +c.p₆(X)]`, and the cuts `[−c.p₄(X), −c.p₁(X)]` and
`[−c.p₅(X), −c.p₂(X)]`. -/
def content420₁ : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (rayX true (1 : Fin 9)) (rayX true (2 : Fin 9)),
        binaryStar (rayX true (3 : Fin 9)) (rayX true (4 : Fin 9)),
        binaryStar (rayX true (5 : Fin 9)) (rayX true (6 : Fin 9))])
    (RawConstellation.ofList
      [binaryStar (rayX false (4 : Fin 9)) (rayX false (1 : Fin 9)),
        binaryStar (rayX false (5 : Fin 9)) (rayX false (2 : Fin 9))])

/-- After the first ax/cut step: `[+c.p₅(X), +c.p₆(X)]`, `[+c.p₂(X), +c.p₃(X)]` and the cut
`[−c.p₅(X), −c.p₂(X)]`. -/
def content420₂ : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [binaryStar (rayX true (5 : Fin 9)) (rayX true (6 : Fin 9)),
        binaryStar (rayX true (2 : Fin 9)) (rayX true (3 : Fin 9))])
    (RawConstellation.ofList [binaryStar (rayX false (5 : Fin 9)) (rayX false (2 : Fin 9))])

/-- After the second: the axiom `[+c.p₃(X), +c.p₆(X)]`, with no cut. -/
def content420₃ : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList [binaryStar (rayX true (3 : Fin 9)) (rayX true (6 : Fin 9))])
    (RawConstellation.ofList [])

theorem example420₁_computationalContent :
    example420₁.computationalContent? = some content420₁ := rfl

theorem example420₂_computationalContent :
    example420₂.computationalContent? = some content420₂ := rfl

theorem example420₃_computationalContent :
    example420₃.computationalContent? = some content420₃ := rfl

section Executions

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The step at `(4, 1)` keeps the entries.** -/
theorem example420₁_step :
    rayInjectiveExecutionEntries hMGU content420₁ selectC =
      rayInjectiveExecutionEntries hMGU content420₂ selectC :=
  executionEntries_reduceAxiom hMGU (p := example420₁) (x := 1) (u := 2) (y := 4) (v := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    example420₁_computationalContent example420₂_computationalContent

/-- **The step at `(5, 2)` keeps the entries.** -/
theorem example420₂_step :
    rayInjectiveExecutionEntries hMGU content420₂ selectC =
      rayInjectiveExecutionEntries hMGU content420₃ selectC :=
  executionEntries_reduceAxiom hMGU (p := example420₂) (x := 2) (u := 3) (y := 5) (v := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    example420₂_computationalContent example420₃_computationalContent

/-- **So after the ⊗/⅋ step, the execution has the entries of the axiom `(3, 6)`'s.** -/
theorem example420₁_entries :
    rayInjectiveExecutionEntries hMGU content420₁ selectC =
      rayInjectiveExecutionEntries hMGU content420₃ selectC :=
  (example420₁_step hMGU).trans (example420₂_step hMGU)

end Executions

/-! ## Unique partners at a ⊗/⅋ cut -/

/-- A ray of the per-cut content of Example 4.20, at a star and a position. -/
private def rayAt (i : Nat) (s : RawStar signature) (h : perCut420 i = some s) (m : Fin s.1) :
    IndexedRay perCut420 i :=
  { count := s.1, star := s.2, found := h, index := m }

/-- **Unique partners fail for the ⊗/⅋ cut's colour `c₇`**: the cut's ray `−c₇.p₇(X)` is
linked to both `+c₇.p₇(l·X)` and `+c₇.p₇(r·X)`, two positions of one star. -/
theorem perCut420_not_uniquePartners : ¬ perCut420.UniquePartners (selectCut 7) := by
  intro h
  obtain ⟨j, s, -, huniq⟩ := h (rayAt 1 _ rfl ⟨0, by decide⟩) (Or.inl rfl)
  have h₀ := huniq 0 (rayAt 0 _ rfl ⟨0, by decide⟩)
    (Dual.symm (dual_cutColour_axiom_cut 7 (7 : Fin 9) [.left]))
  have h₁ := huniq 0 (rayAt 0 _ rfl ⟨1, by decide⟩)
    (Dual.symm (dual_cutColour_axiom_cut 7 (7 : Fin 9) [.right]))
  have e₀ : 0 = s.index.val := h₀.2
  have e₁ : 1 = s.index.val := h₁.2
  omega

end TranscendentalSyntax.MLL.ProofStructureAxiomCutExamples
