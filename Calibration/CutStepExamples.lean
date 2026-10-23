import TranscendentalSyntax.ProofStructureAxiomCut
import TranscendentalSyntax.ProofStructureCutElimination
import TranscendentalSyntax.ProofStructureTensorPar

/-!
# Cut steps with nested addresses, beside a cut that survives

A calibration of Lemma 4.18's two cases (`ProofStructureAxiomCut`, #212;
`ProofStructureTensorPar`, #213) and of Thm 4.19 (`ProofStructureCutElimination`, #214),
on a structure whose atoms lie up to two links below a cut, as the reviews of #212 and #213
asked. In Example 4.20 the ax/cut steps only meet atoms whose addresses are empty paths.

- **The structure** (`twoCuts`): the proof of `⊢ A⊥, B⊥, C⊥, (A ⊗ B) ⊗ C` by two tensors,
  cut against the η-expanded identity on `(A ⊗ B) ⊗ C`, with a detour on `C`:
  - the axioms `(0, 10)`, `(1, 11)`, `(3, 16)`, `(17, 12)`, `(5, 13)`, `(6, 14)` and
    `(8, 15)`;
  - the tensors `2 = 0 ⊗ 1`, `4 = 2 ⊗ 3`, `18 = 13 ⊗ 14` and `19 = 18 ⊗ 15`;
  - the pars `7 = 5 ⅋ 6` and `9 = 7 ⅋ 8`;
  - the cuts `(4, 9)`, between a tensor and a par, and `(16, 17)`, between two atoms.

  It is well formed and typed (`twoCuts_wellFormed`, `twoCuts_wellTyped`), with the
  conclusions `10`, `11`, `12` and `19` (`twoCuts_conclusions`). The atom `0` lies two links
  below the cut `(4, 9)`, at the address `p₄(l·l·X)` (`twoCuts_address₀`), and the atom
  `3` one link below it (`twoCuts_address₃`). Its computational content is `twoCutsContent`
  (by `rfl`).
- **An ax/cut step at a nonempty address** (#212's review). The cut `(16, 17)` reduces with
  the axioms `Ax(16, 3)` and `Ax(17, 12)`, where `3` lies below the tensor `4`. The step
  adds the axiom `(3, 12)`, whose star `[+c.p₄(r·X), +c.p₁₂(X)]` carries `3`'s address, and
  keeps the unrelated cut `(4, 9)` with its stored order (`axiomCutStep_cuts`).
  Lemma 4.18's ax/cut case keeps the set of entries (`axiomCut_executionEntries`).
- **A ⊗/⅋ step with nested relocation** (#213's review). The cut `(4, 9)` between
  `4 = 2 ⊗ 3` and `9 = 7 ⅋ 8` becomes the cuts `(2, 7)` and `(3, 8)`, after the unrelated
  cut `(16, 17)`, which stays (`tensorParStep_cuts`). The atoms two links below move up one
  link and keep a nonempty route: `0` from `p₄(l·l·X)` to `p₂(l·X)`
  (`tensorParStep_address₀`), and likewise `1`, `5` and `6`. The two contents execute to
  equivalent presentations, with the same set of entries (`tensorPar_executionRaw`,
  `tensorPar_executionEntries`).
- **Thm 4.19, end to end.** Two ⊗/⅋ steps and four ax/cut steps reduce `twoCuts` to its
  normal form, the axioms `(10, 13)`, `(11, 14)` and `(15, 12)` under the tensors
  `18 = 13 ⊗ 14` and `19 = 18 ⊗ 15`, with no cut (`twoCuts_reduces`, `twoCutsNormal_axioms`,
  `twoCutsNormal_cuts`). So the entries of `twoCutsContent`'s execution for `{±c}` are
  exactly the normal form's axiom stars `[+c.p₁₀(X), +c.p₁₉(l·l·X)]`,
  `[+c.p₁₁(X), +c.p₁₉(l·r·X)]` and `[+c.p₁₉(r·X), +c.p₁₂(X)]` (`twoCuts_cutElimination`). That
  the three are pairwise distinct is not proved here.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. Lemma 4.18's
ax/cut case and Thm 4.19 are equalities of sets of entries; the ⊗/⅋ case is an equivalence
of presentations. Each step's hypotheses are checked by `decide`, and the contents by
`rfl`; no execution is computed by hand. Correctness for MLL is not checked here: deciding
the Danos–Regnier criterion on twenty positions is too slow for `decide`.
-/

namespace TranscendentalSyntax.MLL.CutStepExamples

open SourceStellar ProofStructure

/-- A ray `±c.p_v(path · X)`. -/
private def ray (positive : Bool) (v : Fin 20) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-- The star `[+c.p_v(π·X), +c.p_w(ρ·X)]` of an axiom. -/
private def axiomStarAt (v : Fin 20) (π : List Branch) (w : Fin 20) (ρ : List Branch) :
    RawStar signature :=
  binaryStar (ray true v π) (ray true w ρ)

/-- The star `[−c.p_v(X), −c.p_w(X)]` of a cut. -/
private def cutStarAt (v w : Fin 20) : RawStar signature :=
  binaryStar (ray false v []) (ray false w [])

/-! ## The structure -/

/-- **Two cuts**: the tensor proof of `⊢ A⊥, B⊥, C⊥, (A ⊗ B) ⊗ C`, cut along `(4, 9)`
against the η-expanded identity on `(A ⊗ B) ⊗ C`, with the detour `Ax(3, 16)`, cut
`(16, 17)`, `Ax(17, 12)` on `C`. -/
def twoCuts : ProofStructure 20 where
  live := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  axioms := [(0, 10), (1, 11), (3, 16), (17, 12), (5, 13), (6, 14), (8, 15)]
  tensors := [⟨2, 0, 1⟩, ⟨4, 2, 3⟩, ⟨18, 13, 14⟩, ⟨19, 18, 15⟩]
  pars := [⟨7, 5, 6⟩, ⟨9, 7, 8⟩]
  cuts := [(4, 9), (16, 17)]

/-- The labels: `A`, `B` and `C` are the atoms `0`, `1` and `2`. -/
def twoCutsLabel (v : Fin 20) : Formula :=
  match v.val with
  | 0 => .atom 0
  | 1 => .atom 1
  | 2 => .tensor (.atom 0) (.atom 1)
  | 3 => .atom 2
  | 4 => .tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)
  | 5 => .negAtom 0
  | 6 => .negAtom 1
  | 7 => .par (.negAtom 0) (.negAtom 1)
  | 8 => .negAtom 2
  | 9 => .par (.par (.negAtom 0) (.negAtom 1)) (.negAtom 2)
  | 10 => .negAtom 0
  | 11 => .negAtom 1
  | 12 => .negAtom 2
  | 13 => .atom 0
  | 14 => .atom 1
  | 15 => .atom 2
  | 16 => .negAtom 2
  | 17 => .atom 2
  | 18 => .tensor (.atom 0) (.atom 1)
  | _ => .tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)

/-- **It is well formed** (ES2022 Def 4.1). -/
theorem twoCuts_wellFormed : twoCuts.WellFormed = true := by decide

/-- **And typed**: every axiom joins an atom to its negation, and every cut joins dual
formulas. -/
theorem twoCuts_wellTyped : twoCuts.WellTyped twoCutsLabel = true := by decide

/-- Its conclusions are `A⊥`, `B⊥`, `C⊥` and `(A ⊗ B) ⊗ C`. -/
theorem twoCuts_conclusions : twoCuts.conclusions = [10, 11, 12, 19] := by decide

/-- **The atom `0` lies two links below the cut `(4, 9)`.** -/
theorem twoCuts_address₀ : twoCuts.address? 0 = some (4, [.left, .left]) := rfl

/-- **And the atom `3` one link below it.** -/
theorem twoCuts_address₃ : twoCuts.address? 3 = some (4, [.right]) := rfl

/-- Its computational content: the axiom stars, at the atoms' addresses, then the cuts. -/
def twoCutsContent : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [axiomStarAt 4 [.left, .left] 10 [], axiomStarAt 4 [.left, .right] 11 [],
        axiomStarAt 4 [.right] 16 [], axiomStarAt 17 [] 12 [],
        axiomStarAt 9 [.left, .left] 19 [.left, .left],
        axiomStarAt 9 [.left, .right] 19 [.left, .right], axiomStarAt 9 [.right] 19 [.right]])
    (RawConstellation.ofList [cutStarAt 4 9, cutStarAt 16 17])

theorem twoCuts_computationalContent : twoCuts.computationalContent? = some twoCutsContent :=
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## An ax/cut step at a nonempty address -/

/-- The ax/cut step at the cut `(16, 17)`, with the axioms `Ax(16, 3)` and `Ax(17, 12)`. -/
def axiomCutStep : ProofStructure 20 := twoCuts.reduceAxiom 16 3 17 12

/-- **The unrelated cut `(4, 9)` survives, in its stored order.** -/
theorem axiomCutStep_cuts : axiomCutStep.cuts = [(4, 9)] := rfl

/-- The content after the step: the new axiom `(3, 12)` comes last, with `3`'s address
`p₄(r·X)`. -/
def axiomCutContent : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [axiomStarAt 4 [.left, .left] 10 [], axiomStarAt 4 [.left, .right] 11 [],
        axiomStarAt 9 [.left, .left] 19 [.left, .left],
        axiomStarAt 9 [.left, .right] 19 [.left, .right], axiomStarAt 9 [.right] 19 [.right],
        axiomStarAt 4 [.right] 12 []])
    (RawConstellation.ofList [cutStarAt 4 9])

theorem axiomCutStep_computationalContent :
    axiomCutStep.computationalContent? = some axiomCutContent := rfl

/-- **Lemma 4.18's ax/cut case at a nonempty address**: the step keeps the set of entries
of the execution for `{±c}`. -/
theorem axiomCut_executionEntries :
    rayInjectiveExecutionEntries hMGU twoCutsContent selectC =
      rayInjectiveExecutionEntries hMGU axiomCutContent selectC :=
  executionEntries_reduceAxiom hMGU (p := twoCuts) (x := 16) (u := 3) (y := 17) (v := 12)
    twoCuts_wellFormed (by decide) (by decide) (by decide) (by decide)
    twoCuts_computationalContent axiomCutStep_computationalContent

/-! ## A ⊗/⅋ step with nested relocation -/

/-- The ⊗/⅋ step at the cut `(4, 9)`, between `4 = 2 ⊗ 3` and `9 = 7 ⅋ 8`. -/
def tensorParStep : ProofStructure 20 := twoCuts.reduceTensorPar ⟨4, 2, 3⟩ ⟨9, 7, 8⟩

/-- **The unrelated cut `(16, 17)` stays, before the two new cuts.** -/
theorem tensorParStep_cuts : tensorParStep.cuts = [(16, 17), (2, 7), (3, 8)] := rfl

/-- **The atom `0` moves up one link and keeps a nonempty route**: from `p₄(l·l·X)` to
`p₂(l·X)`. -/
theorem tensorParStep_address₀ : tensorParStep.address? 0 = some (2, [.left]) := rfl

/-- The content after the step: the atoms above `4` and `9` relocated to their new roots. -/
def tensorParContent : RawConstellation signature :=
  RawConstellation.disjointUnion
    (RawConstellation.ofList
      [axiomStarAt 2 [.left] 10 [], axiomStarAt 2 [.right] 11 [], axiomStarAt 3 [] 16 [],
        axiomStarAt 17 [] 12 [], axiomStarAt 7 [.left] 19 [.left, .left],
        axiomStarAt 7 [.right] 19 [.left, .right], axiomStarAt 8 [] 19 [.right]])
    (RawConstellation.ofList [cutStarAt 16 17, cutStarAt 2 7, cutStarAt 3 8])

theorem tensorParStep_computationalContent :
    tensorParStep.computationalContent? = some tensorParContent := rfl

/-- **Lemma 4.18's ⊗/⅋ case with nested relocation**: the step keeps the execution, up to
equivalence of presentations, multiplicities included. -/
theorem tensorPar_executionRaw :
    (rayInjectiveExecutionRaw hMGU twoCutsContent selectC).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU tensorParContent selectC) :=
  executionRaw_tensorPar hMGU twoCuts_wellFormed (by decide) (by decide) (by decide)
    twoCuts_computationalContent tensorParStep_computationalContent

/-- **And the set of entries.** -/
theorem tensorPar_executionEntries :
    rayInjectiveExecutionEntries hMGU twoCutsContent selectC =
      rayInjectiveExecutionEntries hMGU tensorParContent selectC :=
  executionEntries_tensorPar hMGU twoCuts_wellFormed (by decide) (by decide) (by decide)
    twoCuts_computationalContent tensorParStep_computationalContent

/-! ## Thm 4.19, end to end -/

/-- **The normal form**, after the ⊗/⅋ steps at `(4, 9)` and `(2, 7)` and the ax/cut steps
at `(0, 5)`, `(1, 6)`, `(3, 8)` and `(16, 17)`. -/
def twoCutsNormal : ProofStructure 20 :=
  ((((tensorParStep.reduceTensorPar ⟨2, 0, 1⟩ ⟨7, 5, 6⟩).reduceAxiom 0 10 5 13).reduceAxiom
    1 11 6 14).reduceAxiom 3 16 8 15).reduceAxiom 16 15 17 12

/-- **`twoCuts` reduces to it**, in six cut steps. -/
theorem twoCuts_reduces : CutStep.Reduces twoCuts twoCutsNormal :=
  .head (.tensorPar _ ⟨4, 2, 3⟩ ⟨9, 7, 8⟩ twoCuts_wellFormed (by decide) (by decide)
      (by decide))
    (.head (.tensorPar _ ⟨2, 0, 1⟩ ⟨7, 5, 6⟩ (by decide) (by decide) (by decide) (by decide))
      (.head (.axiomCut _ 0 10 5 13 (by decide) (by decide) (by decide) (by decide)
          (by decide))
        (.head (.axiomCut _ 1 11 6 14 (by decide) (by decide) (by decide) (by decide)
            (by decide))
          (.head (.axiomCut _ 3 16 8 15 (by decide) (by decide) (by decide) (by decide)
              (by decide))
            (.head (.axiomCut _ 16 15 17 12 (by decide) (by decide) (by decide) (by decide)
                (by decide)) (.refl _))))))

/-- Its axioms are `(10, 13)`, `(11, 14)` and `(15, 12)`. -/
theorem twoCutsNormal_axioms : twoCutsNormal.axioms = [(10, 13), (11, 14), (15, 12)] := rfl

/-- **It has no cut.** -/
theorem twoCutsNormal_cuts : twoCutsNormal.cuts = [] := rfl

/-- Its vehicle: the three axiom stars, the atoms `13`, `14` and `15` below the tensor
`19`. -/
theorem twoCutsNormal_vehicle :
    twoCutsNormal.vehicle? = some (RawConstellation.ofList
      [axiomStarAt 10 [] 19 [.left, .left], axiomStarAt 11 [] 19 [.left, .right],
        axiomStarAt 19 [.right] 12 []]) := rfl

/-- **ES2022 Thm 4.19 for `twoCuts`, as sets of entries**: the entries of the execution of its
computational content for `{±c}` are exactly the stars of its normal form's three axioms.
Their pairwise distinctness is not proved, and how many classes produce each is not
computed. -/
theorem twoCuts_cutElimination :
    rayInjectiveExecutionEntries hMGU twoCutsContent selectC = fun s =>
      s = Quotient.mk _ (axiomStarAt 10 [] 19 [.left, .left]) ∨
        s = Quotient.mk _ (axiomStarAt 11 [] 19 [.left, .right]) ∨
          s = Quotient.mk _ (axiomStarAt 19 [.right] 12 []) := by
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU
    twoCuts_computationalContent twoCuts_reduces twoCutsNormal_cuts
  rw [twoCutsNormal_vehicle] at hV
  obtain rfl := Option.some.inj hV
  rw [e]
  funext s
  apply propext
  rw [RawConstellation.starEntries_ofList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr (.inl rfl)
    rw [List.mem_singleton.mp ha]
    exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        rfl⟩

end TranscendentalSyntax.MLL.CutStepExamples
