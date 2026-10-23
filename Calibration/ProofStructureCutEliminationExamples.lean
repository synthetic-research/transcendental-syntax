import Calibration.ProofStructurePerCutExamples
import TranscendentalSyntax.ProofStructureCutElimination

/-!
# Cut elimination of Example 4.20, simulated by execution

A calibration of `ProofStructureCutElimination` (#135, ES2022 Thm 4.19), with ES2022's
numbering of positions (position `0` is unused), as in `ProofStructureExamples`.

- **The reduction.** Example 4.20 (`ProofStructureExamples.example420`) has the axioms
  `(1, 2)`, `(3, 4)` and `(5, 6)`, the par `7 = 1 ⅋ 2`, the tensor `8 = 4 ⊗ 5` and the cut
  `(7, 8)`. A ⊗/⅋ step and two ax/cut steps reduce it to the single axiom `(3, 6)` with no
  cut (`example420_reduces₃`, `example420₃_cuts`), whose vehicle is
  `[+c.p₃(X), +c.p₆(X)]` (`example420₃_vehicle`, by `rfl`).
- **Thm 4.19 for it** (`example420_cutElimination`): the execution of Example 4.20's
  computational content `[+c.p₇(l·X), +c.p₇(r·X)] + [+c.p₃(X), +c.p₈(l·X)]
  + [+c.p₈(r·X), +c.p₆(X)] + [−c.p₇(X), −c.p₈(X)]`
  (`ProofStructurePerCutExamples.content420`) for `{±c}` has exactly one distinct entry,
  the star `[+c.p₃(X), +c.p₆(X)]` of the normal form's axiom, up to α and reindexing. As
  sets of entries: how many classes produce it is not computed. Nothing is
  computed by hand: the general theorem chains Lemma 4.18's ⊗/⅋ case
  (`ProofStructureTensorPar`) and ax/cut case (#212) along the three steps, and ends with
  the cut-free structure's execution.
- **In zero steps, with two axioms** (#214's review). The structure `twoAxioms` has the
  axioms `(0, 1)` and `(2, 3)`, its four positions conclusions, and no cut
  (`twoAxioms_wellFormed`). With the empty reduction (`CutStep.Reduces.refl`), Thm 4.19
  says that the execution of its content has as entries exactly its two axiom stars,
  `[+c.p₀(X), +c.p₁(X)]` and `[+c.p₂(X), +c.p₃(X)]` (`twoAxioms_cutElimination`), and the
  two are distinct entries (`star01_ne_star23`): renaming variables keeps the positions.
  Its content is computed by `rfl`: its vehicle beside the constellation of its cuts,
  which is empty (`twoAxioms_computationalContent`, #219's review). So the theorem holds
  for the computed content, with `hMGU` as its only hypothesis
  (`twoAxioms_content_entries`), which the bridge proves for every signature
  (`ScopedEquation.singleMGUExists_fin_certified`).
- **In zero steps, with a repeated axiom** (#214's review). `repeatedAxiom` has the axiom
  `(0, 1)` twice, so its vehicle has the star `[+c.p₀(X), +c.p₁(X)]` at two occurrences
  (`repeatedAxiom_vehicle`). It is not well formed (`repeatedAxiom_not_wellFormed`), which
  the empty reduction does not ask; a well-formed structure has no two equal axiom stars.
  Thm 4.19 then gives one entry, the star (`repeatedAxiom_cutElimination`): the equality
  is of sets of entries, as `starEntries` reads them.
- **Two classes behind that one entry** (#235's review). The content has no link for `{±c}`
  (`repeatedContent_unlinked`), so by #179's census its classes are its occurrences: exactly
  two, the one-vertex diagrams on the star's two occurrences, which differ
  (`repeated_classes`). Both have the entry `[+c.p₀(X), +c.p₁(X)]` (`repeated_entry`). So
  counting classes the execution has two, while as a set it has one entry
  (`repeated_two_classes_one_entry`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, as sets of
entries.
-/

namespace TranscendentalSyntax.MLL.ProofStructureCutEliminationExamples

open SourceStellar ProofStructure ProofStructureExamples ProofStructurePerCutExamples

/-- A ray `±c.p_v(path · X)`. -/
private def ray {n : Nat} (positive : Bool) (v : Fin n) (path : List Branch) : Term signature :=
  coloured positive (located v (pathTerm path))

/-- **Example 4.20 reduces to the axiom `(3, 6)`**, in three cut steps. -/
theorem example420_reduces₃ : CutStep.Reduces example420 example420₃ :=
  let ⟨s₁, s₂, s₃⟩ := example420_reduces
  .head s₁ (.head s₂ (.head s₃ (.refl _)))

/-- Its normal form has no cut. -/
theorem example420₃_cuts : example420₃.cuts = [] := by decide

/-- **The vehicle of its normal form is `[+c.p₃(X), +c.p₆(X)]`.** -/
theorem example420₃_vehicle :
    example420₃.vehicle? = some (RawConstellation.ofList
      [binaryStar (ray true (3 : Fin 9) []) (ray true (6 : Fin 9) [])]) := rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19 for Example 4.20, as sets of entries**: the execution of its
computational content for `{±c}` has exactly one distinct entry, the star
`[+c.p₃(X), +c.p₆(X)]` of its normal form's axiom. How many classes produce it is not
computed. -/
theorem example420_cutElimination :
    rayInjectiveExecutionEntries hMGU content420 selectC = fun s =>
      s = Quotient.mk _ (binaryStar (ray true (3 : Fin 9) []) (ray true (6 : Fin 9) [])) := by
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU
    example420_computationalContent example420_reduces₃ example420₃_cuts
  rw [example420₃_vehicle] at hV
  obtain rfl := Option.some.inj hV
  rw [e]
  funext s
  apply propext
  rw [RawConstellation.starEntries_ofList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_singleton.mp ha]
  · rintro rfl
    exact ⟨_, List.mem_singleton_self _, rfl⟩

/-! ## Zero steps, two axioms -/

/-- The axioms `(0, 1)` and `(2, 3)`, every position a conclusion, and no cut. -/
def twoAxioms : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := []

theorem twoAxioms_wellFormed : twoAxioms.WellFormed = true := by decide

/-- The star `[+c.p₀(X), +c.p₁(X)]` of the first axiom. -/
def star01 : RawStar signature := binaryStar (ray true (0 : Fin 4) []) (ray true (1 : Fin 4) [])

/-- The star `[+c.p₂(X), +c.p₃(X)]` of the second axiom. -/
def star23 : RawStar signature := binaryStar (ray true (2 : Fin 4) []) (ray true (3 : Fin 4) [])

/-- **Its vehicle is its two axiom stars.** -/
theorem twoAxioms_vehicle :
    twoAxioms.vehicle? = some (RawConstellation.ofList [star01, star23]) := rfl

/-- **Thm 4.19 in zero steps**: the entries of the execution of its content are exactly its
two axiom stars. -/
theorem twoAxioms_cutElimination {Φ : RawConstellation signature}
    (hΦ : twoAxioms.computationalContent? = some Φ) :
    rayInjectiveExecutionEntries hMGU Φ selectC = fun s =>
      s = Quotient.mk _ star01 ∨ s = Quotient.mk _ star23 := by
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ
    (CutStep.Reduces.refl _) rfl
  rw [twoAxioms_vehicle] at hV
  obtain rfl := Option.some.inj hV
  rw [e]
  funext s
  apply propext
  rw [RawConstellation.starEntries_ofList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · rw [List.mem_singleton.mp ha]
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩

/-- **Its content, computed**: its vehicle beside the constellation of its cuts, which is
empty. -/
theorem twoAxioms_computationalContent :
    twoAxioms.computationalContent? =
      some ((RawConstellation.ofList [star01, star23]).disjointUnion
        (RawConstellation.ofList [])) := rfl

/-- **Thm 4.19 in zero steps, for the computed content**: the entries of the execution of
its computed content are exactly its two axiom stars. The only hypothesis left is
`hMGU`. -/
theorem twoAxioms_content_entries :
    rayInjectiveExecutionEntries hMGU
        ((RawConstellation.ofList [star01, star23]).disjointUnion (RawConstellation.ofList []))
        selectC =
      fun s => s = Quotient.mk _ star01 ∨ s = Quotient.mk _ star23 :=
  twoAxioms_cutElimination hMGU twoAxioms_computationalContent

/-- Renaming keeps the position of a coloured located ray. -/
private theorem position_of_rename {ρ : Nat → Nat} {b b' : Bool} {v w : Fin 4}
    {t u : Term signature}
    (h : Term.rename ρ (coloured b (located v t)) = coloured b' (located w u)) :
    v.val = w.val := by
  simp only [coloured, colouredWith, located, Term.rename] at h
  injection h with _ hargs
  have hf := congrFun hargs ⟨0, Nat.zero_lt_one⟩
  injection hf with hp _
  injection hp with h'
  omega

/-- **The two entries are distinct**: a variant of `[+c.p₀(X), +c.p₁(X)]` keeps the positions
`0` and `1`. -/
theorem star01_ne_star23 :
    (Quotient.mk _ star01 : UnorderedAlphaStar signature) ≠ Quotient.mk _ star23 := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 : Term.rename ρ.forward (ray true (0 : Fin 4) []) =
      star23.2 (π.forward ⟨0, Nat.zero_lt_two⟩) := hρ ⟨0, Nat.zero_lt_two⟩
  have hv : (0 : Fin 4).val = 2 ∨ (0 : Fin 4).val = 3 := by
    by_cases hz : (π.forward ⟨0, Nat.zero_lt_two⟩).val = 0
    · left
      have h2 : star23.2 (π.forward ⟨0, Nat.zero_lt_two⟩) = ray true (2 : Fin 4) [] := by
        simp [star23, binaryStar, hz]
      rw [h2] at h0
      exact position_of_rename h0
    · right
      have h3 : star23.2 (π.forward ⟨0, Nat.zero_lt_two⟩) = ray true (3 : Fin 4) [] := by
        simp [star23, binaryStar, hz]
      rw [h3] at h0
      exact position_of_rename h0
  rcases hv with h | h <;> exact absurd h (by decide)

/-! ## Zero steps, a repeated axiom -/

/-- The axiom `(0, 1)` twice, and no other link. It is not well formed
(`repeatedAxiom_not_wellFormed`): `0` and `1` each end two axioms. In a well-formed structure
no two axiom stars are equal, since each position ends one axiom and a star records the
positions of its axiom; Thm 4.19 in zero steps asks no well-formedness. -/
def repeatedAxiom : ProofStructure 2 where
  live := [0, 1]
  axioms := [(0, 1), (0, 1)]
  tensors := []
  pars := []
  cuts := []

theorem repeatedAxiom_not_wellFormed : repeatedAxiom.WellFormed = false := by decide

/-- The star `[+c.p₀(X), +c.p₁(X)]` of the axiom `(0, 1)`. -/
def repeatedStar : RawStar signature :=
  binaryStar (ray true (0 : Fin 2) []) (ray true (1 : Fin 2) [])

/-- **Its vehicle has that star twice**, at two occurrences. -/
theorem repeatedAxiom_vehicle :
    repeatedAxiom.vehicle? = some (RawConstellation.ofList [repeatedStar, repeatedStar]) := rfl

/-- Its content, computed: the vehicle beside no cut. -/
theorem repeatedAxiom_computationalContent :
    repeatedAxiom.computationalContent? =
      some ((RawConstellation.ofList [repeatedStar, repeatedStar]).disjointUnion
        (RawConstellation.ofList [])) := rfl

/-- **Thm 4.19 in zero steps reads the two equal stars as one entry** (#214's review): the
entries of the execution are exactly `[+c.p₀(X), +c.p₁(X)]`, although the vehicle has it at
two occurrences. That is the set reading of `starEntries`; how many classes produce the
entry is not computed. -/
theorem repeatedAxiom_cutElimination :
    rayInjectiveExecutionEntries hMGU
        ((RawConstellation.ofList [repeatedStar, repeatedStar]).disjointUnion
          (RawConstellation.ofList []))
        selectC =
      fun s => s = Quotient.mk _ repeatedStar := by
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU
    repeatedAxiom_computationalContent (CutStep.Reduces.refl _) rfl
  rw [repeatedAxiom_vehicle] at hV
  obtain rfl := Option.some.inj hV
  rw [e]
  funext s
  apply propext
  rw [RawConstellation.starEntries_ofList]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · rw [List.mem_singleton.mp ha]
  · rintro rfl
    exact ⟨_, List.mem_cons_self, rfl⟩

/-! ## Two classes behind the one entry -/

/-- `repeatedAxiom`'s content: the star `[+c.p₀(X), +c.p₁(X)]` twice, beside no cut. -/
abbrev repeatedContent : RawConstellation signature :=
  (RawConstellation.ofList [repeatedStar, repeatedStar]).disjointUnion (RawConstellation.ofList [])

/-- **It has no link for `{±c}`**: its rays are positive `c`-rays (#214's lemma). -/
theorem repeatedContent_unlinked : DependencyEdge repeatedContent selectC → False :=
  no_dependencyEdge_of_cuts_nil rfl repeatedAxiom_computationalContent

/-- **Its stars are at `0` and `2`**: the vehicle's two occurrences, at even indices. -/
theorem repeatedContent_occ {i : Nat} (h : (repeatedContent i).isSome) : i = 0 ∨ i = 2 := by
  unfold repeatedContent RawConstellation.disjointUnion RawConstellation.ofList at h
  split at h
  · have hlt : i / 2 < [repeatedStar, repeatedStar].length := by
      by_cases hl : i / 2 < [repeatedStar, repeatedStar].length
      · exact hl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
        cases h
    simp only [List.length_cons, List.length_nil] at hlt
    omega
  · rw [List.getElem?_eq_none (by simp)] at h
    cases h

/-- The first occurrence of the star. -/
def repeatedOcc₀ : repeatedContent.Occurrence := ⟨0, rfl⟩

/-- The second occurrence of the star. -/
def repeatedOcc₁ : repeatedContent.Occurrence := ⟨2, rfl⟩

/-- The class of the one-vertex diagram on an occurrence (#179). -/
noncomputable def repeatedClass (o : repeatedContent.Occurrence) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw repeatedContent) selectC :=
  RayInjectiveCorrectSaturatedDiagram.single repeatedContent_unlinked o

/-- **Exactly two classes**, by #179's census of an unlinked constellation: every class is the
diagram on one of the two occurrences, and the two differ. -/
theorem repeated_classes :
    (∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw repeatedContent) selectC,
      d = repeatedClass repeatedOcc₀ ∨ d = repeatedClass repeatedOcc₁) ∧
    repeatedClass repeatedOcc₀ ≠ repeatedClass repeatedOcc₁ := by
  refine ⟨fun d => ?_, fun h => ?_⟩
  · have hl := (unlinkedCensus repeatedContent_unlinked).leftInv d
    rcases repeatedContent_occ ((unlinkedCensus repeatedContent_unlinked).forward d).property
      with h0 | h2
    · left
      rw [← hl]
      exact congrArg (RayInjectiveCorrectSaturatedDiagram.single repeatedContent_unlinked)
        (Subtype.ext h0)
    · right
      rw [← hl]
      exact congrArg (RayInjectiveCorrectSaturatedDiagram.single repeatedContent_unlinked)
        (Subtype.ext h2)
  · have h' := congrArg (fun d => ((unlinkedCensus repeatedContent_unlinked).forward d).val) h
    simp only [repeatedClass] at h'
    rw [show (unlinkedCensus repeatedContent_unlinked).forward
          (RayInjectiveCorrectSaturatedDiagram.single repeatedContent_unlinked repeatedOcc₀) =
          repeatedOcc₀ from (unlinkedCensus repeatedContent_unlinked).rightInv _,
      show (unlinkedCensus repeatedContent_unlinked).forward
          (RayInjectiveCorrectSaturatedDiagram.single repeatedContent_unlinked repeatedOcc₁) =
          repeatedOcc₁ from (unlinkedCensus repeatedContent_unlinked).rightInv _] at h'
    exact absurd h' (by decide)

/-- **Both classes have the entry `[+c.p₀(X), +c.p₁(X)]`**: each is the star at its
occurrence. -/
theorem repeated_entry (o : repeatedContent.Occurrence) :
    rayInjectiveExecution hMGU (repeatedClass o) = Quotient.mk _ repeatedStar := by
  rw [repeatedClass, rayInjectiveExecution_single hMGU repeatedContent_unlinked o]
  obtain ⟨i, hi⟩ := o
  rcases repeatedContent_occ hi with rfl | rfl <;>
    exact congrArg _ (Option.get_of_mem hi rfl)

/-- **Two classes, one entry** (#235's review): the content has exactly two correct saturated
classes, which differ, and both have the entry `[+c.p₀(X), +c.p₁(X)]`. So counting classes
`|Ex| = 2`, while the set of entries, `repeatedAxiom_cutElimination`'s, has one element: the
set reading collapses the two classes. -/
theorem repeated_two_classes_one_entry :
    (∃ d₁ d₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw repeatedContent) selectC,
      d₁ ≠ d₂ ∧ ∀ d, d = d₁ ∨ d = d₂) ∧
    ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw repeatedContent) selectC,
      rayInjectiveExecution hMGU d = Quotient.mk _ repeatedStar := by
  refine ⟨⟨_, _, repeated_classes.2, repeated_classes.1⟩, fun d => ?_⟩
  rcases repeated_classes.1 d with rfl | rfl <;> exact repeated_entry hMGU _

end TranscendentalSyntax.MLL.ProofStructureCutEliminationExamples
