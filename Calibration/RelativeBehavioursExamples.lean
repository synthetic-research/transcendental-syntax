import Calibration.BehaviourNormalisationCounterexample
import TranscendentalSyntax.RelativeBehaviours

/-!
# Behaviours relative to the normalising constellations

Calibrations of `RelativeBehaviours`, the repair proposed for #58 (C3) after #286: behaviours
for `⊥^fin` taken relative to the universe `𝒰_SN` of normalising constellations, counting
correct saturated classes (`NormalisingClasses`) and on sets of entries (`NormalisingEntries`,
under `hMGU`). The signature is `BehavioursClassesExamples`' two colours `c` and `d`, with no
argument, and every colour is selected, for the execution and for the orthogonality.

- **A behaviour relative to `𝒰_SN` is not just `{∅}`.** `[−c]` and `[+c]` have no link, so
  each has finitely many classes, each the one-vertex diagram on its star
  (`ofList_single_unlinked`, `ofList_single_finiteClasses`). `[−c] ⊎ [+c]` has one class: each
  of its two rays has the other as its one partner, so its one component is a tree (#207's
  criterion, `pairC_singleClass`). So `{[−c]}^⊥`, relative to `𝒰_SN`, is a behaviour relative
  to `𝒰_SN` that contains `∅`, as every one does (`RelativeBehaviours`), and `[+c]`, which is
  not `∅`: counting classes (`classes_nonVacuous`) and on sets of entries
  (`entries_nonVacuous`).
- **#286's counterexamples lie outside `𝒰_SN`, each in its reading.** Its
  `U = [+c, +d] + [−c] ⊎ [−c, −d]` has infinitely many classes (`union_not_normalisingClasses`),
  and its `V = [+c, −c, Y]` infinitely many entries (`freeLoop_not_normalisingEntries`). So, in
  its reading, neither is in a behaviour relative to `𝒰_SN`, and its singleton is not a
  pre-behaviour of `𝒰_SN`.
- **Why the tests of a behaviour relative to a universe are taken in it.** On sets of entries,
  since nothing is orthogonal to `V`, `{V}^⊥` relative to `𝒰_SN` is empty, while its
  bi-orthogonal relative to `𝒰_SN` contains `∅`, by Lemma 6.5 relative to `𝒰_SN`
  (`freeLoop_test_outside`). With `V`, which lies outside `𝒰_SN`, allowed as a test, `{V}^⊥`
  would be a behaviour relative to `𝒰_SN` that is not its own bi-orthogonal, against
  Prop 5.13, and that does not contain `∅`.

Scope: as in `RelativeBehaviours`, a proposed repair, not the sources' semantics, on the
library's ray-injective execution; the results on sets of entries are under `hMGU`, and those
counting classes do not use it. Classes are counted up to diagram isomorphism, and entries are
stars up to α and reindexing. A calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.RelativeBehavioursExamples

open BehavioursClassesExamples BehaviourNormalisationCounterexample

/-! ## One star -/

section OneStar

variable {f : Fin 2} {p : Bool}

/-- Beyond its one star, a constellation of one star has none. -/
theorem ofList_single_none {i : Nat} (hi : 1 ≤ i) :
    RawConstellation.ofList [single f p] i = none :=
  List.getElem?_eq_none (by simp; omega)

/-- **A constellation of one star `[±c]` or `[±d]` has no link**: its one ray is not dual to
itself, as the polarities would differ. -/
theorem ofList_single_unlinked (d : DependencyEdge (RawConstellation.ofList [single f p]) S) :
    False := by
  have key : ∀ {i : Nat} (r : IndexedRay (RawConstellation.ofList [single f p]) i),
      r.value = ray f p := by
    intro i r
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (single_value rfl r).2
    · have hf := r.found
      rw [ofList_single_none hi] at hf
      cases hf
  have hd := d.dual
  rw [key d.left, key d.right] at hd
  obtain ⟨-, -, -, hp⟩ := dual_ray_iff.mp hd
  cases p <;> exact absurd hp (by decide)

/-- **So it has finitely many correct saturated classes**, every colour selected: each is the
one-vertex diagram on its star (#179's census, `unlinkedCensus`). -/
theorem ofList_single_finiteClasses : (RawConstellation.ofList [single f p]).FiniteClasses S := by
  have ho : ∀ o : (RawConstellation.ofList [single f p]).Occurrence, o = ⟨0, rfl⟩ := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · rw [ofList_single_none h] at hi
      simp at hi
  refine ⟨[RayInjectiveCorrectSaturatedDiagram.single ofList_single_unlinked ⟨0, rfl⟩],
    fun d => ?_⟩
  rw [← (unlinkedCensus ofList_single_unlinked).leftInv d,
    ho ((unlinkedCensus ofList_single_unlinked).forward d)]
  exact List.mem_singleton.mpr rfl

end OneStar

/-! ## `[−c] ⊎ [+c]`: one class -/

section Pair

/-- `[−c]`, the test. -/
def minusC : RawConstellation σ := RawConstellation.ofList [single 0 false]

/-- `[+c]`. -/
def plusC : RawConstellation σ := RawConstellation.ofList [single 0 true]

/-- `[−c] ⊎ [+c]`: `[−c]` at `0` and `[+c]` at `1`. -/
abbrev pairC : RawConstellation σ := minusC.disjointUnion plusC

theorem pairC_zero : pairC 0 = some (single 0 false) := rfl

theorem pairC_one : pairC 1 = some (single 0 true) := rfl

theorem pairC_none {i : Nat} (hi : 2 ≤ i) : pairC i = none := by
  unfold pairC RawConstellation.disjointUnion
  split
  · exact List.getElem?_eq_none (by simp; omega)
  · exact List.getElem?_eq_none (by simp; omega)

/-- **The rays of `[−c] ⊎ [+c]`**: `−c` at `0` and `+c` at `1`. -/
theorem pairC_ray {i : Nat} (r : IndexedRay pairC i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = ray 0 false) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = ray 0 true) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · exact .inl ⟨rfl, single_value pairC_zero r⟩
  · exact .inr ⟨rfl, single_value pairC_one r⟩
  · have hf := r.found
    rw [pairC_none hi] at hf
    cases hf

/-- **Bounded support**: the stars are at `0` and `1`. -/
theorem pairC_supportBelow : pairC.SupportBelow 2 := fun i hi =>
  Nat.lt_of_not_le fun h => absurd hi (by rw [pairC_none h]; decide)

/-- **Each ray of `[−c] ⊎ [+c]` has one partner**, the other one. -/
theorem pairC_uniquePartners : pairC.UniquePartners S := by
  intro i r _
  rcases pairC_ray r with ⟨rfl, -, hr⟩ | ⟨rfl, -, hr⟩
  · refine ⟨1, rayAt pairC_one 0 Nat.zero_lt_one, ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩
    · rw [hr] at hd'
      rcases pairC_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;> rw [hs] at hd' <;>
        obtain ⟨-, -, -, hp⟩ := dual_ray_iff.mp hd'
      · exact absurd hp (by decide)
      · exact ⟨rfl, h⟩
  · refine ⟨0, rayAt pairC_zero 0 Nat.zero_lt_one, ?_, fun j' s' hd' => ?_⟩
    · rw [hr]
      exact dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩
    · rw [hr] at hd'
      rcases pairC_ray s' with ⟨rfl, h, hs⟩ | ⟨rfl, h, hs⟩ <;> rw [hs] at hd' <;>
        obtain ⟨-, -, -, hp⟩ := dual_ray_iff.mp hd'
      · exact ⟨rfl, h⟩
      · exact absurd hp (by decide)

/-- **Every link of `[−c] ⊎ [+c]` has an end at a star of one ray**, as both are. -/
theorem pairC_leaf (d : DependencyEdge pairC S) :
    pairC.AtMostOneSelected S d.source ∨ pairC.AtMostOneSelected S d.target := by
  rcases pairC_ray d.left with ⟨hl, -, -⟩ | ⟨hl, -, -⟩
  · exact .inl (by rw [hl]; exact atMostOneSelected_single pairC_zero)
  · exact .inl (by rw [hl]; exact atMostOneSelected_single pairC_one)

/-- **`[−c] ⊎ [+c]` has one correct saturated class**, every colour selected: its one component
is a tree (#207's criterion), and `[−c]` reaches `[+c]`. -/
theorem pairC_singleClass : pairC.SingleClass S := by
  refine pairC.singleClass_of_reach pairC_supportBelow pairC_uniquePartners
    (@renamingLinked pairC S)
    (fun o => (pairC_uniquePartners.dependencyAcyclic pairC_leaf).treeComponent 2 o.val)
    ⟨0, rfl⟩ ?_
  rintro ⟨j, hj⟩
  rcases (by have := pairC_supportBelow j hj; omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact .refl
  · exact .tail .refl ⟨rayAt pairC_zero 0 Nat.zero_lt_one, rayAt pairC_one 0 Nat.zero_lt_one,
      dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩⟩

/-- **`[+c]` is not the empty constellation**: it has a star at `0`. -/
theorem plusC_ne_empty : plusC ≠ emptyConstellation σ := by
  intro h
  have h0 : some (single 0 true) = (none : Option (RawStar σ)) := congrFun h 0
  cases h0

end Pair

/-! ## A behaviour relative to `𝒰_SN` is not just `{∅}` -/

section NonVacuous

/-- **The behaviour `{[−c]}^⊥` for `⊥^fin` counting classes, relative to the normalising
constellations**, every colour selected. -/
def classesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S) fun Ψ => Ψ = minusC

/-- **Counting classes, `{[−c]}^⊥` relative to `𝒰_SN` is a behaviour relative to `𝒰_SN`, and
it contains both `∅` and `[+c]`**, which is not `∅`: its test `[−c]` and `[+c]` normalise, as
they have no link, and so does `[−c] ⊎ [+c]`, which has one class. -/
theorem classes_nonVacuous :
    PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S)
        classesBehaviour ∧
      classesBehaviour (emptyConstellation σ) ∧ classesBehaviour plusC ∧
        plusC ≠ emptyConstellation σ := by
  have hB : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S)
      classesBehaviour :=
    ⟨fun Ψ => Ψ = minusC, by rintro _ rfl; exact ofList_single_finiteClasses, rfl⟩
  refine ⟨hB, empty_mem_normalisingClasses hB, ⟨ofList_single_finiteClasses, ?_⟩,
    plusC_ne_empty⟩
  rintro _ rfl
  exact RawConstellation.SingleClass.finiteClasses pairC_singleClass

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The behaviour `{[−c]}^⊥` for `⊥^fin` on sets of entries, relative to the normalising
constellations**, every colour selected, on the ray-injective execution under `hMGU`. -/
def entriesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
    fun Ψ => Ψ = minusC

/-- **On sets of entries, `{[−c]}^⊥` relative to `𝒰_SN` is a behaviour relative to `𝒰_SN`, and
it contains both `∅` and `[+c]`**, which is not `∅`: one class gives one entry. -/
theorem entries_nonVacuous :
    PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (entriesBehaviour hMGU) ∧
      entriesBehaviour hMGU (emptyConstellation σ) ∧ entriesBehaviour hMGU plusC ∧
        plusC ≠ emptyConstellation σ := by
  have hB : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
      (entriesBehaviour hMGU) :=
    ⟨fun Ψ => Ψ = minusC, by
      rintro _ rfl
      exact finiteEntries_of_finiteClasses hMGU ofList_single_finiteClasses, rfl⟩
  refine ⟨hB, empty_mem_normalisingEntries hMGU hB,
    ⟨finiteEntries_of_finiteClasses hMGU ofList_single_finiteClasses, ?_⟩, plusC_ne_empty⟩
  rintro _ rfl
  exact OrthogonalFinClasses.orthogonalFin hMGU S
    (RawConstellation.SingleClass.finiteClasses pairC_singleClass)

end NonVacuous

/-! ## #286's counterexamples lie outside `𝒰_SN` -/

section Outside

/-- **#286's `U = [+c, +d] + [−c] ⊎ [−c, −d]` is not a normalising constellation, counting
classes**: it has a class for every even cycle
(`BehavioursClassesExamples.union_not_finiteClasses`). -/
theorem union_not_normalisingClasses : ¬ NormalisingClasses S union :=
  union_not_finiteClasses

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **#286's `V = [+c, −c, Y]` is not a normalising constellation on sets of entries**, on the
ray-injective execution under `hMGU`
(`BehaviourNormalisationCounterexample.freeLoop_not_finiteEntries`). -/
theorem freeLoop_not_normalisingEntries : ¬ NormalisingEntries hMGU S freeLoop :=
  freeLoop_not_finiteEntries hMGU

/-- **Why the tests of a behaviour relative to a universe are taken in it.** On sets of entries,
`{V}^⊥` relative to `𝒰_SN` is empty, since nothing is orthogonal to `V`, but its bi-orthogonal
relative to `𝒰_SN` contains `∅`, by Lemma 6.5 relative to `𝒰_SN`. So, with `V` allowed as a
test although it lies outside `𝒰_SN`, `{V}^⊥` would be a behaviour relative to `𝒰_SN` that is
not its own bi-orthogonal and does not contain `∅`. -/
theorem freeLoop_test_outside :
    (∀ X, ¬ PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (fun Ψ => Ψ = freeLoop) X) ∧
      PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
          (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
            fun Ψ => Ψ = freeLoop))
        (emptyConstellation σ) :=
  ⟨fun X h => not_orthogonalFin_freeLoop hMGU X
      ((orthogonalFin_comm hMGU S freeLoop X).mp (h.2 freeLoop rfl)),
    lemma6_5_normalisingEntries hMGU PreBehaviour.orthogonalIn_subset_universe⟩

end Outside

end TranscendentalSyntax.SourceStellar.RelativeBehavioursExamples
