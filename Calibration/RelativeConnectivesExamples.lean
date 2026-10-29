import Calibration.RelativeBehavioursExamples
import TranscendentalSyntax.RelativeConnectives

/-!
# The connectives relative to the normalising constellations need disjointness

Calibrations of `RelativeConnectives`, step 2 of #58's plan for C3. The universe `𝒰_SN` of
normalising constellations is not closed under `⊎`, so a pre-tensor can leave it; the results of
`RelativeConnectives` take the pre-tensors they use to lie in `𝒰_SN` as hypotheses, which
disjointness gives. The signature is `BehavioursClassesExamples`' two colours `c` and `d`, with
no argument, and every colour is selected, for the execution and for the orthogonality.

- **Counting classes, two normalising constellations can diverge together.** #278's
  `Φ = [+c, +d] + [−c]` has one class and `Φ′ = [−c, −d]` has no link, so both normalise, but
  `Φ ⊎ Φ′` has a class for every even cycle (`normalisingClasses_not_closed`).
- **Without disjointness, the tensor relative to `𝒰_SN` can be all of `𝒰_SN`**, counting
  classes: the pre-tensor of pre-behaviours that contain `Φ` and `Φ′` contains `Φ ⊎ Φ′`, to
  which no constellation is orthogonal (#286), so its orthogonal relative to `𝒰_SN` is empty
  (`tensorIn_eq_universe`). So the tensor of `{Φ}` and `{Φ′}` is `𝒰_SN`
  (`tensorIn_singletons`), and so is that of the behaviours `{Φ}^⊥⊥` and `{Φ′}^⊥⊥` relative to
  `𝒰_SN`, which contain `Φ` and `Φ′` (`tensorIn_behaviours`).
- **ES2022 Lemma 6.4 fails relative to `𝒰_SN` without its hypotheses**, counting classes, at
  `C = B = 𝒰^⊥` and `A = D = 𝒰` (`lemma6_4_fails`, by
  `PreBehaviour.IsPole.not_lemma6_4_in`).
- **ES2022 Prop 5.23 fails relative to `𝒰_SN` without its hypothesis**, counting classes, for
  `A = {Φ}^⊥⊥` and `B = {Φ′}^⊥`, whose pre-tensor `A ⊙ B^⊥` contains `Φ ⊎ Φ′`: for any `ex`
  such that every test of `B` sees each `∅ ⊎ Φa` and `ex (∅ ⊎ Φa)` alike, as the identity does,
  some member of `A ⊸ B` (`∅`, in the proof) does not send `A` into `B` through `ex`
  (`prop5_23_fails`, by `PreBehaviour.IsPole.pretensor_subset_of_prop5_23`).
- **On sets of entries too.** `N = [+c, +d, Y]` and `Φ′` have no link, so both normalise, but
  in `N ⊎ Φ′` the 2-cycle through the two stars (`cycleDiagramY`, as #278's `cycleDiagram`)
  carries the free uncoloured ray `Y`, so its covers have pairwise different entries
  (`normalisingEntries_not_closed`, by #286's `not_finiteEntries_of_onCycle`). So Lemma 6.4
  fails without its hypotheses on sets of entries as well (`lemma6_4_fails_entries`). The
  collapse of the tensor is shown counting classes only.

Scope: as in `RelativeConnectives`, a proposed repair, not the sources' semantics, on the
library's ray-injective execution; the results on sets of entries are under `hMGU`, and those
counting classes do not use it. Classes are counted up to diagram isomorphism, and entries are
stars up to α and reindexing. A calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.RelativeConnectivesExamples

open BehavioursClassesExamples BehaviourNormalisationCounterexample RelativeBehavioursExamples

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-! ## A star whose coloured rays have one polarity has no link -/

section Unlinked

variable {s : RawStar σ}

/-- Beyond its one star, a constellation of one star has none. -/
theorem ofList_one_none {i : Nat} (hi : 1 ≤ i) : RawConstellation.ofList [s] i = none :=
  List.getElem?_eq_none (by simp; omega)

/-- **A constellation of one star whose rays with a selected colour all have one polarity has no
link**, every colour selected: dual rays have opposite polarities. -/
theorem ofList_unlinked {p : Bool}
    (hs : ∀ i : Fin s.1, HasSelectedColour S (s.2 i) → ∃ f, s.2 i = ray f p)
    (d : DependencyEdge (RawConstellation.ofList [s]) S) : False := by
  have key : ∀ {i : Nat} (r : IndexedRay (RawConstellation.ofList [s]) i),
      HasSelectedColour S r.value → ∃ f, r.value = ray f p := by
    intro i r hr
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain ⟨h, hv⟩ := value_of_found (show RawConstellation.ofList [s] 0 = some s from rfl) r
      rw [hv] at hr ⊢
      exact hs _ hr
    · have hf := r.found
      rw [ofList_one_none hi] at hf
      cases hf
  obtain ⟨f, hf⟩ := key d.left d.dual.1
  obtain ⟨g, hg⟩ := key d.right d.dual.2.1
  have hd := d.dual
  rw [hf, hg] at hd
  obtain ⟨-, -, -, hp⟩ := dual_ray_iff.mp hd
  cases p <;> exact absurd hp (by decide)

/-- **So it has finitely many correct saturated classes**: each is the one-vertex diagram on its
star (#179's census, `unlinkedCensus`). -/
theorem ofList_finiteClasses (h : DependencyEdge (RawConstellation.ofList [s]) S → False) :
    (RawConstellation.ofList [s]).FiniteClasses S := by
  have ho : ∀ o : (RawConstellation.ofList [s]).Occurrence, o = ⟨0, rfl⟩ := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · rw [ofList_one_none h] at hi
      simp at hi
  refine ⟨[RayInjectiveCorrectSaturatedDiagram.single h ⟨0, rfl⟩], fun d => ?_⟩
  rw [← (unlinkedCensus h).leftInv d, ho ((unlinkedCensus h).forward d)]
  exact List.mem_singleton.mpr rfl

/-- **`Φ′ = [−c, −d]` has no link**, every colour selected. -/
theorem Φ'_unlinked : DependencyEdge Φ' S → False :=
  ofList_unlinked (p := false) fun i _ => ⟨i, rfl⟩

end Unlinked

/-! ## Counting classes: the normalising constellations are not closed under union -/

section Classes

/-- **#278's `Φ = [+c, +d] + [−c]` and `Φ′ = [−c, −d]` normalise, counting classes, and their
union does not**: `Φ` has one class (`BehavioursClassesExamples.Φ_singleClass`), `Φ′` has no
link, and `Φ ⊎ Φ′` has a class for every even cycle
(`BehavioursClassesExamples.union_not_finiteClasses`). -/
theorem normalisingClasses_not_closed :
    NormalisingClasses S Φ ∧ NormalisingClasses S Φ' ∧
      ¬ NormalisingClasses S (Φ.disjointUnion Φ') :=
  ⟨Φ_singleClass.finiteClasses, ofList_finiteClasses Φ'_unlinked, union_not_normalisingClasses⟩

/-- **The tensor relative to `𝒰_SN` of pre-behaviours containing `Φ` and `Φ′` is all of
`𝒰_SN`**, counting classes: their pre-tensor contains `Φ ⊎ Φ′`, which no constellation is
orthogonal to (`BehaviourNormalisationCounterexample.not_orthogonalFinClasses_union`), so its
orthogonal relative to `𝒰_SN` is empty. -/
theorem tensorIn_eq_universe {A B : PreBehaviour σ} (hA : A Φ) (hB : B Φ') :
    PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S) A B =
      NormalisingClasses S :=
  funext fun _ => propext ⟨fun h => h.1, fun hX => ⟨hX, fun Θ hΘ =>
    (not_orthogonalFinClasses_union Θ ((orthogonalFinClasses_comm S union Θ).mp
      (hΘ.2 union ⟨Φ, Φ', hA, hB, rfl⟩))).elim⟩⟩

/-- **So the tensor of `{Φ}` and `{Φ′}` relative to `𝒰_SN` is all of `𝒰_SN`.** -/
theorem tensorIn_singletons :
    PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S) (fun Ψ => Ψ = Φ)
      (fun Ψ => Ψ = Φ') = NormalisingClasses S :=
  tensorIn_eq_universe rfl rfl

/-- **And so is the tensor of the behaviours `{Φ}^⊥⊥` and `{Φ′}^⊥⊥` relative to `𝒰_SN`**, which
contain `Φ` and `Φ′`. -/
theorem tensorIn_behaviours :
    PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ)) ∧
      PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ')) ∧
      PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ))
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ')) = NormalisingClasses S := by
  obtain ⟨hΦ, hΦ', -⟩ := normalisingClasses_not_closed
  refine ⟨⟨_, PreBehaviour.orthogonalIn_subset_universe, rfl⟩,
    ⟨_, PreBehaviour.orthogonalIn_subset_universe, rfl⟩, tensorIn_eq_universe ?_ ?_⟩
  · exact PreBehaviour.subset_biorthogonalIn isPole_normalisingClasses.symm
      (by rintro _ rfl; exact hΦ) Φ rfl
  · exact PreBehaviour.subset_biorthogonalIn isPole_normalisingClasses.symm
      (by rintro _ rfl; exact hΦ') Φ' rfl

/-- **ES2022 Lemma 6.4 fails relative to `𝒰_SN` without its hypotheses**, counting classes: at
`C = B = 𝒰^⊥` and `A = D = 𝒰`, with `𝒰 = 𝒰_SN` (`PreBehaviour.IsPole.not_lemma6_4_in`), as
`Φ` and `Φ′` normalise but `Φ ⊎ Φ′` does not. -/
theorem lemma6_4_fails :
    ¬ ∀ Θ : RawConstellation σ,
      PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.limpIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            (NormalisingClasses S)) (NormalisingClasses S))
        (PreBehaviour.limpIn (NormalisingClasses S) (OrthogonalFinClasses S) (NormalisingClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            (NormalisingClasses S))) Θ →
      PreBehaviour.limpIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            (NormalisingClasses S)) (NormalisingClasses S))
        (PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (NormalisingClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            (NormalisingClasses S))) Θ :=
  isPole_normalisingClasses.not_lemma6_4_in normalisingClasses_not_closed.1
    normalisingClasses_not_closed.2.1 normalisingClasses_not_closed.2.2

/-- **ES2022 Prop 5.23 fails relative to `𝒰_SN` without its hypothesis**, counting classes, for
`A = {Φ}^⊥⊥` and `B = {Φ′}^⊥`: their pre-tensor `A ⊙ B^⊥` contains `Φ ⊎ Φ′`, outside `𝒰_SN`. So,
for any `ex` such that each test of `B` sees each `∅ ⊎ Φa` and `ex (∅ ⊎ Φa)` alike, as the
identity does, some member of `A ⊸ B` (`∅`, in the proof) does not send `A` into `B` through
`ex` (`PreBehaviour.IsPole.pretensor_subset_of_prop5_23`). -/
theorem prop5_23_fails {ex : RawConstellation σ → RawConstellation σ}
    (hL : ∀ Φa Φb,
      PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          fun Ψ => Ψ = Φ) Φa →
      PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          fun Ψ => Ψ = Φ') Φb →
      SeesExecution (OrthogonalFinClasses S) ex ((emptyConstellation σ).disjointUnion Φa) Φb) :
    ¬ ∀ Φf, PreBehaviour.limpIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ))
        (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          fun Ψ => Ψ = Φ') Φf →
      ∀ Φa, PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
            fun Ψ => Ψ = Φ) Φa →
        PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
          (fun Ψ => Ψ = Φ') (ex (Φf.disjointUnion Φa)) := by
  intro h
  obtain ⟨hΦ, hΦ', hU⟩ := normalisingClasses_not_closed
  have hP := isPole_normalisingClasses (σ := σ) (S := S)
  refine hU (hP.pretensor_subset_of_prop5_23 ⟨_, by rintro _ rfl; exact hΦ', rfl⟩ hL h _
    ⟨Φ, Φ', ?_, ?_, rfl⟩)
  · exact PreBehaviour.subset_biorthogonalIn hP.symm (by rintro _ rfl; exact hΦ) Φ rfl
  · exact PreBehaviour.subset_biorthogonalIn hP.symm (by rintro _ rfl; exact hΦ') Φ' rfl

end Classes

/-! ## On sets of entries: two normalising constellations whose union does not normalise -/

section Entries

/-- `[+c, +d, Y]`, with `Y` the variable `0`. -/
def plusY : RawStar σ :=
  ⟨3, fun i => if i.val = 0 then ray 0 true else if i.val = 1 then ray 1 true else .var 0⟩

/-- **`N = [+c, +d, Y]`**, one star. -/
def plusYConstellation : RawConstellation σ := RawConstellation.ofList [plusY]

/-- `N ⊎ Φ′`: `[+c, +d, Y]` at `0` and `[−c, −d]` at `1`. -/
abbrev unionY : RawConstellation σ := plusYConstellation.disjointUnion Φ'

theorem unionY_zero : unionY 0 = some plusY := rfl

theorem unionY_one : unionY 1 = some (pair false) := rfl

/-- The rays of `[+c, +d, Y]`, wherever it is: `+c` at `0`, `+d` at `1`, and `Y` at `2`. -/
theorem plusY_ray {R : RawConstellation σ} {ℓ : Nat} (hR : R ℓ = some plusY) (r : IndexedRay R ℓ) :
    (r.index.val = 0 ∧ r.value = ray 0 true) ∨ (r.index.val = 1 ∧ r.value = ray 1 true) ∨
      r.value = .var 0 := by
  obtain ⟨hlt, hv⟩ := value_of_found hR r
  have hlt' : r.index.val < 3 := hlt
  rcases (by omega : r.index.val = 0 ∨ r.index.val = 1 ∨ r.index.val = 2) with h0 | h1 | h2
  · exact .inl ⟨h0, hv.trans (by simp [plusY, h0])⟩
  · exact .inr (.inl ⟨h1, hv.trans (by simp [plusY, h1])⟩)
  · exact .inr (.inr (hv.trans (by simp [plusY, h2])))

/-- **`N = [+c, +d, Y]` has no link**: its coloured rays are both positive. -/
theorem plusY_unlinked : DependencyEdge plusYConstellation S → False :=
  ofList_unlinked (p := true) fun i hi => by
    have hi3 : i.val < 3 := i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
    · exact ⟨0, by simp [plusY, h]⟩
    · exact ⟨1, by simp [plusY, h]⟩
    · have hv : plusY.2 i = .var 0 := by simp [plusY, h]
      rw [hv] at hi
      exact hi.elim

/-- The link of the colour `f` from `[+c, +d, Y]` to `[−c, −d]`, for every colour. -/
def cycleLinkY (f : Fin 2) : DependencyEdge unionY S where
  source := 0
  target := 1
  left := rayAt unionY_zero f.val (by have := f.isLt; show f.val < 3; omega)
  right := rayAt unionY_one f.val f.isLt
  dual := by
    rcases fin2_cases f with rfl | rfl <;>
      exact dual_ray_iff.mpr ⟨trivial, trivial, rfl, rfl⟩

/-- **The 2-cycle with a free `Y`**: `[+c, +d, Y]` once and `[−c, −d]` once, linked by `c` (the
edge `0`) and by `d` (the edge `1`), as #278's `cycleDiagram`. -/
def cycleDiagramY : PresentedDiagram unionY S where
  presentation :=
    { graph := cycleGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by rcases fin2_cases v with rfl | rfl <;> rfl
          edge := fun e => cycleLinkY e
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨by decide, fun u v => by
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := ⟨by decide, by decide⟩

/-- **It is ray-injective**: its two links share no end. -/
theorem cycleY_rayInjective : DiagramRayInjective (presentedDiagramOver cycleDiagramY) := by
  intro p e f he hf
  rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases f with rfl | rfl <;>
    first
    | rfl
    | (rcases he with he | he <;> rcases hf with hf | hf <;>
        exact absurd (he.trans hf.symm) (by decide))

/-- **It is correct** (`BehavioursClassesExamples.equalLinked`). -/
theorem cycleY_correct : (presentedDiagramOver cycleDiagramY).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect (@renamingLinked unionY S) cycleDiagramY

/-- **Each port of either star at a position below `2` is at a link.** -/
theorem cycleY_portIncident (v : Fin 2) {k : Nat} (hk : k < 2) :
    PortIncident (presentedDiagramOver cycleDiagramY) ⟨v, k⟩ := by
  rcases fin2_cases v with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨⟨0, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by decide⟩, Or.inr rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inr rfl⟩

/-- **It is saturated** (#185's criterion): the coloured rays of both stars are at links, and
`Y` cannot be linked, as an end of a link has a selected colour. -/
theorem cycleY_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver cycleDiagramY),
      cycleY_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw unionY) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, hd, hk⟩
  apply hfree
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  obtain ⟨r, hr, hsel⟩ :
      ∃ r : IndexedRay unionY v.val, r.index.val = k ∧ HasSelectedColour S r.value := by
    cases out
    · exact ⟨d.right.castOcc hd, hk', d.dual.2.1⟩
    · exact ⟨d.left.castOcc hd, hk', d.dual.1⟩
  refine cycleY_portIncident v ?_
  rcases fin2_cases v with rfl | rfl
  · rcases plusY_ray unionY_zero r with ⟨h0, -⟩ | ⟨h1, -⟩ | hY
    · omega
    · omega
    · rw [hY] at hsel
      exact hsel.elim
  · exact hr ▸ (value_of_found unionY_one r).1

/-- The link by `c`. -/
def cycleEdgeY : Fin cycleDiagramY.presentation.graph.edgeCount := ⟨0, by decide⟩

/-- **The link by `c` lies on a cycle**: the link by `d` joins its two ends. -/
theorem cycleY_onCycle : cycleDiagramY.presentation.graph.OnCycle cycleEdgeY :=
  .step ⟨1, by decide⟩ (by decide) (Or.inl ⟨rfl, rfl⟩) (.refl _)

/-- **`Y` is a free port**: no link uses the position `2`. -/
theorem cycleY_freePort :
    FreePort (presentedDiagramOver cycleDiagramY) ⟨⟨0, Nat.zero_lt_two⟩, 2⟩ := by
  refine ⟨portAvailable_of_ray _ _ (rayAt unionY_zero 2 (by decide)) rfl, ?_⟩
  rintro ⟨e, he | he⟩ <;>
    rcases fin2_cases e with rfl | rfl <;> exact absurd (congrArg RayPort.position he) (by decide)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **On sets of entries, `N = [+c, +d, Y]` and `Φ′ = [−c, −d]` normalise, and `N ⊎ Φ′` does
not**, on the ray-injective execution under `hMGU`: neither has a link, and the cover with
`k + 1` levels of the 2-cycle has `k + 1` copies of `Y`, so the covers' entries are pairwise
different (`not_finiteEntries_of_onCycle`). -/
theorem normalisingEntries_not_closed :
    NormalisingEntries hMGU S plusYConstellation ∧ NormalisingEntries hMGU S Φ' ∧
      ¬ NormalisingEntries hMGU S (plusYConstellation.disjointUnion Φ') :=
  ⟨finiteEntries_of_finiteClasses hMGU (ofList_finiteClasses plusY_unlinked),
    finiteEntries_of_finiteClasses hMGU (ofList_finiteClasses Φ'_unlinked),
    not_finiteEntries_of_onCycle hMGU (presentedDiagramOver cycleDiagramY) cycleY_rayInjective
      cycleY_saturated cycleY_correct cycleEdgeY cycleY_onCycle ⟨_, cycleY_freePort⟩⟩

/-- **So ES2022 Lemma 6.4 fails relative to `𝒰_SN` without its hypotheses on sets of entries
too** (`PreBehaviour.IsPole.not_lemma6_4_in`). -/
theorem lemma6_4_fails_entries :
    ¬ ∀ Θ : RawConstellation σ,
      PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (PreBehaviour.limpIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
          (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
            (NormalisingEntries hMGU S)) (NormalisingEntries hMGU S))
        (PreBehaviour.limpIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
          (NormalisingEntries hMGU S)
          (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
            (NormalisingEntries hMGU S))) Θ →
      PreBehaviour.limpIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
          (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
            (NormalisingEntries hMGU S)) (NormalisingEntries hMGU S))
        (PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
          (NormalisingEntries hMGU S)
          (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
            (NormalisingEntries hMGU S))) Θ :=
  (isPole_normalisingEntries hMGU).not_lemma6_4_in (normalisingEntries_not_closed hMGU).1
    (normalisingEntries_not_closed hMGU).2.1 (normalisingEntries_not_closed hMGU).2.2

end Entries

end TranscendentalSyntax.SourceStellar.RelativeConnectivesExamples
