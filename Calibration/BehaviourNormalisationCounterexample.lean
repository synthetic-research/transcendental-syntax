import Calibration.BehavioursClassesExamples

/-!
# Lemmas 6.5 and 6.6 fail

ES2022 Lemma 6.5 (p. 54) and thesis §70.15 state that the orthogonal of a pre-behaviour is
not empty: if `A` is a pre-behaviour then `A^⊥ ≠ ∅`. Their proof, in the thesis's words: "any
constellation with only uncoloured rays strongly normalises with any constellation, so it is
always part of the orthogonal of a pre-behaviour". ES2022 Lemma 6.6 and thesis §70.16 state
that every member of a behaviour strongly normalises: if `A` is a behaviour and `Φ ∈ A`, then
`|Ex(Φ)| < ∞`. Their proof takes some `Φ′ ∈ A^⊥` by Lemma 6.5, and argues that the infinitely
many saturated correct diagrams of a `Φ` that did not normalise would stay in `Φ ⊎ Φ′`. Both
sources state the two lemmas in a section that fixes `⊥^fin` (ES2022 §6.1, thesis §70.12).

This module refutes both lemmas, for `⊥^fin` and for `⊥^1`, in the two readings of `|Ex|` that
`Orthogonality` formalises: counting correct saturated classes, through a constellation `U`, and
on sets of entries, through a constellation `V`, with every colour selected. In its reading, each
of `U` and `V` diverges on its own and beside any constellation `X`. So its singleton has an
empty orthogonal, against Lemma 6.5, and it lies in the behaviour `∅^⊥`, the orthogonal of the
empty pre-behaviour, which contains every constellation, vacuously, against Lemma 6.6.

**Counting classes.** `|Ex(Φ)| < ∞` is read as finitely many correct saturated classes
(`RawConstellation.FiniteClasses`): ES2022 Def 3.8 states strong normalisation equivalently as
`|CSatDiags(Φ)| < ∞`, and thesis §69.4's `⊥^fin` and `⊥^1` count this way (`OrthogonalFinClasses`,
`OrthogonalOneClasses`), with §69.3's `Ex` for the abstract execution, which keeps one entry for
each diagram (§52.3). `U` is `BehavioursClassesExamples`' `Φ ⊎ Φ′`, that is `[+c, +d] + [−c]`
beside `[−c, −d]`.

- **Every union with `U` has infinitely many classes**, whatever the other constellation `X`
  (`disjointUnion_not_finiteClasses`). `U`'s 2-cycle (`BehavioursClassesExamples.cycleDiagram`),
  relabelled into `X ⊎ U`, where `U`'s star at `i` is at `2i + 1` (`relabelledCycle`, by
  `PresentedDiagram.inr`), keeps its graph, rays and positions. So it is ray-injective, correct
  and closed, and so saturated (`relabelledCycle_rayInjective`, `relabelledCycle_correct`,
  `relabelledCycle_closed`, `relabelledCycle_saturated`), and its link by `c` still lies on a
  cycle. Its covers are then infinitely many classes
  (`RawConstellation.not_finiteClasses_of_onCycle`).
- **So Lemma 6.5 and §70.15 fail** (`finClasses_lemma6_5_fails`, `oneClasses_lemma6_5_fails`).
  No constellation is orthogonal to `U` (`not_orthogonalFinClasses_union`,
  `not_orthogonalOneClasses_union`), so the pre-behaviour `{U}` has an empty orthogonal, and
  `{U}^⊥` is a behaviour with no member. The proof's step fails at the empty constellation:
  its rays are all uncoloured, vacuously, and it is not in `{U}^⊥` (`lemma6_5_proof_fails`).
- **And Lemma 6.6 and §70.16 fail** (`finClasses_lemma6_6_fails`, `oneClasses_lemma6_6_fails`).
  The orthogonal `∅^⊥` of the empty pre-behaviour is a behaviour that contains every
  constellation, vacuously, `U` among them, and `U` has infinitely many classes
  (`BehavioursClassesExamples.union_not_finiteClasses`). The proof breaks where it uses
  Lemma 6.5: since `∅^⊥` contains `U`, the orthogonal of `∅^⊥` is empty, and there is no `Φ′`
  to take (`lemma6_6_proof_fails`).

**On sets of entries.** `|Ex(Φ)|` counts distinct entries (`FiniteEntries`, `OrthogonalFin`,
`OrthogonalOne`), as ES2022 Def 2.27 writes the execution as a set. There `U` is no
counterexample: its classes are closed, so their entries are all `[]` (#278's
`BehavioursClassesExamples.union_entry`), and the empty constellation is in `{U}^⊥`
(`empty_orthogonal_entries`). That is why `V` is needed: `V = [+c, −c, Y]` (`freeLoop`), #207's
loop star with the colour `c` and no argument, beside an uncoloured ray, the variable `Y`.

- **Every union with `V` has infinitely many entries**, whatever `X` is
  (`disjointUnion_not_finiteEntries`), and so has `V` (`freeLoop_not_finiteEntries`). The loop
  that links `V`'s `+c` to its own `−c` is a diagram at any label that holds `V`'s star
  (`freeLoopDiagram`), so at `V`'s own label and at its label in `X ⊎ V`. It is ray-injective
  and correct, its loop lies on a cycle, and `Y` is a free port (`freeLoopDiagram_rayInjective`,
  `freeLoopDiagram_correct`, `freeLoopDiagram_onCycle`, `freeLoopDiagram_freePort`). The entry
  of its cover with `k + 1` levels has `k + 1` rays, one for each copy of `Y`, so these entries
  are pairwise different (`not_finiteEntries_of_onCycle`). And `Y` cannot be linked, as an end
  of a link has a selected colour, so the diagram is saturated in every union
  (`freeLoopDiagram_saturated`), and the divergence survives it.
- **So Lemma 6.5 and §70.15 fail on sets** (`finEntries_lemma6_5_fails`,
  `oneEntries_lemma6_5_fails`). No constellation is orthogonal to `V`
  (`not_orthogonalFin_freeLoop`, `not_orthogonalOne_freeLoop`), so `{V}^⊥` is a behaviour with no
  member, not even the empty constellation (`lemma6_5_proof_fails_entries`).
- **And Lemma 6.6 and §70.16 fail on sets** (`finEntries_lemma6_6_fails`,
  `oneEntries_lemma6_6_fails`). `∅^⊥` contains `V`, whose entries are infinitely many, and the
  orthogonal of `∅^⊥` is empty (`lemma6_6_proof_fails_entries`).

Where the lemmas are used: Lemma 6.6 in the MIX case of ES2022 Thm 6.7 (full soundness for
MLL+MIX, thesis §70.17) and in the proof of Lemma 6.8 (thesis §70.18); Lemma 6.5 in the proof
of Lemma 6.6. Thm 6.7 and Lemma 6.8 are not formalised, and nothing here shows that either
fails: this module refutes the two lemmas, not the results whose proofs use them.

`⊥^R` is not considered.

Scope: the ray-injective reconstruction of ES2022's execution. The results on sets of entries
are under `hMGU`; those counting classes do not use it. Classes are counted up to diagram
isomorphism, and entries are stars up to α and reindexing. A calibration for #58 (C3).
-/

namespace TranscendentalSyntax.SourceStellar.BehaviourNormalisationCounterexample

open BehavioursClassesExamples

/-! ## Every union with `U` has infinitely many classes -/

section Union

variable (X : RawConstellation σ)

/-- **`U`'s 2-cycle in `X ⊎ U`**: `BehavioursClassesExamples.cycleDiagram` relabelled along
`i ↦ 2i + 1`, where `X ⊎ U` has `U`'s stars (`PresentedDiagram.inr`). It has the 2-cycle's
graph, rays and positions. -/
def relabelledCycle : PresentedDiagram (X.disjointUnion union) S :=
  cycleDiagram.inr X

/-- **It is ray-injective**: its links use the ports that the 2-cycle's use. -/
theorem relabelledCycle_rayInjective :
    DiagramRayInjective (presentedDiagramOver (relabelledCycle X)) :=
  (cycleDiagram.relabelMap _ _).rayInjective_iff.mpr cycle_rayInjective

/-- **It is correct**: its equations are the 2-cycle's. -/
theorem relabelledCycle_correct : (presentedDiagramOver (relabelledCycle X)).correct2022 :=
  cycle_correct

/-- **It is closed**: its free ports are the 2-cycle's, which has none. -/
theorem relabelledCycle_closed : DiagramClosed (presentedDiagramOver (relabelledCycle X)) :=
  fun ⟨p, hp⟩ => cycle_closed ⟨p, ((cycleDiagram.relabelMap _ _).freePort_iff p).mp hp⟩

/-- **So it is saturated**: nothing can be linked to a closed diagram. -/
theorem relabelledCycle_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (relabelledCycle X)),
      relabelledCycle_rayInjective X⟩ :
        RayInjectiveDiagram (quotientOfRaw (X.disjointUnion union)) S) :=
  rayInjective_closed_implies_saturated _ (relabelledCycle_closed X)

/-- **Every union with `U` has infinitely many correct saturated classes**, every colour
selected, whatever `X` is: the relabelled 2-cycle's link by `c` still lies on a cycle, so its
covers are infinitely many classes. -/
theorem disjointUnion_not_finiteClasses : ¬ (X.disjointUnion union).FiniteClasses S :=
  RawConstellation.not_finiteClasses_of_onCycle (presentedDiagramOver (relabelledCycle X))
    (relabelledCycle_rayInjective X) (relabelledCycle_saturated X) (relabelledCycle_correct X)
    cycleEdge cycle_onCycle

/-- **No constellation is orthogonal to `U` for `⊥^fin` counting classes** (thesis §69.4's
reading). -/
theorem not_orthogonalFinClasses_union : ¬ OrthogonalFinClasses S X union :=
  disjointUnion_not_finiteClasses X

/-- **Nor for `⊥^1` counting classes**: one class would be finitely many. -/
theorem not_orthogonalOneClasses_union : ¬ OrthogonalOneClasses S X union :=
  fun h => disjointUnion_not_finiteClasses X (RawConstellation.SingleClass.finiteClasses h)

end Union

/-! ## ES2022 Lemma 6.5 and thesis §70.15: `{U}^⊥` is empty -/

section Lemma65

/-- **`{U}^⊥` for `⊥^fin` counting classes**, every colour selected: the constellations `X`
such that `U ⊎ X` has finitely many correct saturated classes. -/
def finClassesOrthogonal : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalFinClasses S) (fun Ψ => Ψ = union)

/-- **`{U}^⊥` for `⊥^1` counting classes**: the constellations `X` such that `U ⊎ X` has
exactly one correct saturated class. -/
def oneClassesOrthogonal : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalOneClasses S) (fun Ψ => Ψ = union)

/-- **ES2022 Lemma 6.5 and thesis §70.15 fail for `⊥^fin` counting classes**: the
pre-behaviour `{U}` has an empty orthogonal, and `{U}^⊥` is a behaviour with no member. A
member would be orthogonal to `U`, as `⊥^fin` is symmetric. -/
theorem finClasses_lemma6_5_fails :
    PreBehaviour.IsBehaviour (OrthogonalFinClasses S) finClassesOrthogonal ∧
      ∀ X, ¬ finClassesOrthogonal X :=
  ⟨⟨_, rfl⟩, fun X h => not_orthogonalFinClasses_union X
    ((orthogonalFinClasses_comm S union X).mp (h union rfl))⟩

/-- **ES2022 Lemma 6.5 and thesis §70.15 fail for `⊥^1` counting classes**: the pre-behaviour
`{U}` has an empty orthogonal, and `{U}^⊥` is a behaviour with no member. -/
theorem oneClasses_lemma6_5_fails :
    PreBehaviour.IsBehaviour (OrthogonalOneClasses S) oneClassesOrthogonal ∧
      ∀ X, ¬ oneClassesOrthogonal X :=
  ⟨⟨_, rfl⟩, fun X h => not_orthogonalOneClasses_union X
    ((orthogonalOneClasses_comm S union X).mp (h union rfl))⟩

/-- **The step of Lemma 6.5's proof fails at the empty constellation**: its rays are all
uncoloured (`Term.hasColour`), vacuously, as it has none, yet it is not in `{U}^⊥`, for
`⊥^fin` or for `⊥^1` counting classes. The proof claims that a constellation with only
uncoloured rays is orthogonal to every constellation. -/
theorem lemma6_5_proof_fails :
    (∀ i (r : IndexedRay (emptyConstellation σ) i), r.value.hasColour = false) ∧
      ¬ finClassesOrthogonal (emptyConstellation σ) ∧
        ¬ oneClassesOrthogonal (emptyConstellation σ) :=
  ⟨fun _ r => (nomatch r.found), finClasses_lemma6_5_fails.2 _, oneClasses_lemma6_5_fails.2 _⟩

end Lemma65

/-! ## ES2022 Lemma 6.6 and thesis §70.16: `U` is in a behaviour -/

section Lemma66

/-- **ES2022 Lemma 6.6 and thesis §70.16 fail for `⊥^fin` counting classes**: `∅^⊥`, the
orthogonal of the empty pre-behaviour, is a behaviour, it contains `U`, as it contains every
constellation, and `U` has infinitely many correct saturated classes. -/
theorem finClasses_lemma6_6_fails :
    PreBehaviour.IsBehaviour (OrthogonalFinClasses S)
        (PreBehaviour.orthogonal (OrthogonalFinClasses S) fun _ : RawConstellation σ => False) ∧
      PreBehaviour.orthogonal (OrthogonalFinClasses S) (fun _ => False) union ∧
        ¬ union.FiniteClasses S :=
  ⟨⟨_, rfl⟩, fun _ h => h.elim, union_not_finiteClasses⟩

/-- **ES2022 Lemma 6.6 and thesis §70.16 fail for `⊥^1` counting classes**: `∅^⊥` is a
behaviour, it contains `U`, and `U` has infinitely many correct saturated classes. -/
theorem oneClasses_lemma6_6_fails :
    PreBehaviour.IsBehaviour (OrthogonalOneClasses S)
        (PreBehaviour.orthogonal (OrthogonalOneClasses S) fun _ : RawConstellation σ => False) ∧
      PreBehaviour.orthogonal (OrthogonalOneClasses S) (fun _ => False) union ∧
        ¬ union.FiniteClasses S :=
  ⟨⟨_, rfl⟩, fun _ h => h.elim, union_not_finiteClasses⟩

/-- **The proof of Lemma 6.6 breaks where it uses Lemma 6.5**: for `A = ∅^⊥` it takes some
`Φ′ ∈ A^⊥`, but `A` contains `U`, so `A^⊥` lies in `{U}^⊥`, which is empty, for `⊥^fin` and
for `⊥^1` counting classes. -/
theorem lemma6_6_proof_fails (X : RawConstellation σ) :
    ¬ PreBehaviour.orthogonal (OrthogonalFinClasses S)
        (PreBehaviour.orthogonal (OrthogonalFinClasses S) fun _ => False) X ∧
      ¬ PreBehaviour.orthogonal (OrthogonalOneClasses S)
        (PreBehaviour.orthogonal (OrthogonalOneClasses S) fun _ => False) X :=
  ⟨fun h => finClasses_lemma6_5_fails.2 X (PreBehaviour.orthogonal_antitone
      (fun _ hΨ => hΨ ▸ finClasses_lemma6_6_fails.2.1) X h),
    fun h => oneClasses_lemma6_5_fails.2 X (PreBehaviour.orthogonal_antitone
      (fun _ hΨ => hΨ ▸ oneClasses_lemma6_6_fails.2.1) X h)⟩

end Lemma66

/-! ## On sets of entries, `{U}^⊥` is not empty -/

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **On sets of entries, the empty constellation is in `{U}^⊥`**, for `⊥^fin` and `⊥^1`
(ES2022 Def 5.1 read on sets), on the ray-injective execution under `hMGU`: `U ⊎ ∅` presents
`U`, whose one entry is `[]` (`BehavioursClassesExamples.orthogonal_entries`). So on sets of
entries the pre-behaviour `{U}` is no counterexample to Lemma 6.5. -/
theorem empty_orthogonal_entries :
    PreBehaviour.orthogonal (OrthogonalFin hMGU S) (fun Ψ => Ψ = union) (emptyConstellation σ) ∧
      PreBehaviour.orthogonal (OrthogonalOne hMGU S) (fun Ψ => Ψ = union)
        (emptyConstellation σ) := by
  have h := rayInjectiveExecutionEntries_presentationEquiv hMGU (S := S)
    (RawConstellation.disjointUnion_empty_right union)
  refine ⟨fun _ hΨ => ?_, fun _ hΨ => ?_⟩ <;> subst hΨ
  · show FiniteEntries _
    rw [h]
    exact (orthogonal_entries hMGU).2.2.1
  · show SingleEntry _
    rw [h]
    exact (orthogonal_entries hMGU).1

end Entries

/-! ## On sets of entries: a loop beside a free uncoloured ray -/

section FreeLoop

/-- The star of `V`, `[+c, −c, Y]`, with `Y` the variable `0`: #207's loop star
`[+b(X), −b(X)]`, here with the colour `c` and no argument, beside the uncoloured ray `Y`. -/
def freeLoopStar : RawStar σ :=
  ⟨3, fun i => if i.val = 0 then ray 0 true else if i.val = 1 then ray 0 false else .var 0⟩

/-- **`V = [+c, −c, Y]`**, one star. -/
def freeLoop : RawConstellation σ := RawConstellation.ofList [freeLoopStar]

/-- `V`'s star is at `0`. -/
theorem freeLoop_zero : freeLoop 0 = some freeLoopStar := rfl

/-- **In `X ⊎ V`, `V`'s star is at `1`.** -/
theorem disjointUnion_freeLoop_one (X : RawConstellation σ) :
    X.disjointUnion freeLoop 1 = some freeLoopStar :=
  RawConstellation.disjointUnion_odd X freeLoop 0

private theorem fin1_eq (u v : Fin 1) : u = v :=
  Fin.ext (by have := u.isLt; have := v.isLt; omega)

variable {R : RawConstellation σ} {ℓ : Nat} (h : R ℓ = some freeLoopStar)

/-- The rays of `V`'s star, wherever it is: `+c` at `0`, `−c` at `1`, and `Y` at `2`. -/
private theorem freeLoop_ray (hR : R ℓ = some freeLoopStar) (r : IndexedRay R ℓ) :
    r.index.val = 0 ∨ r.index.val = 1 ∨ r.value = .var 0 := by
  obtain ⟨hlt, hv⟩ := value_of_found hR r
  have hlt' : r.index.val < 3 := hlt
  rcases (by omega : r.index.val = 0 ∨ r.index.val = 1 ∨ r.index.val = 2) with h0 | h1 | h2
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr (hv.trans (congrArg freeLoopStar.2
      (Fin.ext h2 : (⟨r.index.val, hlt⟩ : Fin 3) = ⟨2, by decide⟩))))

/-- **The loop of `V`'s star at `ℓ`**, every colour selected: its `+c` linked to its own
`−c`. -/
def freeLoopLink : DependencyEdge R S where
  source := ℓ
  target := ℓ
  left := rayAt h 0 (by decide)
  right := rayAt h 1 (by decide)
  dual := (dual_ray_iff (f := 0) (g := 0) (p := true) (q := false)).mpr ⟨trivial, trivial, rfl, rfl⟩

/-- **`V`'s loop as a diagram, at any label `ℓ` that holds `V`'s star**: one vertex, labelled
`ℓ`, with one loop. -/
def freeLoopDiagram : PresentedDiagram R S where
  presentation :=
    { graph := { vertexCount := 1, edgeCount := 1, source := fun _ => 0, target := fun _ => 0 }
      map :=
        { vertex := fun _ => ℓ
          vertexDefined := fun _ => by simp [Occurs, h]
          edge := fun _ => freeLoopLink h
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨Nat.one_pos, fun u v => by
    rw [fin1_eq u v]
    exact .refl _⟩
  rayLinksSimple := ⟨fun _ h' => Nat.zero_ne_one (congrArg RayPort.position h'),
    fun e f hef => absurd (fin1_eq e f) hef⟩

/-- The loop. -/
def freeLoopEdge : Fin 1 := ⟨0, Nat.one_pos⟩

/-- **The loop lies on a cycle**: its two ends are one vertex. -/
theorem freeLoopDiagram_onCycle :
    (presentedDiagramOver (freeLoopDiagram h)).graph.OnCycle freeLoopEdge :=
  .refl _

/-- **It is ray-injective**: it has one link. -/
theorem freeLoopDiagram_rayInjective :
    DiagramRayInjective (presentedDiagramOver (freeLoopDiagram h)) :=
  fun _ e f _ _ => fin1_eq e f

/-- **It is correct** (`BehavioursClassesExamples.equalLinked`). -/
theorem freeLoopDiagram_correct : (presentedDiagramOver (freeLoopDiagram h)).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect (@renamingLinked R S) (freeLoopDiagram h)

/-- **`Y` is a free port**: no link uses it. -/
theorem freeLoopDiagram_freePort :
    FreePort (presentedDiagramOver (freeLoopDiagram h)) ⟨⟨0, Nat.one_pos⟩, 2⟩ := by
  refine ⟨portAvailable_of_ray _ _ (rayAt h 2 (by decide)) rfl, ?_⟩
  rintro ⟨e, he | he⟩
  · have h' : (0 : Nat) = 2 := congrArg RayPort.position he
    exact absurd h' (by decide)
  · have h' : (1 : Nat) = 2 := congrArg RayPort.position he
    exact absurd h' (by decide)

/-- **It is saturated** (#185's criterion): `+c` and `−c` are at the loop, and `Y` cannot be
linked, as an end of a link has a selected colour. -/
theorem freeLoopDiagram_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (freeLoopDiagram h)),
      freeLoopDiagram_rayInjective h⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, hd, hk⟩
  have hv : cond out d.source d.target = ℓ := hd
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  obtain ⟨r, hr, hsel⟩ :
      ∃ r : IndexedRay R ℓ, r.index.val = k ∧ HasSelectedColour S r.value := by
    cases out
    · exact ⟨d.right.castOcc hv, hk', d.dual.2.1⟩
    · exact ⟨d.left.castOcc hv, hk', d.dual.1⟩
  obtain rfl : v = ⟨0, Nat.one_pos⟩ := fin1_eq _ _
  rcases freeLoop_ray h r with h0 | h1 | hY
  · obtain rfl : k = 0 := hr.symm.trans h0
    exact hfree ⟨freeLoopEdge, Or.inl rfl⟩
  · obtain rfl : k = 1 := hr.symm.trans h1
    exact hfree ⟨freeLoopEdge, Or.inr rfl⟩
  · rw [hY] at hsel
    exact hsel.elim

end FreeLoop

section FreeLoopEntries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`V` has infinitely many entries**, on the ray-injective execution under `hMGU`: the
entry of its loop's cover with `k + 1` levels has `k + 1` rays, one for each copy of `Y`. -/
theorem freeLoop_not_finiteEntries :
    ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU freeLoop S) :=
  not_finiteEntries_of_onCycle hMGU (presentedDiagramOver (freeLoopDiagram freeLoop_zero))
    (freeLoopDiagram_rayInjective _) (freeLoopDiagram_saturated _) (freeLoopDiagram_correct _)
    freeLoopEdge (freeLoopDiagram_onCycle _) ⟨_, freeLoopDiagram_freePort _⟩

/-- **Every union with `V` has infinitely many entries**, every colour selected, whatever `X`
is: `V`'s loop is a diagram at `V`'s label in `X ⊎ V`, and its free ray `Y` cannot be
linked there either. -/
theorem disjointUnion_not_finiteEntries (X : RawConstellation σ) :
    ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU (X.disjointUnion freeLoop) S) :=
  not_finiteEntries_of_onCycle hMGU
    (presentedDiagramOver (freeLoopDiagram (disjointUnion_freeLoop_one X)))
    (freeLoopDiagram_rayInjective _) (freeLoopDiagram_saturated _) (freeLoopDiagram_correct _)
    freeLoopEdge (freeLoopDiagram_onCycle _) ⟨_, freeLoopDiagram_freePort _⟩

/-- **No constellation is orthogonal to `V` for `⊥^fin` on sets of entries** (ES2022 Def 5.1
read on sets). -/
theorem not_orthogonalFin_freeLoop (X : RawConstellation σ) :
    ¬ OrthogonalFin hMGU S X freeLoop :=
  disjointUnion_not_finiteEntries hMGU X

/-- **Nor for `⊥^1` on sets**: one entry would be finitely many. -/
theorem not_orthogonalOne_freeLoop (X : RawConstellation σ) :
    ¬ OrthogonalOne hMGU S X freeLoop :=
  fun ⟨s, hs⟩ => disjointUnion_not_finiteEntries hMGU X
    ⟨[s], fun s' h => List.mem_singleton.mpr ((hs s').mp h)⟩

/-- **`{V}^⊥` for `⊥^fin` on sets of entries**, every colour selected. -/
def finEntriesOrthogonal : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalFin hMGU S) (fun Ψ => Ψ = freeLoop)

/-- **`{V}^⊥` for `⊥^1` on sets of entries.** -/
def oneEntriesOrthogonal : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalOne hMGU S) (fun Ψ => Ψ = freeLoop)

/-- **ES2022 Lemma 6.5 and thesis §70.15 fail for `⊥^fin` on sets of entries**: the
pre-behaviour `{V}` has an empty orthogonal, and `{V}^⊥` is a behaviour with no member. -/
theorem finEntries_lemma6_5_fails :
    PreBehaviour.IsBehaviour (OrthogonalFin hMGU S) (finEntriesOrthogonal hMGU) ∧
      ∀ X, ¬ finEntriesOrthogonal hMGU X :=
  ⟨⟨_, rfl⟩, fun X h => not_orthogonalFin_freeLoop hMGU X
    ((orthogonalFin_comm hMGU S freeLoop X).mp (h freeLoop rfl))⟩

/-- **ES2022 Lemma 6.5 and thesis §70.15 fail for `⊥^1` on sets of entries**: the
pre-behaviour `{V}` has an empty orthogonal, and `{V}^⊥` is a behaviour with no member. -/
theorem oneEntries_lemma6_5_fails :
    PreBehaviour.IsBehaviour (OrthogonalOne hMGU S) (oneEntriesOrthogonal hMGU) ∧
      ∀ X, ¬ oneEntriesOrthogonal hMGU X :=
  ⟨⟨_, rfl⟩, fun X h => not_orthogonalOne_freeLoop hMGU X
    ((orthogonalOne_comm hMGU S freeLoop X).mp (h freeLoop rfl))⟩

/-- **The step of Lemma 6.5's proof fails at the empty constellation on sets of entries
too**: its rays are all uncoloured, vacuously, yet it is not in `{V}^⊥`, for `⊥^fin` or for
`⊥^1`. -/
theorem lemma6_5_proof_fails_entries :
    (∀ i (r : IndexedRay (emptyConstellation σ) i), r.value.hasColour = false) ∧
      ¬ finEntriesOrthogonal hMGU (emptyConstellation σ) ∧
        ¬ oneEntriesOrthogonal hMGU (emptyConstellation σ) :=
  ⟨lemma6_5_proof_fails.1, (finEntries_lemma6_5_fails hMGU).2 _,
    (oneEntries_lemma6_5_fails hMGU).2 _⟩

/-- **ES2022 Lemma 6.6 and thesis §70.16 fail for `⊥^fin` on sets of entries**: `∅^⊥` is a
behaviour, it contains `V`, as it contains every constellation, and `V` has infinitely many
entries. -/
theorem finEntries_lemma6_6_fails :
    PreBehaviour.IsBehaviour (OrthogonalFin hMGU S)
        (PreBehaviour.orthogonal (OrthogonalFin hMGU S) fun _ : RawConstellation σ => False) ∧
      PreBehaviour.orthogonal (OrthogonalFin hMGU S) (fun _ => False) freeLoop ∧
        ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU freeLoop S) :=
  ⟨⟨_, rfl⟩, fun _ h => h.elim, freeLoop_not_finiteEntries hMGU⟩

/-- **ES2022 Lemma 6.6 and thesis §70.16 fail for `⊥^1` on sets of entries**: `∅^⊥` is a
behaviour, it contains `V`, and `V` has infinitely many entries. -/
theorem oneEntries_lemma6_6_fails :
    PreBehaviour.IsBehaviour (OrthogonalOne hMGU S)
        (PreBehaviour.orthogonal (OrthogonalOne hMGU S) fun _ : RawConstellation σ => False) ∧
      PreBehaviour.orthogonal (OrthogonalOne hMGU S) (fun _ => False) freeLoop ∧
        ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU freeLoop S) :=
  ⟨⟨_, rfl⟩, fun _ h => h.elim, freeLoop_not_finiteEntries hMGU⟩

/-- **On sets of entries too, the proof of Lemma 6.6 breaks where it uses Lemma 6.5**: `∅^⊥`
contains `V`, so its orthogonal lies in `{V}^⊥`, which is empty, for `⊥^fin` and for `⊥^1`. -/
theorem lemma6_6_proof_fails_entries (X : RawConstellation σ) :
    ¬ PreBehaviour.orthogonal (OrthogonalFin hMGU S)
        (PreBehaviour.orthogonal (OrthogonalFin hMGU S) fun _ => False) X ∧
      ¬ PreBehaviour.orthogonal (OrthogonalOne hMGU S)
        (PreBehaviour.orthogonal (OrthogonalOne hMGU S) fun _ => False) X :=
  ⟨fun h => (finEntries_lemma6_5_fails hMGU).2 X (PreBehaviour.orthogonal_antitone
      (fun _ hΨ => hΨ ▸ (finEntries_lemma6_6_fails hMGU).2.1) X h),
    fun h => (oneEntries_lemma6_5_fails hMGU).2 X (PreBehaviour.orthogonal_antitone
      (fun _ hΨ => hΨ ▸ (oneEntries_lemma6_6_fails hMGU).2.1) X h)⟩

end FreeLoopEntries

end TranscendentalSyntax.SourceStellar.BehaviourNormalisationCounterexample
