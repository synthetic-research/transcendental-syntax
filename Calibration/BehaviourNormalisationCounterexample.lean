import Calibration.BehavioursClassesExamples

/-!
# Lemmas 6.5 and 6.6 fail when classes are counted

ES2022 Lemma 6.5 (p. 54) and thesis §70.15 state that the orthogonal of a pre-behaviour is
not empty: if `A` is a pre-behaviour then `A^⊥ ≠ ∅`. Their proof, in the thesis's words: "any
constellation with only uncoloured rays strongly normalises with any constellation, so it is
always part of the orthogonal of a pre-behaviour". ES2022 Lemma 6.6 and thesis §70.16 state
that every member of a behaviour strongly normalises: if `A` is a behaviour and `Φ ∈ A`, then
`|Ex(Φ)| < ∞`. Their proof takes some `Φ′ ∈ A^⊥` by Lemma 6.5, and argues that the infinitely
many saturated correct diagrams of a `Φ` that did not normalise would stay in `Φ ⊎ Φ′`. Both
sources state the two lemmas in a section that fixes `⊥^fin` (ES2022 §6.1, thesis §70.12).

This module refutes both lemmas when classes are counted, for `⊥^fin` and for `⊥^1`.
`|Ex(Φ)| < ∞` is read as finitely many correct saturated classes
(`RawConstellation.FiniteClasses`): ES2022 Def 3.8 states strong normalisation equivalently as
`|CSatDiags(Φ)| < ∞`, and thesis §69.4's `⊥^fin` and `⊥^1` count this way (`OrthogonalFinClasses`,
`OrthogonalOneClasses`), with §69.3's `Ex` for the abstract execution, which keeps one entry for
each diagram (§52.3). The constellation is `BehavioursClassesExamples`' `U = Φ ⊎ Φ′`, that is
`[+c, +d] + [−c]` beside `[−c, −d]`, with every colour selected.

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

Where the lemmas are used: Lemma 6.6 in the MIX case of ES2022 Thm 6.7 (full soundness for
MLL+MIX, thesis §70.17) and in the proof of Lemma 6.8 (thesis §70.18); Lemma 6.5 in the proof
of Lemma 6.6. Thm 6.7 and Lemma 6.8 are not formalised, and nothing here shows that either
fails: this module refutes the two lemmas, not the results whose proofs use them.

What this module does not refute: the readings on sets of entries. There `U` has the one entry
`[]` (#278's `BehavioursClassesExamples.union_entry`), so it has finitely many entries
(`BehavioursClassesExamples.orthogonal_entries`) and meets Lemma 6.6's conclusion, and the empty
constellation is in `{U}^⊥` for `⊥^fin` and `⊥^1` read on sets (`empty_orthogonal_entries`).
Whether Lemmas 6.5 and 6.6 hold on sets of entries is not decided here. `⊥^R` is not
considered.

Scope: the ray-injective reconstruction of ES2022's execution; only the readings on sets of
entries use `hMGU`. Classes are counted up to diagram isomorphism. A calibration for #58 (C3).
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

end TranscendentalSyntax.SourceStellar.BehaviourNormalisationCounterexample
