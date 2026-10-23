import TranscendentalSyntax.ExecutionEntries
import TranscendentalSyntax.PartialExecutionEntries
import TranscendentalSyntax.PartialExecutionRoundTrip

/-!
# Partial execution and confluence, as sets of entries

ES2022 Def 2.27 writes the execution as a set, `{⇓δ | δ ∈ CSatDiags_A(Φ)}`; the
library's is a family indexed by the correct saturated classes, which keeps
multiplicities (thesis §52.3). This module proves ES2022 Lemma 3.17 with `Φ′ = ∅`
and Thm 3.18, thesis Lemma 64.9 and Thm 64.10, read on the sets of entries
(`rayInjectiveExecutionEntries`, in `ExecutionEntries`; by
`rayInjectiveExecutionEntries_iff`, the stars of the execution as a constellation,
up to α and reindexing), in the fragment of #184 under H1′ (semantic separation,
which H1 implies) and H2 (#135, gate 5):
- **The step of Thm 3.18.** In the fragment, `A ∪ B` and `A` give the same links
  on `Ex_B(Φ)` (`rayInjectiveExecutionRaw_sameLinks`): `Ex_B(Φ)` is objective
  (`rayInjectiveExecutionRaw_objective`), so a link for `A ∪ B` is one for `A` or
  for `B` (`ObjectiveRay.dual_union`), and it has none for `B`
  (`rayInjectiveExecutionRaw_no_dependencyEdge`). Selections that give the same
  links give equivalent executions (`rayInjectiveExecutionRaw_reselect`, in
  `ExecutionEntries`), so `Ex_{A∪B}(Ex_B(Φ))` and `Ex_A(Ex_B(Φ))` are equivalent
  presentations, multiplicities included (`rayInjectiveExecutionRaw_after`),
  without disjointness, H1, H1′ or H2.
- **Lemma 3.17 with `Φ′ = ∅`, as sets.** A class over `Ex_B(Φ)` and its expansion
  class have the same entry (`rayInjectiveExecution_expansionClass`, by #188), and
  every correct saturated class over `Φ` for `A ∪ B` is an expansion class (#190),
  so `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same set of entries
  (`rayInjectiveExecutionEntries_expansion`), and so have `Ex_A(Ex_B(Φ))` and
  `Ex_{A∪B}(Φ)` (`rayInjectiveExecutionEntries_stages`).
- **Thm 3.18, as sets.** With H1′ in both directions, `A` against `B` and `B`
  against `A` (H1 gives both, being symmetric: `RawConstellation.Separated.symm`),
  and H2 for both `A` and `B`,
  `Ex_B(Ex_A(Φ))`, `Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have the same set of entries
  (`rayInjectiveExecutionEntries_confluence`): `B ∪ A` and `A ∪ B` are one
  selection.
- **In any presentation.** Equivalent presentations have the same entries
  (`rayInjectiveExecutionEntries_presentationEquiv`, in `ExecutionEntries`, by
  #166), so Thm 3.18 as sets holds however `Ex_A(Φ)` and `Ex_B(Φ)` are presented,
  with their occurrences reindexed, each star's rays reindexed and its variables
  renamed (`rayInjectiveExecutionEntries_confluence_of_presentationEquiv`).
- **Normalisation from one diagram.** A ray-injective, correct, saturated diagram
  over `Φ` for `A ∪ B` in the fragment with a vertex at every star of `Φ` makes
  `Φ` normalising for `B`, each star lying in its part for `B`
  (`RawConstellation.Normalising.of_contractionHypotheses`), and for `A`, with the
  selections swapped (`ContractionHypotheses.swap`,
  `RawConstellation.Normalising.of_contractionHypotheses_swap`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, with
`Φ′ = ∅`, in the fragment of #184 (objective `Φ`, disjoint selections closed
under `op`), with semantic separation (H1′, which separation, H1, implies) and
normalisation (H2), for `B` in Lemma 3.17 and for both in Thm 3.18. The equalities are of sets of α-classes of stars up to
reindexing, so they do not compare multiplicities. Without the fragment, Thm 3.18
fails by a mixed link, on rays with internal colours (#175) or with signed
selections not closed under `op` (#178); inside it, Lemma 3.17 with `Φ′ = ∅` and
Thm 3.18 fail without H1 (#180), and, by a hand example on #135, Lemma 3.17 fails
without H2. With multiplicities, as equivalent presentations, only the step of
Thm 3.18 is proved here: Lemma 3.17, and Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`,
fail with multiplicities even under these hypotheses (`MultiplicityCounterexample`,
#192). New mathematics: the sources state neither H1, H1′ nor H2, and their proofs
build a bijection of classes, where here the expansion is only shown to keep
entries and to be onto.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The step of Thm 3.18 -/

section Step

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **After executing for `B`, a link for `A ∪ B` is a link for `A`**, in the
fragment: between objective rays it is one for `A` or for `B`
(`ObjectiveRay.dual_union`), and `Ex_B(Φ)` has none for `B`
(`rayInjectiveExecutionRaw_no_dependencyEdge`). -/
theorem rayInjectiveExecutionRaw_sameLinks (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) :
    (rayInjectiveExecutionRaw hMGU Φ B).SameLinks (fun p f => A p f ∨ B p f) A := by
  intro i j r s
  refine ⟨fun h => ?_, Dual.mono fun _ _ => Or.inl⟩
  have hR : (rayInjectiveExecutionRaw hMGU Φ B).Objective :=
    rayInjectiveExecutionRaw_objective hMGU hobj
  rcases ObjectiveRay.dual_union hA hB (hR r) (hR s) h with h | h
  · exact h
  · exact (rayInjectiveExecutionRaw_no_dependencyEdge hMGU Φ B ⟨i, j, r, s, h⟩).elim

/-- **Executing `Ex_B(Φ)` for `A ∪ B` is executing it for `A`**, up to equivalence
of presentations, multiplicities included. -/
noncomputable def rayInjectiveExecutionRaw_after (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B)
        (fun p f => A p f ∨ B p f)).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B) A) :=
  rayInjectiveExecutionRaw_reselect hMGU (rayInjectiveExecutionRaw_sameLinks hMGU hobj hA hB)

end Step

/-! ## Lemma 3.17 with `Φ′ = ∅`, as sets -/

section Lemma

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **A class over `Ex_B(Φ)` and its expansion class have the same entry**, in the
fragment, under H1′ and H2 (`rayInjectiveExecution_expansion`). -/
theorem rayInjectiveExecution_expansionClass (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
      (fun p f => A p f ∨ B p f)) :
    rayInjectiveExecution hMGU (expansionClass hMGU hobj hA hB hdisj hren hnorm D) =
      rayInjectiveExecution hMGU D :=
  (rayInjectiveExecution_expansion hMGU D.onRaw D.onRaw_rayInjective D.onRaw_correct
      D.onRaw_saturated (expandedDiagram_saturated hMGU D.onRaw D.onRaw_rayInjective hobj hA hB
        hdisj hren hnorm D.onRaw_saturated)).symm.trans
    (congrArg (rayInjectiveExecution hMGU) (Subtype.ext (Subtype.ext D.onRaw_class)))

/-- **Lemma 3.17 with `Φ′ = ∅`, as sets**: in the fragment, under H1′ and H2 for
`B`, `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same set of entries, α-classes
of stars up to reindexing, without multiplicities. Expansion keeps entries, and
every class over `Φ` is an expansion class (`expansionClass_surjective`). -/
theorem rayInjectiveExecutionEntries_expansion (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φ B)
        (fun p f => A p f ∨ B p f) =
      rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) :=
  funext fun _ => propext
    ⟨fun ⟨D, hD⟩ => ⟨expansionClass hMGU hobj hA hB hdisj hren hnorm D,
        (rayInjectiveExecution_expansionClass hMGU hobj hA hB hdisj hren hnorm D).trans hD⟩,
      fun ⟨d, hd⟩ =>
        let ⟨D, hD⟩ := expansionClass_surjective hMGU hobj hA hB hdisj hren hnorm d
        ⟨D, (rayInjectiveExecution_expansionClass hMGU hobj hA hB hdisj hren hnorm D).symm.trans
          ((congrArg (rayInjectiveExecution hMGU) hD).trans hd)⟩⟩

/-- **So `Ex_A(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same set of entries**, by the
step of Thm 3.18. -/
theorem rayInjectiveExecutionEntries_stages (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φ B) A =
      rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) :=
  (rayInjectiveExecutionEntries_reselect hMGU
      (rayInjectiveExecutionRaw_sameLinks hMGU hobj hA hB)).symm.trans
    (rayInjectiveExecutionEntries_expansion hMGU hobj hA hB hdisj hren hnorm)

end Lemma

/-! ## Thm 3.18, as sets -/

section Confluence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Separation is symmetric.** -/
theorem RawConstellation.Separated.symm (h : Φ.Separated A B) : Φ.Separated B A :=
  fun r s x hB hA hr hs => h s r x hA hB hs hr

/-- **Thm 3.18, as sets**: in the fragment, under H1′ and H2 for both selections,
`Ex_B(Ex_A(Φ))`, `Ex_{A∪B}(Φ)` and `Ex_A(Ex_B(Φ))` have the same set of entries,
α-classes of stars up to reindexing, without multiplicities. -/
theorem rayInjectiveExecutionEntries_confluence (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hrenAB : Φ.RenamesSelected A B)
    (hrenBA : Φ.RenamesSelected B A) (hnormA : Φ.Normalising A) (hnormB : Φ.Normalising B) :
    rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φ A) B =
        rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) ∧
      rayInjectiveExecutionEntries hMGU (rayInjectiveExecutionRaw hMGU Φ B) A =
        rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) := by
  refine ⟨?_, rayInjectiveExecutionEntries_stages hMGU hobj hA hB hdisj hrenAB hnormB⟩
  have hswap : (fun p f => B p f ∨ A p f) = (fun p f => A p f ∨ B p f) :=
    funext fun _ => funext fun _ => propext or_comm
  rw [← hswap]
  exact rayInjectiveExecutionEntries_stages hMGU hobj hB hA (fun p f hb ha => hdisj p f ha hb)
    hrenBA hnormA

/-- **Thm 3.18, as sets, in any presentation of `Ex_A(Φ)` and `Ex_B(Φ)`**:
equivalent presentations have the same entries
(`rayInjectiveExecutionEntries_presentationEquiv`). -/
theorem rayInjectiveExecutionEntries_confluence_of_presentationEquiv
    {ΦA ΦB : RawConstellation σ} (eA : (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquiv ΦA)
    (eB : (rayInjectiveExecutionRaw hMGU Φ B).PresentationEquiv ΦB) (hobj : Φ.Objective)
    (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hrenAB : Φ.RenamesSelected A B) (hrenBA : Φ.RenamesSelected B A)
    (hnormA : Φ.Normalising A) (hnormB : Φ.Normalising B) :
    rayInjectiveExecutionEntries hMGU ΦA B =
        rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) ∧
      rayInjectiveExecutionEntries hMGU ΦB A =
        rayInjectiveExecutionEntries hMGU Φ (fun p f => A p f ∨ B p f) :=
  let h := rayInjectiveExecutionEntries_confluence hMGU hobj hA hB hdisj hrenAB hrenBA hnormA hnormB
  ⟨(rayInjectiveExecutionEntries_presentationEquiv hMGU eA).symm.trans h.1,
    (rayInjectiveExecutionEntries_presentationEquiv hMGU eB).symm.trans h.2⟩

end Confluence

/-! ## Normalisation from one diagram -/

section Normalisation

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **A diagram with a vertex at every star gives H2 for `B`**: in the fragment, if
a ray-injective, correct, saturated diagram over `Φ` for `A ∪ B` has a vertex at
every star of `Φ`, each star lies in that vertex's part for `B`, a correct
saturated class for `B` (`contractionClass`). -/
theorem RawConstellation.Normalising.of_contractionHypotheses
    {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)} (h : ContractionHypotheses δ)
    (hδ : ∀ o : Φ.Occurrence, ∃ v, δ.presentation.map.vertex v = o.val) :
    Φ.Normalising B := by
  intro o
  obtain ⟨v, hv⟩ := hδ o
  exact ⟨contractionClass h ((presentedDiagramOver δ).partOf B v), contractionPart δ _, rfl,
    (presentedDiagramOver δ).localVertex B v,
    (congrArg δ.presentation.map.vertex
      ((presentedDiagramOver δ).partVertex_localVertex v)).trans hv⟩

/-- **The hypotheses of the contraction, with the selections swapped**: the same
diagram, for `B ∪ A`. -/
theorem ContractionHypotheses.swap {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)}
    (h : ContractionHypotheses δ) :
    ContractionHypotheses (A := B) (B := A) (δ.reselect Φ.sameLinks_union_comm) where
  rayInjective := h.rayInjective
  correct := h.correct
  saturated := (RayInjectiveSaturated.reselect_iff Φ.sameLinks_union_comm
    ⟨sourceDiagramOf (presentedDiagramOver δ), h.rayInjective⟩).mpr h.saturated
  objective := h.objective
  opClosedA := h.opClosedB
  opClosedB := h.opClosedA
  disjoint := fun p f hb ha => h.disjoint p f ha hb

/-- **And H2 for `A`**, through the parts for `A`. -/
theorem RawConstellation.Normalising.of_contractionHypotheses_swap
    {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)} (h : ContractionHypotheses δ)
    (hδ : ∀ o : Φ.Occurrence, ∃ v, δ.presentation.map.vertex v = o.val) : Φ.Normalising A :=
  RawConstellation.Normalising.of_contractionHypotheses h.swap hδ

end Normalisation

end TranscendentalSyntax.SourceStellar
