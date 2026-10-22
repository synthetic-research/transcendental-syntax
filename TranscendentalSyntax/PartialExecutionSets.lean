import TranscendentalSyntax.PartialExecutionEntries
import TranscendentalSyntax.PartialExecutionRoundTrip

/-!
# Partial execution and confluence, as sets of entries

ES2022 Def 2.27 writes the execution as a set, `{⇓δ | δ ∈ CSatDiags_A(Φ)}`; the
library's is a family indexed by the correct saturated classes, which keeps
multiplicities (thesis §52.3). This module proves ES2022 Lemma 3.17 with `Φ′ = ∅`
and Thm 3.18, thesis Lemma 64.9 and Thm 64.10, read on the sets of entries
(`rayInjectiveExecutionEntries`; by `rayInjectiveExecutionEntries_iff`, the stars
of the execution as a constellation, up to α and reindexing), in the fragment of
#184 under H1′ (semantic separation, which H1 implies) and H2 (#135, gate 5):
- **Selections with the same links.** Two selections that select the same links
  on a constellation (`RawConstellation.SameLinks`, a property of the
  constellation by `RawConstellation.SameLinks.of_quotient_eq`) have the same
  diagrams, with only the duality proofs changed (`PresentedDiagram.reselect`,
  `DiagramOver.reselect`). Isomorphisms, ray-injectivity and correctness do not
  mention those proofs, and a port is linkable for one selection exactly when it
  is for the other (`DiagramOver.linkable_reselect_iff`), so saturation, by #185's
  criterion, is the same (`RayInjectiveSaturated.reselect_iff`). The correct
  saturated classes correspond
  (`RayInjectiveCorrectSaturatedDiagram.reselectBijection`), a presentation of a
  class, with its principal solution, is one of the corresponding class
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.reselect`), and so
  corresponding classes have the same entry (`rayInjectiveExecution_reselect`).
  The executions are equivalent presentations
  (`rayInjectiveExecutionRaw_reselect`).
- **The step of Thm 3.18.** In the fragment, `A ∪ B` and `A` give the same links
  on `Ex_B(Φ)` (`rayInjectiveExecutionRaw_sameLinks`): `Ex_B(Φ)` is objective
  (`rayInjectiveExecutionRaw_objective`), so a link for `A ∪ B` is one for `A` or
  for `B` (`ObjectiveRay.dual_union`), and it has none for `B`
  (`rayInjectiveExecutionRaw_no_dependencyEdge`). So `Ex_{A∪B}(Ex_B(Φ))` and
  `Ex_A(Ex_B(Φ))` are equivalent presentations, multiplicities included
  (`rayInjectiveExecutionRaw_after`), without disjointness, H1, H1′ or H2.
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
  (`rayInjectiveExecutionEntries_presentationEquiv`, by #166), so Thm 3.18 as sets
  holds however `Ex_A(Φ)` and `Ex_B(Φ)` are presented, with their occurrences
  reindexed, each star's rays reindexed and its variables renamed
  (`rayInjectiveExecutionEntries_confluence_of_presentationEquiv`).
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

/-! ## Selections with the same links -/

section Reselect

variable {R : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- Two selections **give the same links** on a raw constellation: the same pairs
of its rays are dual for both. -/
def RawConstellation.SameLinks (R : RawConstellation σ) (S S' : Bool → Nat → Prop) : Prop :=
  ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j),
    Dual S r.value s.value ↔ Dual S' r.value s.value

theorem RawConstellation.SameLinks.symm (h : R.SameLinks S S') : R.SameLinks S' S :=
  fun r s => (h r s).symm

/-- **Giving the same links is a property of the constellation**: the stars of
another presentation only rename their variables (`dual_rename_iff`). -/
theorem RawConstellation.SameLinks.of_quotient_eq {R' : RawConstellation σ}
    (h : R.SameLinks S S') (hq : quotientOfRaw R = quotientOfRaw R') : R'.SameLinks S S' := by
  obtain ⟨ρ, rfl⟩ := (quotientOfRaw_eq_iff_renaming R R').mp hq
  intro i j r s
  exact (dual_rename_iff S _ _ (ρ i).symm (ρ j).symm).symm.trans
    ((h (r.unrename R ρ) (s.unrename R ρ)).trans (dual_rename_iff S' _ _ (ρ i).symm (ρ j).symm))

/-- A link for one selection, for another giving the same links. -/
def DependencyEdge.reselect (h : R.SameLinks S S') (d : DependencyEdge R S) :
    DependencyEdge R S' where
  source := d.source
  target := d.target
  left := d.left
  right := d.right
  dual := (h d.left d.right).mp d.dual

/-- The same diagram, for a selection giving the same links. -/
def PresentedDiagram.reselect (h : R.SameLinks S S') (δ : PresentedDiagram R S) :
    PresentedDiagram R S' where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := δ.presentation.map.vertex
          vertexDefined := δ.presentation.map.vertexDefined
          edge := fun e => (δ.presentation.map.edge e).reselect h
          preservesSource := δ.presentation.map.preservesSource
          preservesTarget := δ.presentation.map.preservesTarget } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

/-- The same diagram over the constellation, for a selection giving the same links
on it. -/
def DiagramOver.reselect (h : R.SameLinks S S') (δ : DiagramOver (quotientOfRaw R) S) :
    DiagramOver (quotientOfRaw R) S' where
  raw := δ.raw
  identifies := δ.identifies
  diagram := δ.diagram.reselect (h.of_quotient_eq δ.identifies.symm)

/-- **An isomorphism is one of the diagrams for the other selection**: it does not
mention the duality proofs. -/
def DiagramOverIsomorphism.reselect (h : R.SameLinks S S')
    {δ ε : DiagramOver (quotientOfRaw R) S} (iso : DiagramOverIsomorphism δ ε) :
    DiagramOverIsomorphism (δ.reselect h) (ε.reselect h) where
  vertex := iso.vertex
  edge := iso.edge
  starLabel := iso.starLabel
  rayLink := iso.rayLink

/-- The class, for a selection giving the same links. -/
def SourceDiagram.reselect (h : R.SameLinks S S') (d : SourceDiagram (quotientOfRaw R) S) :
    SourceDiagram (quotientOfRaw R) S' :=
  Quotient.liftOn d (fun δ => sourceDiagramOf (δ.reselect h)) fun _ _ ⟨iso⟩ =>
    sourceDiagram_eq_of_iso (iso.reselect h)

/-- Selecting back gives the class back. -/
theorem SourceDiagram.reselect_reselect (h : R.SameLinks S S')
    (d : SourceDiagram (quotientOfRaw R) S) : (d.reselect h).reselect h.symm = d := by
  induction d using Quotient.inductionOn with
  | _ δ => rfl

theorem SourceDiagram.rayInjective_reselect_iff (h : R.SameLinks S S')
    (d : SourceDiagram (quotientOfRaw R) S) : (d.reselect h).rayInjective ↔ d.rayInjective := by
  induction d using Quotient.inductionOn with
  | _ δ => exact Iff.rfl

theorem SourceDiagram.correct2022_reselect_iff (h : R.SameLinks S S')
    (d : SourceDiagram (quotientOfRaw R) S) : (d.reselect h).correct2022 ↔ d.correct2022 := by
  induction d using Quotient.inductionOn with
  | _ δ => exact Iff.rfl

/-- **A port is linkable for one selection exactly when it is for the other**: a
link of the raw constellation for one is one for the other. -/
theorem DiagramOver.linkable_reselect_iff (h : R.SameLinks S S')
    (δ : DiagramOver (quotientOfRaw R) S) (p : RayPort δ.diagram.presentation.graph) :
    (δ.reselect h).Linkable p ↔ δ.Linkable p :=
  have h' : δ.raw.SameLinks S S' := h.of_quotient_eq δ.identifies.symm
  ⟨fun ⟨out, d, hd, hk⟩ => ⟨out, d.reselect h'.symm, hd, hk⟩,
    fun ⟨out, d, hd, hk⟩ => ⟨out, d.reselect h', hd, hk⟩⟩

/-- A ray-injective class, for a selection giving the same links. -/
def RayInjectiveDiagram.reselect (h : R.SameLinks S S')
    (d : RayInjectiveDiagram (quotientOfRaw R) S) : RayInjectiveDiagram (quotientOfRaw R) S' :=
  ⟨d.val.reselect h, (d.val.rayInjective_reselect_iff h).mpr d.property⟩

/-- **Saturation is the same for both selections**: it is the absence of a
linkable port that no edge uses (`rayInjectiveSaturated_iff_not_linkable`). -/
theorem RayInjectiveSaturated.reselect_iff (h : R.SameLinks S S')
    (d : RayInjectiveDiagram (quotientOfRaw R) S) :
    RayInjectiveSaturated (d.reselect h) ↔ RayInjectiveSaturated d := by
  obtain ⟨d, hi⟩ := d
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact (rayInjectiveSaturated_iff_not_linkable (δ.reselect h) hi).trans
        ((forall_congr' fun p => imp_congr_right fun _ =>
          not_congr (δ.linkable_reselect_iff h p)).trans
          (rayInjectiveSaturated_iff_not_linkable δ hi).symm)

/-- A **correct saturated class**, for a selection giving the same links. -/
def RayInjectiveCorrectSaturatedDiagram.reselect (h : R.SameLinks S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S' :=
  ⟨d.val.reselect h, (RayInjectiveSaturated.reselect_iff h d.val).mpr d.property.1,
    (d.val.val.correct2022_reselect_iff h).mpr d.property.2⟩

/-- **The correct saturated classes for the two selections correspond one to
one.** -/
def RayInjectiveCorrectSaturatedDiagram.reselectBijection (h : R.SameLinks S S') :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S') where
  forward := RayInjectiveCorrectSaturatedDiagram.reselect h
  backward := RayInjectiveCorrectSaturatedDiagram.reselect h.symm
  leftInv d := Subtype.ext (Subtype.ext (d.val.val.reselect_reselect h))
  rightInv d := Subtype.ext (Subtype.ext (d.val.val.reselect_reselect h.symm))

/-- A **presentation, for the other selection**: the representative, with the same
principal solution, since the equations do not mention the duality proofs. -/
def RayInjectiveCorrectSaturatedDiagram.Presentation.reselect (h : R.SameLinks S S')
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} (P : d.Presentation) :
    (d.reselect h).Presentation where
  diagram := P.diagram.reselect h
  represents := congrArg (SourceDiagram.reselect h) P.represents
  solution := ⟨P.solution.substitution, P.solution.solves, P.solution.principal⟩

/-- Its output star is the original's: the free ports, free rays and principal
solution are the same. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar_reselect
    (h : R.SameLinks S S') {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    (P : d.Presentation) : (P.reselect h).outputStar = P.outputStar :=
  rfl

/-- **Corresponding classes have the same entry.** -/
theorem rayInjectiveExecution_reselect
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (h : R.SameLinks S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU (d.reselect h) = rayInjectiveExecution hMGU d :=
  (rayInjectiveExecution_eq hMGU ((d.chosenPresentation hMGU).reselect h)).trans
    ((d.chosenPresentation hMGU).outputStar_reselect h)

/-- **Selections giving the same links give equivalent executions**, multiplicities
included: corresponding classes, with equal entries (`RawConstellation.ofFamilyEquiv`). -/
noncomputable def rayInjectiveExecutionRaw_reselect
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (h : R.SameLinks S S') :
    (rayInjectiveExecutionRaw hMGU R S).PresentationEquiv (rayInjectiveExecutionRaw hMGU R S') :=
  RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.reselectBijection h)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_reselect hMGU h d).symm.trans (UnorderedAlphaStar.rep_spec _).symm))

end Reselect

/-! ## Entries -/

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- The **entries of the execution, as a set** (ES2022 Def 2.27's
`{⇓δ | δ ∈ CSatDiags_A(Φ)}`): the stars, up to α and reindexing, that are the entry
of a correct saturated class. -/
def rayInjectiveExecutionEntries (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (s : UnorderedAlphaStar σ) : Prop :=
  ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A, rayInjectiveExecution hMGU d = s

/-- **They are the stars of the execution as a constellation**, up to α and
reindexing. -/
theorem rayInjectiveExecutionEntries_iff {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU Φ A s ↔
      ∃ o : (rayInjectiveExecutionRaw hMGU Φ A).Occurrence,
        (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ A).starAt o) :
          UnorderedAlphaStar σ) = s :=
  ⟨fun ⟨d, hd⟩ => ⟨(rayInjectiveExecutionRaw_occurrences hMGU).backward d,
      (rayInjectiveExecutionRaw_starAt hMGU _).trans
        ((congrArg (rayInjectiveExecution hMGU)
          ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv d)).trans hd)⟩,
    fun ⟨o, ho⟩ => ⟨_, (rayInjectiveExecutionRaw_starAt hMGU o).symm.trans ho⟩⟩

/-- **Selections giving the same links give the same entries.** -/
theorem rayInjectiveExecutionEntries_reselect {R : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.SameLinks S S') :
    rayInjectiveExecutionEntries hMGU R S = rayInjectiveExecutionEntries hMGU R S' :=
  funext fun _ => propext
    ⟨fun ⟨d, hd⟩ => ⟨d.reselect h, (rayInjectiveExecution_reselect hMGU h d).trans hd⟩,
      fun ⟨d, hd⟩ =>
        ⟨d.reselect h.symm, (rayInjectiveExecution_reselect hMGU h.symm d).trans hd⟩⟩

/-- **Equivalent presentations have the same entries**: corresponding classes have
equal entries (`rayInjectiveExecution_transport`). -/
theorem rayInjectiveExecutionEntries_presentationEquiv {R R' : RawConstellation σ}
    {S : Bool → Nat → Prop} (e : R.PresentationEquiv R') :
    rayInjectiveExecutionEntries hMGU R S = rayInjectiveExecutionEntries hMGU R' S :=
  funext fun _ => propext
    ⟨fun ⟨d, hd⟩ => ⟨d.transport e, (rayInjectiveExecution_transport hMGU e d).trans hd⟩,
      fun ⟨d, hd⟩ =>
        ⟨d.transport e.symm, (rayInjectiveExecution_transport hMGU e.symm d).trans hd⟩⟩

end Entries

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

/-- `A ∪ B` and `B ∪ A` give the same links. -/
theorem RawConstellation.sameLinks_union_comm (Φ : RawConstellation σ) :
    Φ.SameLinks (fun p f => A p f ∨ B p f) (fun p f => B p f ∨ A p f) :=
  fun _ _ => ⟨Dual.mono fun _ _ => Or.symm, Dual.mono fun _ _ => Or.symm⟩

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
