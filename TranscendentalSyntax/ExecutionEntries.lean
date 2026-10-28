import TranscendentalSyntax.ExecutionConstellation

/-!
# The execution's entries, and selections with the same links

ES2022 Def 2.27 writes the execution as a set, `{⇓δ | δ ∈ CSatDiags_A(Φ)}`; the
library's (`rayInjectiveExecution`) is a family indexed by the correct saturated
classes, which keeps multiplicities (thesis §52.3). This module shows that the
execution depends only on which rays a selection links, and reads it as a set.
It needs only the execution as a constellation (`ExecutionConstellation`);
`PartialExecutionSets` builds partial execution on it.
- **Selections with the same links.** Two selections that select the same links
  on a constellation (`RawConstellation.SameLinks`, a property of the
  constellation by `RawConstellation.SameLinks.of_quotient_eq`) have the same
  diagrams, with only the duality proofs changed (`PresentedDiagram.reselect`,
  `DiagramOver.reselect`). Isomorphisms, ray-injectivity and correctness do not
  mention those proofs, and a port is linkable for one selection exactly when it
  is for the other (`DiagramOver.linkable_reselect_iff`), so saturation, by
  #185's criterion, is the same (`RayInjectiveSaturated.reselect_iff`). The
  correct saturated classes correspond
  (`RayInjectiveCorrectSaturatedDiagram.reselectBijection`), a presentation of a
  class, with its principal solution, is one of the corresponding class
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.reselect`), and so
  corresponding classes have the same entry (`rayInjectiveExecution_reselect`).
  The executions are equivalent presentations, multiplicities included
  (`rayInjectiveExecutionRaw_reselect`).
- **Entries.** The entries of the execution, as a set
  (`rayInjectiveExecutionEntries`), are the stars, up to α and reindexing, that
  are the entry of a correct saturated class. They are the stars of the
  execution as a constellation (`rayInjectiveExecutionEntries_iff`). Selections
  with the same links give the same entries
  (`rayInjectiveExecutionEntries_reselect`), and so do equivalent presentations
  (`rayInjectiveExecutionEntries_presentationEquiv`, by #166).

Scope: the ray-injective reconstruction of ES2022's execution (`Execution`), under
`hMGU`. The entries are sets of α-classes of stars up to reindexing, so they do
not compare multiplicities.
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

/-- `A ∪ B` and `B ∪ A` give the same links. -/
theorem RawConstellation.sameLinks_union_comm {A B : Bool → Nat → Prop}
    (Φ : RawConstellation σ) :
    Φ.SameLinks (fun p f => A p f ∨ B p f) (fun p f => B p f ∨ A p f) :=
  fun _ _ => ⟨Dual.mono fun _ _ => Or.symm, Dual.mono fun _ _ => Or.symm⟩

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

end TranscendentalSyntax.SourceStellar
