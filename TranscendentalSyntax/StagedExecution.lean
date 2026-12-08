import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.ExecutionEntries
import TranscendentalSyntax.PartialExecutionExpansion
import TranscendentalSyntax.PartialExecutionFragment
import TranscendentalSyntax.TermVariables

/-!
# Staged execution against the union

With one selection `S` throughout, executing `Ψ` first and then `Ψ′` beside the result need not
give what executing the union gives: `Ex(Ψ′ ⊎ Ex(Ψ))`, the **staged** side, and `Ex(Ψ′ ⊎ Ψ)`, the
**union**, can have different entries (#290's pair, `LocatedBehavioursExamples`; the stuck star,
`AssociativityWithoutSharingCounterexample`). Agent CMP's note on #58 (record 7523996610, §§0–1.2,
Theorem A1) gives three conditions under which they have the same entries. This module states the
conditions, states in advance, as propositions, the results to be proved about them, and proves
the note's Proposition 1.4 and that the lifts give Theorem A1. A **block** of a diagram over the
union is a component of its edges between stars of `Ψ`.

- **The conditions.** Rays are read as `IndexedRay`s, and links as `Dual`, which is symmetric
  (`Dual.symm`).
  - **(Sep)** (`RawConstellation.SeparatedFrom`): no ray of `Ψ` is dual to a ray of `Ψ` and to a
    ray of `Ψ′`. In the note's proof, it makes each block of a class over the union a class of `Ψ`.
  - **(L1)** (`RawConstellation.ExposedLinkable`): at a free port of a correct saturated class of
    `Ψ`, if the ray there, the port's *template*, is dual to a ray of `Ψ′`, so is the output there,
    its *exposed value*: the template under the class's principal solution. Template and output are
    those of H1′ (`RawConstellation.RenamesSelected`), at every presentation of every class; up to
    renaming, the exposed values are the rays of `Ex(Ψ)` (`rayInjectiveExecutionRaw`).
  - **(L2)** (`RawConstellation.PartnersSurvive`): a ray of `Ψ′` dual to no ray of `Ψ′` and to some
    ray of `Ψ` is dual to some ray of `Ex(Ψ)`.
  - The note's §1.4 also defines **(H2′)** (`RawConstellation.BoundaryNormalising`): every star of
    `Ψ` with a ray dual to a ray of `Ψ′` lies in some class of `Ψ`, as normalisation
    (`RawConstellation.Normalising`) asks of every star; and **(Inst)**
    (`RawConstellation.InstancesKeepLinks`): an exposed value is dual to every ray of `Ψ′` that its
    template is dual to.
- **The targets**, stated in advance. The setting is the note's: `Ψ` and `Ψ′` objective, `S`
  closed under `op`, and any `hMGU`. Each lift takes only the conditions its proof uses, as #58
  record 7525354140 sets:
  - **the contraction lift** (`StagedContractionLift`), under (Sep): every correct saturated class
    over `Ψ′ ⊎ Ψ` has one over `Ψ′ ⊎ Ex(Ψ)` with the same entry, by replacing each block with the
    star of `Ex(Ψ)` of its class;
  - **the expansion lift** (`StagedExpansionLift`), under (L1) and (L2): every correct saturated
    class over `Ψ′ ⊎ Ex(Ψ)` has one over `Ψ′ ⊎ Ψ` with the same entry, by replacing each star of
    `Ex(Ψ)` with its class;
  - **Theorem A1 on sets of entries** (`StagedEntriesAgree`), under all three: the staged side and
    the union have the same entries, in the form of `ExecutionAssocEntries`
    (`AssociativityWithoutSharingCounterexample`, `Calibration`), with no finiteness and no
    locatedness;
  - **the surjection** (`StagedExpansionSurjective`), under all three: some map from the classes
    over `Ψ′ ⊎ Ex(Ψ)` onto the classes over `Ψ′ ⊎ Ψ` keeps entries. The expansion on classes is to
    be that map, as every class over the union is the expansion of its contraction, up to
    isomorphism. A statement about that map itself needs its definition, which is data;
  - **the note's Proposition 1.4** (`StagedConditionsOfInstances`): (Sep), (H2′) and (Inst) give
    (L1) and (L2); and (Inst) holds when every ray of `Ψ` is ground (`GroundInstancesKeepLinks`).
- **Proved here.**
  - **Proposition 1.4** (`stagedConditionsOfInstances_holds`). (Inst) gives (L1) at once
    (`RawConstellation.InstancesKeepLinks.exposedLinkable`). For (L2)
    (`RawConstellation.SeparatedFrom.partnersSurvive`): a ray `r` of `Ψ` dual to a ray `s` of `Ψ′`
    has no partner in `Ψ`, by (Sep); by (H2′) its star lies in a class, whose presentation on `Ψ`
    (`RayInjectiveCorrectSaturatedDiagram.aligned`) has a vertex there, where no edge can use `r`;
    so its port is free, by (Inst) the output there is dual to `s`, and that output, renamed, is a
    ray of `Ex(Ψ)` (`execPort_value`, `dual_rename_iff`). Normalisation gives (H2′)
    (`RawConstellation.Normalising.boundaryNormalising`).
  - **(Inst) for ground rays** (`groundInstancesKeepLinks_holds`,
    `RawConstellation.instancesKeepLinks_of_ground`): a ground template is fixed by the principal
    solution, and the rays of any presentation of `Ψ` are renamings of its rays, so ground too
    (`Term.Ground.of_rename`).
  - **Theorem A1 from the lifts** (`stagedEntriesAgree_of_lifts`), and from the surjection
    (`stagedEntriesAgree_of_surjective`).

  The two lifts and the surjection are not proved here.

**Not claimed here.** That contraction and expansion are inverse to each other on classes, which
needs rigidity (the note's A2), and anything about multiplicities: `StagedExecutionClasses` and
`StagedExecutionCounts` prove them. That the conditions are necessary, which the note's §1.6
shows they are not; anything about enriched execution.

**Choices.**
- (L1) and (Inst) quantify over every presentation of every class, as H1′ does, so they depend on
  no chosen presentation. Asking them at one presentation of each class would be equivalent, as
  `Dual` is invariant under renaming (`dual_rename_iff`); that is not proved here.
- (H2′) reads "lies in some class" as `RawConstellation.Normalising` does: by the label of a vertex
  of a representative.
- The targets keep the whole setting, even where a proof may not use all of it.

**`Classical.choice`.** Every definition here except (Sep) depends on it, through the library's
notions it mentions: the classes and their presentations, and the execution, which chooses
presentations and representatives (`rayInjectiveExecution`, `rayInjectiveExecutionRaw`). So does
every theorem about them. The proofs of (L2) and of (Inst) for ground rays also choose, through the
class at an occurrence (`execClass`, `RayInjectiveCorrectSaturatedDiagram.aligned`) and the ray at
a free port (`DiagramOver.freeRay`). `Term.Ground.of_rename` uses no axiom.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's correctness
and saturation as maximality (`rayInjectiveSaturated_iff_freePort_not_linkable`), under `hMGU`. The
union is #174's `RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd
ones, and entries are α-classes of stars up to reindexing. The results are original, not a
source's claim (#58 record 7523996610): they bracket by stars with one selection, where ES2022
Lemma 3.17 brackets by colours.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## The conditions -/

section Conditions

variable {σ : Signature}

/-- **(Sep): `Ψ` is separated from `Ψ′`** for `S`: no ray of `Ψ` is dual to a ray of `Ψ` and to a
ray of `Ψ′`. A ray of `Ψ` finds its partners on one side only. -/
def RawConstellation.SeparatedFrom (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ {i j k : Nat} (r : IndexedRay Ψ i) (s : IndexedRay Ψ j) (t : IndexedRay Ψ' k),
    Dual S r.value s.value → ¬ Dual S r.value t.value

/-- **(L1): exposed values stay linkable to `Ψ′`**: at a free port of a correct saturated class of
`Ψ` for `S`, in any presentation, if the ray of the presentation there (the port's template) is
dual to a ray of `Ψ′`, then the output there (its exposed value) is dual to a ray of `Ψ′`. -/
def RawConstellation.ExposedLinkable (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) :
    Prop :=
  ∀ {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S} (P : d.Presentation)
    (p : {p : RayPort P.diagram.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex)),
    r.index.val = p.val.position →
    (∃ (k : Nat) (t : IndexedRay Ψ' k), Dual S r.value t.value) →
      ∃ (k : Nat) (t : IndexedRay Ψ' k),
        Dual S ((P.output p).toSource (ScopeCode.forFin _)) t.value

/-- **(L2): partners in `Ψ` survive its execution**: a ray of `Ψ′` that is dual to no ray of `Ψ′`
and to some ray of `Ψ` is dual to some ray of `Ex(Ψ)`, the execution of `Ψ` for `S`. -/
def RawConstellation.PartnersSurvive
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ {k : Nat} (s : IndexedRay Ψ' k),
    (∀ {k' : Nat} (t : IndexedRay Ψ' k'), ¬ Dual S s.value t.value) →
    (∃ (i : Nat) (r : IndexedRay Ψ i), Dual S s.value r.value) →
      ∃ (j : Nat) (r : IndexedRay (rayInjectiveExecutionRaw hMGU Ψ S) j),
        Dual S s.value r.value

/-- **(H2′): the boundary of `Ψ` normalises**: every star of `Ψ` with a ray dual to a ray of `Ψ′`
lies in a correct saturated class of `Ψ` for `S`, as the label of a vertex of a representative, as
in `RawConstellation.Normalising`. -/
def RawConstellation.BoundaryNormalising (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) :
    Prop :=
  ∀ {i : Nat} (r : IndexedRay Ψ i), (∃ (k : Nat) (t : IndexedRay Ψ' k), Dual S r.value t.value) →
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S,
      ∃ δ : DiagramOver (quotientOfRaw Ψ) S, sourceDiagramOf δ = d.val.val ∧
        ∃ v, δ.diagram.presentation.map.vertex v = i

/-- **(Inst): instances keep the links to `Ψ′`**: at a free port of a correct saturated class of `Ψ`
for `S`, in any presentation, the output there (the exposed value) is dual to every ray of `Ψ′`
that the ray of the presentation there (the template) is dual to. -/
def RawConstellation.InstancesKeepLinks (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) :
    Prop :=
  ∀ {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S} (P : d.Presentation)
    (p : {p : RayPort P.diagram.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex)),
    r.index.val = p.val.position → ∀ {k : Nat} (t : IndexedRay Ψ' k),
      Dual S r.value t.value → Dual S ((P.output p).toSource (ScopeCode.forFin _)) t.value

end Conditions

/-! ## Proposition 1.4: the conditions from instances -/

section Instances

variable {σ : Signature} {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A term whose renaming is ground is ground**: renaming keeps every variable occurrence. -/
theorem Term.Ground.of_rename {ρ : Nat → Nat} {t : Term σ} (h : Term.Ground (Term.rename ρ t)) :
    Term.Ground t :=
  Term.ground_iff_forall_not_hasVar.mpr fun x hx =>
    Term.ground_iff_forall_not_hasVar.mp h (ρ x) (hx.rename ρ)

/-- **(Inst) gives (L1)**: an exposed value that is dual to every ray of `Ψ′` its template is dual
to is dual to one as soon as its template is. -/
theorem RawConstellation.InstancesKeepLinks.exposedLinkable (h : Ψ.InstancesKeepLinks Ψ' S) :
    Ψ.ExposedLinkable Ψ' S :=
  fun P p r hr ⟨_, t, ht⟩ => ⟨_, t, h P p r hr t ht⟩

/-- **Normalisation (H2) gives (H2′)**: it asks of every star what (H2′) asks of the stars with a
ray dual to a ray of `Ψ′`. -/
theorem RawConstellation.Normalising.boundaryNormalising (h : Ψ.Normalising S) :
    Ψ.BoundaryNormalising Ψ' S :=
  fun r _ => h r.occurrence

/-- **(Sep), (H2′) and (Inst) give (L2)**, the note's Proposition 1.4. Let `s` be a ray of `Ψ′`
dual to no ray of `Ψ′` and to a ray `r` of `Ψ`. By (Sep), `r` is dual to no ray of `Ψ`. By (H2′),
the star of `r` lies in a class, whose presentation on `Ψ`
(`RayInjectiveCorrectSaturatedDiagram.aligned`) has a vertex there. No edge can use `r` at that
vertex, so its port is free, and by (Inst) the output there is dual to `s`. Renamed, that output
is a ray of `Ex(Ψ)` (`execPort_value`), and duality is invariant under renaming
(`dual_rename_iff`). -/
theorem RawConstellation.SeparatedFrom.partnersSurvive
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hsep : Ψ.SeparatedFrom Ψ' S) (hbd : Ψ.BoundaryNormalising Ψ' S)
    (hinst : Ψ.InstancesKeepLinks Ψ' S) : Ψ.PartnersSurvive hMGU Ψ' S := by
  intro k s _ hΨ
  obtain ⟨j, r, hsr⟩ := hΨ
  have hrs : Dual S r.value s.value := hsr.symm
  obtain ⟨d', δ', hδ', v', hv'⟩ := hbd r ⟨k, s, hrs⟩
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward d'
  have he : execClass hMGU o = d' := (rayInjectiveExecutionRaw_occurrences hMGU).rightInv d'
  let D := ((execClass hMGU o).aligned hMGU).diagram
  have hcls : sourceDiagramOf δ' = sourceDiagramOf D := by
    rw [hδ', ((execClass hMGU o).aligned hMGU).represents, he]
  obtain ⟨iso⟩ := Quotient.exact hcls
  let w := iso.vertex.forward v'
  have hw : D.diagram.presentation.map.vertex w = j := (iso.starLabel v').symm.trans hv'
  let r' : IndexedRay Ψ (D.diagram.presentation.map.vertex w) := r.castOcc hw.symm
  have hfree : FreePort D ⟨w, r.index.val⟩ := by
    refine ⟨portAvailable_of_ray D ⟨w, r.index.val⟩ r' rfl, ?_⟩
    rintro ⟨e, he | he⟩
    · have hsrc : (D.diagram.presentation.map.edge e).source =
          D.diagram.presentation.map.vertex w := by
        rw [D.diagram.presentation.map.preservesSource e]
        exact congrArg (fun p : RayPort D.graph =>
          D.diagram.presentation.map.vertex p.vertex) he
      have hval : (D.diagram.presentation.map.edge e).left.value = r.value :=
        IndexedRay.value_eq_of_position ((D.diagram.presentation.map.edge e).left.castOcc hsrc) r'
          (congrArg RayPort.position he)
      exact hsep (D.diagram.presentation.map.edge e).left (D.diagram.presentation.map.edge e).right
        s (D.diagram.presentation.map.edge e).dual
        ((congrArg (fun x => Dual S x s.value) hval).mpr hrs)
    · have htgt : (D.diagram.presentation.map.edge e).target =
          D.diagram.presentation.map.vertex w := by
        rw [D.diagram.presentation.map.preservesTarget e]
        exact congrArg (fun p : RayPort D.graph =>
          D.diagram.presentation.map.vertex p.vertex) he
      have hval : (D.diagram.presentation.map.edge e).right.value = r.value :=
        IndexedRay.value_eq_of_position ((D.diagram.presentation.map.edge e).right.castOcc htgt) r'
          (congrArg RayPort.position he)
      exact hsep (D.diagram.presentation.map.edge e).right (D.diagram.presentation.map.edge e).left
        s (D.diagram.presentation.map.edge e).dual.symm
        ((congrArg (fun x => Dual S x s.value) hval).mpr hrs)
  let q : {p // FreePort ((execClass hMGU o).aligned hMGU).diagram p} := ⟨⟨w, r.index.val⟩, hfree⟩
  have hex : Dual S ((((execClass hMGU o).aligned hMGU).output q).toSource (ScopeCode.forFin _))
      s.value :=
    hinst ((execClass hMGU o).aligned hMGU) q r' rfl s hrs
  have hval : Term.rename (execVariant hMGU o).permutation.forward
      (((rayInjectiveExecutionRaw hMGU Ψ S).starAt o).2 ((execPort hMGU o).backward q)) =
      (((execClass hMGU o).aligned hMGU).output q).toSource (ScopeCode.forFin _) := by
    rw [execPort_value hMGU o, (execPort hMGU o).rightInv q]
  have hs : Term.rename VariablePermutation.identity.forward s.value = s.value :=
    Term.rename_id s.value
  have h1 : Dual S (Term.rename (execVariant hMGU o).permutation.forward
      (((rayInjectiveExecutionRaw hMGU Ψ S).starAt o).2 ((execPort hMGU o).backward q)))
      (Term.rename VariablePermutation.identity.forward s.value) := by
    rw [hval, hs]
    exact hex
  have hd := (dual_rename_iff S _ s.value (execVariant hMGU o).permutation
    VariablePermutation.identity).mp h1
  exact ⟨o.val, (rayInjectiveExecutionRaw hMGU Ψ S).rayAt o ((execPort hMGU o).backward q),
    hd.symm⟩

/-- **(Inst) holds when every ray of `Ψ` is ground** (the note's §1.4): an output is its template
under the principal solution
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource_freeRay`), and a ground
template is fixed by it (`Term.subst_of_ground`). The template is a ray of the presentation's raw
constellation, a renaming of `Ψ` (`RawConstellation.PresentationEquiv.ray_value`), so it is ground
as well. -/
theorem RawConstellation.instancesKeepLinks_of_ground
    (hg : ∀ {i : Nat} (r : IndexedRay Ψ i), Term.Ground r.value) : Ψ.InstancesKeepLinks Ψ' S := by
  intro d P p r hr k t hrt
  obtain ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq P.diagram.identifies
  have hgr : Term.Ground r.value := by
    have h := hg (e.ray r)
    rw [e.ray_value] at h
    exact Term.Ground.of_rename h
  have hval : (P.diagram.freeRay p).value = r.value :=
    IndexedRay.value_eq_of_position _ _ ((P.diagram.freeRay_index p).trans hr.symm)
  rw [P.output_toSource_freeRay p, hval, Term.subst_of_ground hgr]
  exact hrt

end Instances

/-! ## The targets -/

/-- **The contraction lift** (target): with `Ψ` and `Ψ′` objective, `S` closed under `op` and
(Sep), every correct saturated class over `Ψ′ ⊎ Ψ` has a correct saturated class over
`Ψ′ ⊎ Ex(Ψ)` with the same entry. -/
def StagedContractionLift : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → OpClosed S → Ψ.SeparatedFrom Ψ' S →
    ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S,
      ∃ e : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S,
        rayInjectiveExecution hMGU e = rayInjectiveExecution hMGU d

/-- **The expansion lift** (target): with `Ψ` and `Ψ′` objective, `S` closed under `op`, (L1) and
(L2), every correct saturated class over `Ψ′ ⊎ Ex(Ψ)` has a correct saturated class over
`Ψ′ ⊎ Ψ` with the same entry. -/
def StagedExpansionLift : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → OpClosed S → Ψ.ExposedLinkable Ψ' S →
    Ψ.PartnersSurvive hMGU Ψ' S →
    ∀ e : RayInjectiveCorrectSaturatedDiagram
        (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S,
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S,
        rayInjectiveExecution hMGU d = rayInjectiveExecution hMGU e

/-- **Theorem A1 of CMP's note, on sets of entries** (target): with `Ψ` and `Ψ′` objective, `S`
closed under `op`, (Sep), (L1) and (L2), `Ex(Ψ′ ⊎ Ex(Ψ))` and `Ex(Ψ′ ⊎ Ψ)` have the same entries.
-/
def StagedEntriesAgree : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → OpClosed S → Ψ.SeparatedFrom Ψ' S →
    Ψ.ExposedLinkable Ψ' S → Ψ.PartnersSurvive hMGU Ψ' S →
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S =
        rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S

/-- **The surjection** (target): with `Ψ` and `Ψ′` objective, `S` closed under `op`, (Sep), (L1)
and (L2), some map from the correct saturated classes over `Ψ′ ⊎ Ex(Ψ)` onto those over `Ψ′ ⊎ Ψ`
keeps entries. The expansion on classes is to be that map. -/
def StagedExpansionSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → OpClosed S → Ψ.SeparatedFrom Ψ' S →
    Ψ.ExposedLinkable Ψ' S → Ψ.PartnersSurvive hMGU Ψ' S →
    ∃ f : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S →
        RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S,
      (∀ e, rayInjectiveExecution hMGU (f e) = rayInjectiveExecution hMGU e) ∧
        Function.Surjective f

/-- **Proposition 1.4 of CMP's note** (target): (Sep), (H2′) and (Inst) give (L1) and (L2). -/
def StagedConditionsOfInstances : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.SeparatedFrom Ψ' S → Ψ.BoundaryNormalising Ψ' S → Ψ.InstancesKeepLinks Ψ' S →
      Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S

/-- **(Inst) for ground rays** (target, the note's §1.4): when every ray of `Ψ` is ground, every
exposed value is its template, so (Inst) holds. -/
def GroundInstancesKeepLinks : Prop :=
  ∀ {σ : Signature} {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    (∀ {i : Nat} (r : IndexedRay Ψ i), Term.Ground r.value) → Ψ.InstancesKeepLinks Ψ' S

/-! ## What the targets give -/

/-- **Proposition 1.4 holds** (`RawConstellation.InstancesKeepLinks.exposedLinkable`,
`RawConstellation.SeparatedFrom.partnersSurvive`). -/
theorem stagedConditionsOfInstances_holds : StagedConditionsOfInstances := by
  intro σ hMGU Ψ Ψ' S hsep hbd hinst
  exact ⟨hinst.exposedLinkable, hsep.partnersSurvive hMGU hbd hinst⟩

/-- **(Inst) holds for ground rays** (`RawConstellation.instancesKeepLinks_of_ground`). -/
theorem groundInstancesKeepLinks_holds : GroundInstancesKeepLinks := by
  intro σ Ψ Ψ' S hg
  exact RawConstellation.instancesKeepLinks_of_ground hg

/-- **The two lifts give Theorem A1 on sets of entries**: an entry of the staged side is that of a
class over `Ψ′ ⊎ Ex(Ψ)`, which the expansion lift matches with a class over the union, and the
contraction lift matches the other way. -/
theorem stagedEntriesAgree_of_lifts (hc : StagedContractionLift) (he : StagedExpansionLift) :
    StagedEntriesAgree := by
  intro σ hMGU Ψ Ψ' S hΨ hΨ' hS hsep hL1 hL2
  funext s
  apply propext
  constructor
  · rintro ⟨e, rfl⟩
    exact he hMGU hΨ hΨ' hS hL1 hL2 e
  · rintro ⟨d, rfl⟩
    exact hc hMGU hΨ hΨ' hS hsep d

/-- **So does the surjection**: a map onto the classes over the union that keeps entries matches
entries both ways. -/
theorem stagedEntriesAgree_of_surjective (h : StagedExpansionSurjective) : StagedEntriesAgree := by
  intro σ hMGU Ψ Ψ' S hΨ hΨ' hS hsep hL1 hL2
  obtain ⟨f, hf, hsurj⟩ := h hMGU hΨ hΨ' hS hsep hL1 hL2
  funext s
  apply propext
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨f e, hf e⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨e, rfl⟩ := hsurj d
    exact ⟨e, (hf e).symm⟩

end TranscendentalSyntax.SourceStellar
