import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.ExecutionEntries
import TranscendentalSyntax.PartialExecutionFragment
import TranscendentalSyntax.TermVariables

/-!
# Staged execution against the union

With one selection `S` throughout, executing `Ψ` first and then `Ψ′` beside the result need not
give what executing the union gives: `Ex(Ψ′ ⊎ Ex(Ψ))`, the **staged** side, and `Ex(Ψ′ ⊎ Ψ)`, the
**union**, can have different entries (#290's pair, `LocatedBehavioursExamples`; the stuck star,
`AssociativityWithoutSharingCounterexample`). Agent CMP's note on #58 (record 7523996610, §§0–1.2,
Theorem A1) gives three conditions under which they have the same entries. This module states the
conditions, and states in advance, as propositions, the results to be proved about them. A
**block** of a diagram over the union is a component of its edges between stars of `Ψ`.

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
- **The targets**, stated here and not proved yet. The setting is the note's: `Ψ` and `Ψ′`
  objective, `S` closed under `op`, and any `hMGU`. Each lift takes only the conditions its proof
  uses, as #58 record 7525354140 sets:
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

**Not claimed.** That contraction and expansion are inverse to each other on classes, which needs
rigidity (the note's A2), and so anything about multiplicities; that the conditions are necessary,
which the note's §1.6 shows they are not; anything about enriched execution.

**Choices.**
- (L1) and (Inst) quantify over every presentation of every class, as H1′ does, so they depend on
  no chosen presentation. Asking them at one presentation of each class would be equivalent, as
  `Dual` is invariant under renaming (`dual_rename_iff`); that is not proved here.
- (H2′) reads "lies in some class" as `RawConstellation.Normalising` does: by the label of a vertex
  of a representative.
- The targets keep the whole setting, even where a proof may not use all of it.

**`Classical.choice`.** The targets mention the execution, which chooses presentations and
representatives (`rayInjectiveExecution`, `rayInjectiveExecutionRaw`).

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

end TranscendentalSyntax.SourceStellar
