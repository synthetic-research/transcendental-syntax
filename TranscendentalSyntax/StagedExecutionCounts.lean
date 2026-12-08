import TranscendentalSyntax.StagedExecutionClasses

/-!
# Staged execution: the contraction on classes and the counts per entry

`StagedExecutionClasses` proves the paper's Theorem `thm:surjection` on classes: the expansion on
classes (`stagedExpansionClass`) keeps entries, is onto under objectivity, (Sep), (L1) and (L2), and
is one-to-one under (L1), (L2) and (Rig). This module adds the contraction on classes and the
counts of classes per entry: the paper's Proposition `prop:split`(1), the count of its Proposition
`prop:split`(2), and its Corollary `cor:surjection`(2) and (3), with contraction and expansion
inverse on classes. Each target is stated in advance, as a proposition, and proved below.
- **The contraction on classes** (`stagedContractionClass`), with `Ψ` and `Ψ′` objective and
  (Sep): the class of the contraction (`StagedContraction.contractionClass`) of the class's
  presentation on the raw `Ψ′ ⊎ Ψ` (`RayInjectiveCorrectSaturatedDiagram.onRaw`), which satisfies
  the contraction's hypotheses (`RayInjectiveCorrectSaturatedDiagram.onRaw_stagedHypotheses`). It
  keeps entries (`rayInjectiveExecution_stagedContractionClass`).
- **It is injective** (`StagedContractionClassInjective`, `stagedContractionClass_injective`,
  `stagedContractionClassInjective_holds`), the paper's `prop:split`(1), with no (L1) or (L2). Two
  presentations with isomorphic contractions are isomorphic
  (`StagedContraction.isoOfContractions`): the contractions' staged expansions are isomorphic
  (`stagedExpansionIsomorphism`, with no hypothesis), and each is isomorphic to the presentation it
  contracts (`StagedContraction.expansionContractionIsomorphism`).
- **Inverse on classes.** With (L1) and (L2) as well, expanding the contraction of a class gives
  it back (`StagedExpansionAfterContraction`, `stagedExpansionClass_stagedContractionClass`,
  `stagedExpansionAfterContraction_holds`), by the round trip
  (`StagedContraction.stagedExpansionClass_contractionClass`). With (Rig) as well, contracting the
  expansion of a class gives it back (`StagedContractionAfterExpansion`,
  `stagedContractionClass_stagedExpansionClass`, `stagedContractionAfterExpansion_holds`), as the
  expansion on classes is then injective (`stagedExpansionClass_injective`). So under all five
  conditions, contraction and expansion are inverse bijections on classes, and every presentation
  that satisfies the contraction's hypotheses contracts to the contraction of the class it
  presents (`StagedContraction.contractionClass_eq_stagedContractionClass`).
- **The counts per entry.** For an entry `e`, `U_e` and `S_e` are the classes over `Ψ′ ⊎ Ψ` and
  over `Ψ′ ⊎ Ex(Ψ)` whose entry is `e` (`UnionClassesWithEntry`, `StagedClassesWithEntry`). Both
  maps keep entries, so they restrict to `stagedContractionWithEntry : U_e → S_e` and
  `stagedExpansionWithEntry : S_e → U_e`.
  - With `Ψ` and `Ψ′` objective and (Sep), the contraction restricts to an injection `U_e → S_e`
    (`StagedContractionInjectivePerEntry`, `stagedContractionWithEntry_injective`,
    `stagedContractionInjectivePerEntry_holds`): the paper's `|U_e| ≤ |S_e|` (`prop:split`(1)),
    and its Corollary `cor:surjection`(2), which assumes more.
  - With (L1) and (L2) as well, the expansion restricts to a surjection `S_e → U_e`
    (`StagedExpansionSurjectivePerEntry`, `stagedExpansionWithEntry_surjective`,
    `stagedExpansionSurjectivePerEntry_holds`): Corollary `cor:surjection`(2) by the paper's own
    route, with the contraction as the section where the paper takes the first preimage in an
    enumeration.
  - With (L1), (L2) and (Rig), the expansion restricts to an injection `S_e → U_e`
    (`StagedExpansionInjectivePerEntry`, `stagedExpansionWithEntry_injective`,
    `stagedExpansionInjectivePerEntry_holds`): the paper's `|S_e| ≤ |U_e|` (`prop:split`(2)).
  - With all five, it restricts to a bijection `S_e → U_e` (`StagedExpansionBijectivePerEntry`,
    `stagedExpansionWithEntry_bijective`, `stagedExpansionBijectivePerEntry_holds`): Corollary
    `cor:surjection`(3).

**Hypotheses used.** Each lemma takes only the hypotheses it uses.
- Objectivity of `Ψ` and `Ψ′` and (Sep) are used for the contraction on classes to be defined:
  objectivity only as that of `Ψ′ ⊎ Ψ` (`RawConstellation.Objective.disjointUnion`), for the
  duality of the contraction's edges, and (Sep) for the saturation of its blocks
  (`StagedExecutionContraction`). The paper's `prop:split`(1) names (Sep) only, and
  `cor:surjection` names (Sep), (L1) and (L2): objectivity is in the note's setting, which
  `StagedExecution`'s targets carry, and not in these statements.
- (L1) and (L2) are used only for the expansion on classes to be defined, and (Rig) only through
  its injectivity (`stagedExpansionClass_injective`).
- So the injectivity of the contraction on classes and the injection `U_e → S_e` use objectivity
  and (Sep) alone, and the injection `S_e → U_e` uses (L1), (L2) and (Rig) alone.
- `OpClosed S`, which `StagedExecution`'s targets carry, is used nowhere.

**Not claimed.**
- The fibre criterion of `prop:split`(2): the fibre of the expansion over the class of `exp(ε)`
  as the classes of the reattachments of `ε`, its finiteness, and injectivity at `ε` exactly under
  (Rig′) at `ε`. It needs the reattachments as diagrams, with their correctness and saturation,
  and an isomorphism of each one's expansion with that of `ε`.
- `prop:split`(3) and Corollary `cor:inclusions`; the finite case (`prop:rig-finite`,
  `cor:finite`).
- Inequalities of cardinals: the library has no cardinals, so the counts are injections,
  surjections and bijections between the classes with one entry.
- That, without (Rig), the contraction of a class is independent of its chosen presentation.

**Choices.**
- The contraction on classes contracts the class's presentation on the raw `Ψ′ ⊎ Ψ` (`onRaw`),
  as the expansion on classes expands a staged class's, and as `stagedExpansionClass_surjective`
  takes the preimage: the paper's "choosing one contraction of each union class". The contraction
  also chooses an isomorphism for each block (`StagedContraction.blockIso`). Under (L1), (L2) and
  (Rig), every presentation and choice gives the same class
  (`StagedContraction.contractionClass_eq_stagedContractionClass`).
- Objectivity is taken of `Ψ` and of `Ψ′`, as `StagedExpansionClassSurjective` takes it, so that
  the contraction on classes is the preimage that `stagedExpansionClass_surjective` gives.
- The counts are stated with the restrictions of the two maps to the classes with one entry, not
  as bare existentials. A bijection is an injection and a surjection, as in
  `StagedExpansionBijective`. The composites are stated as equal to `id`, with pointwise lemmas.

**`Classical.choice`.** Every declaration depends on it, through the library's notions it
mentions: the classes and their presentations on the raw constellation (`onRaw`), the execution,
the contraction with its blocks' chosen isomorphisms (`StagedContraction.blockIso`), and the
expansion. The module makes no choice of its own: the section of the surjection is the
contraction, not a chosen preimage.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd ones, and
entries are α-classes of stars up to reindexing (`UnorderedAlphaStar`). The results are original,
not a source's claim (#58 record 7523996610), with the counts as #58 records 7524947836 and
7527128604 check them.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## The contraction on classes -/

section ContractionClass

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A class's presentation on the raw `Ψ′ ⊎ Ψ` satisfies the hypotheses of the staged
contraction** (`StagedHypotheses`) under (Sep): it is ray-injective, correct and saturated, as the
class is. -/
theorem RayInjectiveCorrectSaturatedDiagram.onRaw_stagedHypotheses (hsep : Ψ.SeparatedFrom Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :
    StagedHypotheses d.onRaw :=
  ⟨d.onRaw_rayInjective, d.onRaw_correct, d.onRaw_saturated, hsep⟩

/-- **The contraction on classes**, with `Ψ` and `Ψ′` objective and (Sep): the class over
`Ψ′ ⊎ Ex(Ψ)` of the contraction (`StagedContraction.contractionClass`) of the class's presentation
on the raw `Ψ′ ⊎ Ψ` (`RayInjectiveCorrectSaturatedDiagram.onRaw`). It is the preimage that
`stagedExpansionClass_surjective` gives, and the paper's "one contraction of each union class"
(`prop:split`(1)). -/
noncomputable def stagedContractionClass (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :
    RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S :=
  StagedContraction.contractionClass hMGU (d.onRaw_stagedHypotheses hsep) (hΨ'.disjointUnion hΨ)

/-- **The contraction on classes keeps entries**
(`StagedContraction.rayInjectiveExecution_contraction`). -/
theorem rayInjectiveExecution_stagedContractionClass (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :
    rayInjectiveExecution hMGU (stagedContractionClass hMGU hΨ hΨ' hsep d) =
      rayInjectiveExecution hMGU d :=
  StagedContraction.rayInjectiveExecution_contraction hMGU (d.onRaw_stagedHypotheses hsep)
    (hΨ'.disjointUnion hΨ) d d.onRaw_class

end ContractionClass

/-! ## The classes with one entry -/

section WithEntry

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The union classes with entry `e`**, the paper's `U_e`: the correct saturated classes over
`Ψ′ ⊎ Ψ` whose entry in `rayInjectiveExecution` is `e`. -/
abbrev UnionClassesWithEntry (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop)
    (e : UnorderedAlphaStar σ) :=
  {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S //
    rayInjectiveExecution hMGU d = e}

/-- **The staged classes with entry `e`**, the paper's `S_e`: the correct saturated classes over
`Ψ′ ⊎ Ex(Ψ)` whose entry in `rayInjectiveExecution` is `e`. -/
abbrev StagedClassesWithEntry (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop)
    (e : UnorderedAlphaStar σ) :=
  {c : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S //
    rayInjectiveExecution hMGU c = e}

variable {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The contraction on classes, restricted to the classes with entry `e`**: `U_e → S_e`, as it
keeps entries (`rayInjectiveExecution_stagedContractionClass`). -/
noncomputable def stagedContractionWithEntry (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (e : UnorderedAlphaStar σ)
    (d : UnionClassesWithEntry hMGU Ψ Ψ' S e) : StagedClassesWithEntry hMGU Ψ Ψ' S e :=
  ⟨stagedContractionClass hMGU hΨ hΨ' hsep d.val,
    (rayInjectiveExecution_stagedContractionClass hMGU hΨ hΨ' hsep d.val).trans d.property⟩

/-- **The expansion on classes, restricted to the classes with entry `e`**: `S_e → U_e`, as it
keeps entries (`rayInjectiveExecution_stagedExpansionClass`). -/
noncomputable def stagedExpansionWithEntry (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (e : UnorderedAlphaStar σ)
    (c : StagedClassesWithEntry hMGU Ψ Ψ' S e) : UnionClassesWithEntry hMGU Ψ Ψ' S e :=
  ⟨stagedExpansionClass hMGU hL1 hL2 c.val,
    (rayInjectiveExecution_stagedExpansionClass hMGU hL1 hL2 c.val).trans c.property⟩

end WithEntry

/-! ## The targets -/

/-- **The contraction on classes keeps entries and is injective** (target, the paper's
Proposition `prop:split`(1) on classes): with `Ψ` and `Ψ′` objective and (Sep), and no (L1) or
(L2), two classes over `Ψ′ ⊎ Ψ` with one contraction are equal. -/
def StagedContractionClassInjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective) (hsep : Ψ.SeparatedFrom Ψ' S),
    (∀ d, rayInjectiveExecution hMGU (stagedContractionClass hMGU hΨ hΨ' hsep d) =
        rayInjectiveExecution hMGU d) ∧
      Function.Injective (stagedContractionClass hMGU hΨ hΨ' hsep)

/-- **Expanding the contraction of a class gives it back** (target): with `Ψ` and `Ψ′` objective,
(Sep), (L1) and (L2), the expansion on classes after the contraction on classes is the identity of
the classes over `Ψ′ ⊎ Ψ`. -/
def StagedExpansionAfterContraction : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective) (hsep : Ψ.SeparatedFrom Ψ' S)
    (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    stagedExpansionClass hMGU hL1 hL2 ∘ stagedContractionClass hMGU hΨ hΨ' hsep = id

/-- **Contracting the expansion of a class gives it back** (target): with `Ψ` and `Ψ′` objective,
(Sep), (L1), (L2) and (Rig), the contraction on classes after the expansion on classes is the
identity of the classes over `Ψ′ ⊎ Ex(Ψ)`. With `StagedExpansionAfterContraction`, contraction and
expansion are then inverse bijections on classes. -/
def StagedContractionAfterExpansion : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective) (hsep : Ψ.SeparatedFrom Ψ' S)
    (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    Ψ.Rigid hMGU Ψ' S →
      stagedContractionClass hMGU hΨ hΨ' hsep ∘ stagedExpansionClass hMGU hL1 hL2 = id

/-- **The contraction restricts to an injection `U_e → S_e`** (target, the paper's
Proposition `prop:split`(1), `|U_e| ≤ |S_e|`, and its Corollary `cor:surjection`(2), which assumes
more): with `Ψ` and `Ψ′` objective and (Sep), for every entry `e`. -/
def StagedContractionInjectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective) (hsep : Ψ.SeparatedFrom Ψ' S)
    (e : UnorderedAlphaStar σ),
    Function.Injective (stagedContractionWithEntry hMGU hΨ hΨ' hsep e)

/-- **The expansion restricts to a surjection `S_e → U_e`** (target, the paper's Corollary
`cor:surjection`(2) by its own route): with `Ψ` and `Ψ′` objective, (Sep), (L1) and (L2), for
every entry `e`. -/
def StagedExpansionSurjectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
      (e : UnorderedAlphaStar σ),
      Function.Surjective (stagedExpansionWithEntry hMGU hL1 hL2 e)

/-- **The expansion restricts to an injection `S_e → U_e`** (target, the paper's Proposition
`prop:split`(2), `|S_e| ≤ |U_e|`): with (L1), (L2) and (Rig), for every entry `e`; neither (Sep)
nor objectivity. -/
def StagedExpansionInjectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    Ψ.Rigid hMGU Ψ' S → ∀ e : UnorderedAlphaStar σ,
      Function.Injective (stagedExpansionWithEntry hMGU hL1 hL2 e)

/-- **The expansion restricts to a bijection `S_e → U_e`** (target, the paper's Corollary
`cor:surjection`(3)): with `Ψ` and `Ψ′` objective, (Sep), (L1), (L2) and (Rig), for every
entry `e`. -/
def StagedExpansionBijectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    Ψ.Rigid hMGU Ψ' S → ∀ e : UnorderedAlphaStar σ,
      Function.Injective (stagedExpansionWithEntry hMGU hL1 hL2 e) ∧
        Function.Surjective (stagedExpansionWithEntry hMGU hL1 hL2 e)

/-! ## The contraction on classes is injective -/

section Injective

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Two presentations with isomorphic contractions are isomorphic**, with the contraction's
hypotheses and no (L1) or (L2): the isomorphism of the contractions gives one of their staged
expansions (`stagedExpansionIsomorphism`, with no hypothesis), and the staged expansion of each
contraction is isomorphic to the presentation it contracts
(`StagedContraction.expansionContractionIsomorphism`). -/
noncomputable def StagedContraction.isoOfContractions
    {δ₁ δ₂ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h₁ : StagedHypotheses δ₁)
    (h₂ : StagedHypotheses δ₂) (hobj : (Ψ'.disjointUnion Ψ).Objective)
    (iso : DiagramOverIsomorphism
      (presentedDiagramOver (StagedContraction.contraction hMGU h₁ hobj))
      (presentedDiagramOver (StagedContraction.contraction hMGU h₂ hobj))) :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) :=
  ((StagedContraction.expansionContractionIsomorphism hMGU h₁ hobj).symm.trans
      (stagedExpansionIsomorphism hMGU iso (StagedContraction.contraction_rayInjective hMGU h₁ hobj)
        (StagedContraction.contraction_rayInjective hMGU h₂ hobj))).trans
    (StagedContraction.expansionContractionIsomorphism hMGU h₂ hobj)

/-- **The contraction on classes is injective** (the paper's `prop:split`(1)), with `Ψ` and `Ψ′`
objective and (Sep), and no (L1) or (L2): equal contraction classes give an isomorphism of the
two contractions (`Quotient.exact`), so one of the two presentations
(`StagedContraction.isoOfContractions`), which present the two classes. -/
theorem stagedContractionClass_injective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) :
    Function.Injective (stagedContractionClass hMGU hΨ hΨ' hsep) := by
  intro d₁ d₂ h
  have h' : sourceDiagramOf (presentedDiagramOver (StagedContraction.contraction hMGU
        (d₁.onRaw_stagedHypotheses hsep) (hΨ'.disjointUnion hΨ))) =
      sourceDiagramOf (presentedDiagramOver (StagedContraction.contraction hMGU
        (d₂.onRaw_stagedHypotheses hsep) (hΨ'.disjointUnion hΨ))) :=
    congrArg (fun c => c.val.val) h
  obtain ⟨iso⟩ := Quotient.exact h'
  exact Subtype.ext (Subtype.ext (d₁.onRaw_class.symm.trans
    ((sourceDiagram_eq_of_iso (StagedContraction.isoOfContractions hMGU
      (d₁.onRaw_stagedHypotheses hsep) (d₂.onRaw_stagedHypotheses hsep) (hΨ'.disjointUnion hΨ)
      iso)).trans d₂.onRaw_class)))

end Injective

/-! ## Contraction and expansion are inverse on classes -/

section Inverse

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Expanding the contraction of a class gives it back**, with `Ψ` and `Ψ′` objective, (Sep),
(L1) and (L2): the round trip (`StagedContraction.stagedExpansionClass_contractionClass`) at the
class's presentation on the raw `Ψ′ ⊎ Ψ`. (L1) and (L2) are used only for the expansion on classes
to be defined. -/
theorem stagedExpansionClass_stagedContractionClass (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :
    stagedExpansionClass hMGU hL1 hL2 (stagedContractionClass hMGU hΨ hΨ' hsep d) = d :=
  StagedContraction.stagedExpansionClass_contractionClass hMGU (d.onRaw_stagedHypotheses hsep)
    (hΨ'.disjointUnion hΨ) hL1 hL2 d d.onRaw_class

/-- **Under (Rig) as well, contracting the expansion of a class gives it back**: both sides have
the same expansion (`stagedExpansionClass_stagedContractionClass`), and the expansion on classes is
injective under (Rig) (`stagedExpansionClass_injective`). -/
theorem stagedContractionClass_stagedExpansionClass (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (hRig : Ψ.Rigid hMGU Ψ' S)
    (c : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S) :
    stagedContractionClass hMGU hΨ hΨ' hsep (stagedExpansionClass hMGU hL1 hL2 c) = c :=
  stagedExpansionClass_injective hMGU hL1 hL2 hRig
    (stagedExpansionClass_stagedContractionClass hMGU hΨ hΨ' hsep hL1 hL2 _)

/-- **Under (L1), (L2) and (Rig), every presentation contracts to the contraction on classes**: the
class of the contraction of any presentation `δ` on `Ψ′ ⊎ Ψ` that satisfies the contraction's
hypotheses is the contraction of the class `δ` presents. Both have that class as their expansion
(`StagedContraction.stagedExpansionClass_contractionClass`,
`stagedExpansionClass_stagedContractionClass`), and the expansion on classes is injective under
(Rig). So the presentation that `stagedContractionClass` contracts is then immaterial. -/
theorem StagedContraction.contractionClass_eq_stagedContractionClass (hΨ : Ψ.Objective)
    (hΨ' : Ψ'.Objective) (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (hRig : Ψ.Rigid hMGU Ψ' S) {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S}
    (h : StagedHypotheses δ)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S)
    (hd : sourceDiagramOf (presentedDiagramOver δ) = d.val.val) :
    StagedContraction.contractionClass hMGU h (hΨ'.disjointUnion hΨ) =
      stagedContractionClass hMGU hΨ hΨ' h.separated d :=
  stagedExpansionClass_injective hMGU hL1 hL2 hRig
    ((StagedContraction.stagedExpansionClass_contractionClass hMGU h (hΨ'.disjointUnion hΨ) hL1 hL2
        d hd).trans
      (stagedExpansionClass_stagedContractionClass hMGU hΨ hΨ' h.separated hL1 hL2 d).symm)

end Inverse

/-! ## The counts per entry -/

section PerEntry

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The contraction restricts to an injection `U_e → S_e`** (`|U_e| ≤ |S_e|`, the paper's
`prop:split`(1)), with `Ψ` and `Ψ′` objective and (Sep): a restriction of an injection
(`stagedContractionClass_injective`). -/
theorem stagedContractionWithEntry_injective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (e : UnorderedAlphaStar σ) :
    Function.Injective (stagedContractionWithEntry hMGU hΨ hΨ' hsep e) :=
  fun _ _ h => Subtype.ext
    (stagedContractionClass_injective hMGU hΨ hΨ' hsep (congrArg Subtype.val h))

/-- **The expansion restricts to a surjection `S_e → U_e`** (Corollary `cor:surjection`(2)), with
`Ψ` and `Ψ′` objective, (Sep), (L1) and (L2): the contraction of a class with entry `e` has entry
`e`, and its expansion is the class (`stagedExpansionClass_stagedContractionClass`). So the
contraction is a section, and no choice of preimages is needed. -/
theorem stagedExpansionWithEntry_surjective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (e : UnorderedAlphaStar σ) :
    Function.Surjective (stagedExpansionWithEntry hMGU hL1 hL2 e) :=
  fun d => ⟨stagedContractionWithEntry hMGU hΨ hΨ' hsep e d,
    Subtype.ext (stagedExpansionClass_stagedContractionClass hMGU hΨ hΨ' hsep hL1 hL2 d.val)⟩

/-- **The expansion restricts to an injection `S_e → U_e`** (`|S_e| ≤ |U_e|`, the paper's
`prop:split`(2)), with (L1), (L2) and (Rig): a restriction of an injection
(`stagedExpansionClass_injective`). Neither (Sep) nor objectivity is used. -/
theorem stagedExpansionWithEntry_injective (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (hRig : Ψ.Rigid hMGU Ψ' S) (e : UnorderedAlphaStar σ) :
    Function.Injective (stagedExpansionWithEntry hMGU hL1 hL2 e) :=
  fun _ _ h => Subtype.ext
    (stagedExpansionClass_injective hMGU hL1 hL2 hRig (congrArg Subtype.val h))

/-- **The expansion restricts to a bijection `S_e → U_e`** (Corollary `cor:surjection`(3)), with
`Ψ` and `Ψ′` objective, (Sep), (L1), (L2) and (Rig). -/
theorem stagedExpansionWithEntry_bijective (hΨ : Ψ.Objective) (hΨ' : Ψ'.Objective)
    (hsep : Ψ.SeparatedFrom Ψ' S) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) (hRig : Ψ.Rigid hMGU Ψ' S) (e : UnorderedAlphaStar σ) :
    Function.Injective (stagedExpansionWithEntry hMGU hL1 hL2 e) ∧
      Function.Surjective (stagedExpansionWithEntry hMGU hL1 hL2 e) :=
  ⟨stagedExpansionWithEntry_injective hMGU hL1 hL2 hRig e,
    stagedExpansionWithEntry_surjective hMGU hΨ hΨ' hsep hL1 hL2 e⟩

end PerEntry

/-! ## The targets hold -/

/-- **The contraction on classes keeps entries and is injective**
(`StagedContractionClassInjective`): `rayInjectiveExecution_stagedContractionClass` and
`stagedContractionClass_injective`. -/
theorem stagedContractionClassInjective_holds : StagedContractionClassInjective := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep
  exact ⟨rayInjectiveExecution_stagedContractionClass hMGU hΨ hΨ' hsep,
    stagedContractionClass_injective hMGU hΨ hΨ' hsep⟩

/-- **Expanding the contraction is the identity** (`StagedExpansionAfterContraction`), by
`stagedExpansionClass_stagedContractionClass`. -/
theorem stagedExpansionAfterContraction_holds : StagedExpansionAfterContraction := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2
  funext d
  exact stagedExpansionClass_stagedContractionClass hMGU hΨ hΨ' hsep hL1 hL2 d

/-- **Under (Rig), contracting the expansion is the identity** (`StagedContractionAfterExpansion`),
by `stagedContractionClass_stagedExpansionClass`. -/
theorem stagedContractionAfterExpansion_holds : StagedContractionAfterExpansion := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 hRig
  funext c
  exact stagedContractionClass_stagedExpansionClass hMGU hΨ hΨ' hsep hL1 hL2 hRig c

/-- **The injection `U_e → S_e` holds** (`StagedContractionInjectivePerEntry`), by
`stagedContractionWithEntry_injective`. -/
theorem stagedContractionInjectivePerEntry_holds : StagedContractionInjectivePerEntry := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep e
  exact stagedContractionWithEntry_injective hMGU hΨ hΨ' hsep e

/-- **The surjection `S_e → U_e` holds** (`StagedExpansionSurjectivePerEntry`), by
`stagedExpansionWithEntry_surjective`. -/
theorem stagedExpansionSurjectivePerEntry_holds : StagedExpansionSurjectivePerEntry := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 e
  exact stagedExpansionWithEntry_surjective hMGU hΨ hΨ' hsep hL1 hL2 e

/-- **The injection `S_e → U_e` under (Rig) holds** (`StagedExpansionInjectivePerEntry`), by
`stagedExpansionWithEntry_injective`. -/
theorem stagedExpansionInjectivePerEntry_holds : StagedExpansionInjectivePerEntry := by
  intro _ hMGU _ _ _ hL1 hL2 hRig e
  exact stagedExpansionWithEntry_injective hMGU hL1 hL2 hRig e

/-- **The bijection `S_e → U_e` holds** (`StagedExpansionBijectivePerEntry`), by
`stagedExpansionWithEntry_bijective`. -/
theorem stagedExpansionBijectivePerEntry_holds : StagedExpansionBijectivePerEntry := by
  intro _ hMGU _ _ _ hΨ hΨ' hsep hL1 hL2 hRig e
  exact stagedExpansionWithEntry_bijective hMGU hΨ hΨ' hsep hL1 hL2 hRig e

end TranscendentalSyntax.SourceStellar
