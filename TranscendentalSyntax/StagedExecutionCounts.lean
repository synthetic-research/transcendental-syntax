import TranscendentalSyntax.StagedExecutionClasses

/-!
# Staged execution: the contraction on classes and the counts per entry

`StagedExecutionClasses` proves the paper's Theorem `thm:surjection` on classes: the expansion on
classes (`stagedExpansionClass`) keeps entries, is onto under objectivity, (Sep), (L1) and (L2), and
is one-to-one under (L1), (L2) and (Rig). This module defines the contraction on classes and
states, in advance, as propositions, the counts of classes per entry: the paper's Proposition
`prop:split`(1), the count of its Proposition `prop:split`(2), and its Corollary
`cor:surjection`(2) and (3), with the inverse property of contraction and expansion on classes.
- **The contraction on classes** (`stagedContractionClass`), with `Ψ` and `Ψ′` objective and
  (Sep): the class of the contraction (`StagedContraction.contractionClass`) of the class's
  presentation on the raw `Ψ′ ⊎ Ψ` (`RayInjectiveCorrectSaturatedDiagram.onRaw`), which satisfies
  the contraction's hypotheses (`RayInjectiveCorrectSaturatedDiagram.onRaw_stagedHypotheses`). It
  keeps entries (`rayInjectiveExecution_stagedContractionClass`).
- **The classes with one entry.** For an entry `e`, `U_e` and `S_e` are the classes over
  `Ψ′ ⊎ Ψ` and over `Ψ′ ⊎ Ex(Ψ)` whose entry is `e` (`UnionClassesWithEntry`,
  `StagedClassesWithEntry`). As both maps keep entries, they restrict to
  `stagedContractionWithEntry : U_e → S_e` and `stagedExpansionWithEntry : S_e → U_e`.
- **The targets.**
  - `StagedContractionClassInjective`, the paper's `prop:split`(1) on classes: with `Ψ` and `Ψ′`
    objective and (Sep), the contraction on classes keeps entries and is injective.
  - `StagedExpansionAfterContraction`: with (L1) and (L2) as well, expanding the contraction of a
    class gives it back. `StagedContractionAfterExpansion`: with (Rig) as well, contracting the
    expansion of a class gives it back.
  - The counts per entry: with `Ψ` and `Ψ′` objective and (Sep), the contraction restricts to an
    injection `U_e → S_e` (`StagedContractionInjectivePerEntry`, the paper's `|U_e| ≤ |S_e|`);
    with (L1) and (L2) as well, the expansion restricts to a surjection `S_e → U_e`
    (`StagedExpansionSurjectivePerEntry`, Corollary `cor:surjection`(2)); with (L1), (L2) and
    (Rig), to an injection (`StagedExpansionInjectivePerEntry`, the paper's `|S_e| ≤ |U_e|`); and
    with all five, to a bijection (`StagedExpansionBijectivePerEntry`, Corollary
    `cor:surjection`(3)).

The targets are not proved here.

**Choices.**
- Objectivity is taken of `Ψ` and of `Ψ′`, as `StagedExpansionClassSurjective` takes it, so that
  the contraction on classes is the preimage that `stagedExpansionClass_surjective` gives.
- The counts are stated with the restrictions of the two maps to the classes with one entry: as
  injections, surjections and bijections, not as inequalities of cardinals, and not as bare
  existentials. A bijection is an injection and a surjection, as in `StagedExpansionBijective`.

**`Classical.choice`.** Every declaration depends on it, through the library's notions it
mentions: the classes and their presentations on the raw constellation (`onRaw`), the execution,
the contraction with its blocks' chosen isomorphisms, and the expansion.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd ones, and
entries are α-classes of stars up to reindexing (`UnorderedAlphaStar`). The results are original,
not a source's claim (#58 record 7523996610).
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

end TranscendentalSyntax.SourceStellar
