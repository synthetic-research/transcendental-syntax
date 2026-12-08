import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.StagedExecutionContraction
import TranscendentalSyntax.StagedExecutionExpansion

/-!
# Staged execution on classes: the round trip, the surjection and rigidity

`StagedExecutionContraction` and `StagedExecutionExpansion` prove the two lifts of agent CMP's
Theorem A1 (#58 record 7523996610, as #58 records 7524947836 and 7525354140 correct and set it).
This module states, as targets, what the expansion on classes (`stagedExpansionClass`) is to be:
the paper's Theorem `thm:surjection`.
- **Rigidity** (`RawConstellation.Rigid`), the paper's condition (Rig): every automorphism of the
  aligned diagram of a class of `Ψ` whose star labels a vertex of some correct saturated diagram
  over `Ψ′ ⊎ Ex(Ψ)` fixes each of its free ports.
- **The round trip** (`StagedRoundTrip`): expanding the class of the contraction of a presentation
  of a class over `Ψ′ ⊎ Ψ` gives the class back.
- **The surjection** (`StagedExpansionClassSurjective`): the expansion on classes keeps entries
  and is onto, under objectivity, (Sep), (L1) and (L2).
- **Injectivity under rigidity** (`StagedExpansionInjective`), under (L1), (L2) and (Rig), and so
  **the bijection** (`StagedExpansionBijective`), under all of them.

The proofs follow.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`, with `Ψ′` at the even indices and `Ψ` at the odd ones. The
results are original, not a source's claim (#58 record 7523996610).
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Rigidity -/

section Rigidity

variable {σ : Signature}

/-- **(Rig): the classes of `Ψ` that the staged side uses are rigid at their free ports**, the
paper's condition: for every correct saturated class `κ` of `Ψ` whose star `x_κ` labels a vertex
of some correct saturated diagram over `Ψ′ ⊎ Ex(Ψ)`, every automorphism of `δ_κ` fixes each free
port of `δ_κ`.
- The star `x_κ` is the star of `Ex(Ψ)` at the occurrence of `κ`
  (`rayInjectiveExecutionRaw_occurrences`), which `Ψ′ ⊎ Ex(Ψ)` has at the index `2o + 1`.
- It labels a vertex of a correct saturated class `e` over `Ψ′ ⊎ Ex(Ψ)` when some presentation of
  `e` on the raw `Ψ′ ⊎ Ex(Ψ)` has a vertex with that label; isomorphisms over one raw
  constellation keep labels, so one presentation has such a vertex exactly when all do.
- `δ_κ` is the class's aligned diagram (`RayInjectiveCorrectSaturatedDiagram.aligned`), the
  diagram whose free ports number the rays of `x_κ` (`execPort`).
- An automorphism is a `DiagramOverIsomorphism` of `δ_κ` onto itself, the isomorphisms that
  classes are taken up to, and it fixes a free port `p` when it maps `p`'s vertex to itself
  (`mapRayPort`, which keeps the position). -/
def RawConstellation.Rigid
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Ψ Ψ' : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ κ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S,
    (∃ (e : RayInjectiveCorrectSaturatedDiagram
          (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S)
        (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S),
        sourceDiagramOf (presentedDiagramOver δ) = e.val.val ∧
          ∃ v, δ.presentation.map.vertex v =
            2 * ((rayInjectiveExecutionRaw_occurrences hMGU).backward κ).val + 1) →
    ∀ (α : DiagramOverIsomorphism (κ.aligned hMGU).diagram (κ.aligned hMGU).diagram)
      (p : RayPort (κ.aligned hMGU).diagram.graph),
      FreePort (κ.aligned hMGU).diagram p → mapRayPort α.vertex p = p

end Rigidity

/-! ## The targets -/

/-- **The round trip (M6)** (target): with `Ψ′ ⊎ Ψ` objective, (L1) and (L2), the expansion on
classes sends the class of the contraction of a presentation `δ` on `Ψ′ ⊎ Ψ` that satisfies the
contraction's hypotheses (ray-injective, correct, saturated, and (Sep): `StagedHypotheses`) back
to the class `d` that `δ` presents. -/
def StagedRoundTrip : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    {δ : PresentedDiagram (Ψ'.disjointUnion Ψ) S} (h : StagedHypotheses δ)
    (hobj : (Ψ'.disjointUnion Ψ).Objective) (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S),
    sourceDiagramOf (presentedDiagramOver δ) = d.val.val →
      stagedExpansionClass hMGU hL1 hL2 (StagedContraction.contractionClass hMGU h hobj) = d

/-- **The expansion on classes is an entry-preserving surjection** (target, the first half of the
paper's Theorem `thm:surjection`): with `Ψ` and `Ψ′` objective, (Sep), (L1) and (L2),
`stagedExpansionClass` keeps entries and is onto the correct saturated classes over `Ψ′ ⊎ Ψ`. -/
def StagedExpansionClassSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
      (∀ e, rayInjectiveExecution hMGU (stagedExpansionClass hMGU hL1 hL2 e) =
          rayInjectiveExecution hMGU e) ∧
        Function.Surjective (stagedExpansionClass hMGU hL1 hL2)

/-- **Injectivity under rigidity (M7)** (target): with (L1), (L2) and (Rig), the expansion on
classes is injective: two classes over `Ψ′ ⊎ Ex(Ψ)` with isomorphic expansions are equal. -/
def StagedExpansionInjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
    (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
    Ψ.Rigid hMGU Ψ' S → Function.Injective (stagedExpansionClass hMGU hL1 hL2)

/-- **The bijection** (target, the paper's Theorem `thm:surjection` with (Rig)): with `Ψ` and `Ψ′`
objective, (Sep), (L1), (L2) and (Rig), the expansion on classes is a bijection from the correct
saturated classes over `Ψ′ ⊎ Ex(Ψ)` onto those over `Ψ′ ⊎ Ψ` that keeps entries. -/
def StagedExpansionBijective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop},
    Ψ.Objective → Ψ'.Objective → Ψ.SeparatedFrom Ψ' S →
    ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
      Ψ.Rigid hMGU Ψ' S →
      (∀ e, rayInjectiveExecution hMGU (stagedExpansionClass hMGU hL1 hL2 e) =
          rayInjectiveExecution hMGU e) ∧
        Function.Injective (stagedExpansionClass hMGU hL1 hL2) ∧
        Function.Surjective (stagedExpansionClass hMGU hL1 hL2)

end TranscendentalSyntax.SourceStellar
