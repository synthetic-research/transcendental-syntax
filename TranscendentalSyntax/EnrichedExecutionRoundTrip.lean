import TranscendentalSyntax.EnrichedExecutionContraction
import TranscendentalSyntax.EnrichedExecutionExpansion

/-!
# Enriched execution: the round trip and HA(1) (M5 of hiding adequacy)

The end of part 1 of the paper's proof of hiding adequacy (Theorem `thm:HA`), on HAP's
representation R2 of `EnrichedExecution`: the expansion of the contraction of a diagram is
isomorphic to it, so the expansion on classes (`HidingExpansion.expansionClass`) is onto, and HA(1)
holds for that map.

This first version states the targets; the proofs follow.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Larger selections -/

namespace PresentedDiagram

variable {R : RawConstellation σ} {S₀ S₁ : Bool → Nat → Prop}

/-- **The port map of a diagram to a larger selection**: the same labels, and each edge for the
larger selection (`DependencyEdge.mono`), with the same rays. -/
def monoMap (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : δ.PortMap R S₁ where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := δ.presentation.map.vertexDefined
      edge := fun e => (δ.presentation.map.edge e).mono h
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  shape _ := rfl
  left_index _ := rfl
  right_index _ := rfl

/-- **A diagram for `S₀` is one for any larger selection `S₁`** (`monoMap`): the same graph,
labels and rays. -/
def mono (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : PresentedDiagram R S₁ :=
  (δ.monoMap h).diagram

end PresentedDiagram

namespace Gluing

variable {Φ : RawConstellation σ} {S₀ S₁ S : Bool → Nat → Prop}

/-- **A gluing whose parts are for `S₀` is one whose parts are for any `S₁` between `S₀` and
`S`**: the parts moved to `S₁` (`PresentedDiagram.mono`), and the same links, with the same proofs
that the skeleton is connected and that the ends of the links are free and distinct, since the
parts keep their graphs, labels and rays. -/
def widen (G : Gluing Φ S₀ S) (h01 : ∀ p f, S₀ p f → S₁ p f) (h1S : ∀ p f, S₁ p f → S p f) :
    Gluing Φ S₁ S where
  mono := h1S
  parts := G.parts
  part i := (G.part i).mono h01
  links := G.links
  linkSource := G.linkSource
  linkTarget := G.linkTarget
  sourceVertex := G.sourceVertex
  targetVertex := G.targetVertex
  link := G.link
  link_source := G.link_source
  link_target := G.link_target
  skeleton_connected := G.skeleton_connected
  ends_free := G.ends_free
  ends_distinct := G.ends_distinct

end Gluing

/-! ## The class of the contraction -/

namespace HidingRoundTrip

variable {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram (X.union W).values B}

/-- **The class of `con(δ)`** (`HidingContraction.con`), a ray-injective
(`HidingContraction.con_rayInjective`), saturated (`HidingContraction.con_saturated`) and correct
(`HidingContraction.con_correct`) diagram over `Hide_A(X) ⊎ W` for `B`: the class that
`HidingContraction.contractionClasses` builds. -/
noncomputable def conClass (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective) :
    EnrichedClass ((X.hide hMGU A).union W) B :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (HidingContraction.con hMGU H hWobj)),
      HidingContraction.con_rayInjective hMGU H hWobj⟩,
    HidingContraction.con_saturated hMGU H hWobj, HidingContraction.con_correct hMGU H hWobj⟩

end HidingRoundTrip

/-! ## The targets -/

namespace HidingRoundTrip

/-- **Target, the widening.** A gluing whose parts are for `S₀` is one whose parts are for any `S₁`
between `S₀` and `S` (`Gluing.widen`): its parts are the parts moved to `S₁`
(`PresentedDiagram.mono`), its links end where they did, and it glues to the same diagram. No step
of the paper's proof, which compares diagrams, not the selections of their parts: the bridge that
lets the `A`-decomposition of `δ`, with its parts for `A`, be compared with the expansion's gluing,
whose parts are for `B`. -/
def GluingWidening : Prop :=
  ∀ (Φ : RawConstellation σ) (S₀ S₁ S : Bool → Nat → Prop) (G : Gluing Φ S₀ S)
    (h01 : ∀ p f, S₀ p f → S₁ p f) (h1S : ∀ p f, S₁ p f → S p f),
    (G.widen h01 h1S).glued = G.glued ∧
      (∀ i, (G.widen h01 h1S).part i = (G.part i).mono h01) ∧
      ∀ j b, (G.widen h01 h1S).linkEnd j b = G.linkEnd j b

/-- **Target, the expansion of the contraction and the decomposition are isomorphic gluings** (the
Expansion's "`exp(con(δ)) ≅ δ` through the inverses of the `φ_β`", part by part and link by link).
For a ray-injective, correct diagram `δ` over `X ⊎ W` for `B`, saturated against `O(X ⊎ W)`, under
Lemma 2.2's hypotheses (`HidingContraction.ComponentHypotheses`), and with the values of `W`
objective: the expansion of `con(δ)` (`BlockExpansion.gluing` along `HidingExpansion.block`) and
the `A`-decomposition of `δ` widened to `B` (`Gluing.widen`) are isomorphic gluings, by the identity
on the parts (`con(δ)` has a vertex per `A`-component) and on the links (it has an edge per
link). -/
def ContractionGluingIsomorphism : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective),
    ∃ I : GluingIsomorphism
        (BlockExpansion.gluing (HidingExpansion.block X W hMGU H.subset)
          (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj))
        (((HidingContraction.hidingParts A δ).decompose H.subset H.rayInjective).widen H.subset
          fun _ _ h => h),
      (∀ k, (I.part.forward k).val = k.val) ∧ ∀ j, (I.link.forward j).val = j.val

/-- **Target, the round trip on diagrams** (the Expansion's "`exp(con(δ)) ≅ δ`"): under the
hypotheses of `ContractionGluingIsomorphism`, the expansion of `con(δ)` is isomorphic to `δ`. -/
def ExpansionContraction : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective),
    Nonempty (DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.expansion X W hMGU H.subset
        (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj)))
      (presentedDiagramOver δ))

/-- **Target, the round trip on classes** (part 1's "every class in `U` contracts to a class in `S`
whose expansion is isomorphic to it", per representative, as T1's `StagedRoundTrip`): under the
hypotheses of `ContractionGluingIsomorphism`, the expansion on classes
(`HidingExpansion.expansionClass`) sends the class of `con(δ)` (`conClass`) back to the class `d`
that `δ` presents. -/
def RoundTrip : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective)
    (d : EnrichedClass (X.union W) B),
    sourceDiagramOf (presentedDiagramOver δ) = d.val.val →
      HidingExpansion.expansionClass X W hMGU H.subset (conClass hMGU H hWobj) = d

/-- **Target, the expansion on classes is onto** (part 1's "and it is onto"; the Expansion's "It is
onto, since `exp(con(δ)) ≅ δ`"): for `X` with objective values meeting (W1), `A` closed under `op`
and contained in `B`, and `W` avoiding `A` with objective values, every class of `U = Cl_B(X ⊎ W)`
is the expansion of a class of `S = Cl_B(Hide_A(X) ⊎ W)`. -/
def ExpansionClassOnto : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f),
    X.values.Objective → X.WellLabelled → OpClosed A → W.Avoids A → W.values.Objective →
      Function.Surjective (HidingExpansion.expansionClass X W hMGU hAB)

end HidingRoundTrip

/-- **HA(1), named** (target): under HA's hypotheses, the expansion on classes,
`HidingExpansion.expansionClass`, keeps entries and labelled entries in both directions and is onto:
"Expansion induces a map `exp : S → U` that preserves entries and labelled entries, and it is onto"
(Theorem `thm:HA`(1)). The existential `HidingExpansionSurjective` asks for some such map. -/
def HidingExpansionClassSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B),
    (∀ κ s, (HidingExpansion.expansionClass X W hMGU hyp.subset κ).HasEntry s ↔ κ.HasEntry s) ∧
      (∀ κ s, (HidingExpansion.expansionClass X W hMGU hyp.subset κ).HasLabelledEntry s ↔
        κ.HasLabelledEntry s) ∧
      Function.Surjective (HidingExpansion.expansionClass X W hMGU hyp.subset)

end TranscendentalSyntax.SourceStellar
