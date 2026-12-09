import TranscendentalSyntax.BlockExpansion
import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.DiagramParts
import TranscendentalSyntax.EnrichedExecution
import TranscendentalSyntax.EnrichedExecutionHiding
import TranscendentalSyntax.EnrichedExecutionLabels
import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.PartialExecutionEntries

/-!
# Enriched execution: the contraction (M3 of hiding adequacy)

The contraction of the paper's proof of hiding adequacy (Theorem `thm:HA`, its Step 0 and its
Contraction, Lemmas 2.2 and 2.3), on HAP's representation R2 of `EnrichedExecution`. Provisional
header: the targets are stated, the proofs follow.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The `A`-edges -/

namespace DiagramOver

variable {Ψ : Constellation σ} {S : Bool → Nat → Prop}

/-- **The dual predicate** for a selection `S₀`: the edges whose two rays are dual for `S₀`
(`DiagramOver.PartEdge`), as a part predicate. Its parts are the components along those edges, and
its links the other edges (`PartPredicate.decompose`). For hiding adequacy, with `S₀ = A`, these
are the paper's `A`-edges and `A`-components. -/
def dualPredicate (S₀ : Bool → Nat → Prop) (δ : DiagramOver Ψ S) : δ.PartPredicate S₀ where
  inPart := δ.PartEdge S₀
  dual _ h := h

end DiagramOver

namespace HidingContraction

/-- **The `A`-components of a diagram presented on `X ⊎ W`**, along the dual predicate for `A`:
its parts, the components of its edges dual for `A`, and its links, the other edges. -/
abbrev hidingParts (A : Bool → Nat → Prop) {R : RawConstellation σ} {B : Bool → Nat → Prop}
    (δ : PresentedDiagram R B) : (presentedDiagramOver δ).PartPredicate A :=
  (presentedDiagramOver δ).dualPredicate A

/-! ## The targets -/

/-- **Target, the `A`-edges: isomorphisms keep them.** An isomorphism of diagrams over one
constellation sends an edge dual for `A` to an edge dual for `A`, and conversely: it keeps star
indices and ray positions, and two presentations of one constellation differ by renamings, which
keep duality. So it maps `A`-components to `A`-components (`PartPredicate.partOf_iso`). -/
def DualPredicateIso : Prop :=
  ∀ {Ψ : Constellation σ} {S : Bool → Nat → Prop} (A : Bool → Nat → Prop)
    (δ ε : DiagramOver Ψ S) (h : DiagramOverIsomorphism δ ε) (e : Fin δ.graph.edgeCount),
    (δ.dualPredicate A).inPart e ↔ (ε.dualPredicate A).inPart (h.edge.forward e)

/-- **Target, the paper's `A`-edges.** The paper defines the `A`-components by "the edges whose
labels have a colour in `A`" (Step 0 and the Contraction of `thm:HA`'s proof). On a diagram over
`X ⊎ W`, an edge is dual for `A` exactly when the label at one of its ends has a colour of `A`, for
`X` with objective values meeting (W1), `A` closed under `op`, and no colour of `A` in `W`. -/
def AEdgeIffLabelColour : Prop :=
  ∀ (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) (e : Fin δ.graph.edgeCount),
    X.values.Objective → X.WellLabelled → OpClosed A → W.Avoids A →
      ((δ.dualPredicate A).inPart e ↔
        HasSelectedColour A ((X.union W).portLabel δ (δ.diagram.presentation.leftPort e)) ∨
          HasSelectedColour A ((X.union W).portLabel δ (δ.diagram.presentation.rightPort e)))

/-- **Target, Step 0 for the `A`-components.** When no colour of `A` occurs in `W`, an
`A`-component of a diagram over `X ⊎ W` whose first vertex is at a star of `X`, an even index,
lies at even indices; one whose first vertex is at a star of `W`, an odd index, is that vertex
alone, with no edge; so a component with an edge lies at even indices. The proof's Step 0: "an
`A`-edge joins two vertices of `L`, since duality for `A` needs a colour of `A` at both ends". -/
def ComponentsStepZero : Prop :=
  ∀ (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B), W.Avoids A →
    (∀ (k : Fin (δ.dualPredicate A).partCount)
        (a : Fin ((δ.dualPredicate A).partVertices k).length),
      δ.diagram.presentation.map.vertex
          ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 0 →
        δ.diagram.presentation.map.vertex ((δ.dualPredicate A).partVertex k a) % 2 = 0) ∧
    (∀ k : Fin (δ.dualPredicate A).partCount,
      δ.diagram.presentation.map.vertex
          ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 1 →
        ((δ.dualPredicate A).partVertices k).length = 1 ∧
          ((δ.dualPredicate A).partEdges k).length = 0) ∧
    ∀ (k : Fin (δ.dualPredicate A).partCount)
      (a : Fin ((δ.dualPredicate A).partVertices k).length),
      ((δ.dualPredicate A).partEdges k).length ≠ 0 →
        δ.diagram.presentation.map.vertex ((δ.dualPredicate A).partVertex k a) % 2 = 0

/-- **Target, Lemma 2.2 of the proof: an `A`-component at the stars of `X` is a class of `X` for
`A`.** Moved onto `X` (index `i` to `i / 2`, `PresentedDiagram.relabelMap`) and read for `A`, it is
ray-injective and correct when the diagram is, and saturated for `A` against `O(X)` when the
diagram is saturated for `B` against `O(X ⊎ W)`: "a free port of `β` is either free in `δ`, and
then dual for `B`, hence for `A`, to no element of `O(X ⊎ W) ⊇ O(X)`, or attached in `δ` by an edge
that is not an `A`-edge, and then its label has no colour in `A`". So it lies in a class `κ`. The
relabelling's hypothesis `hg` says that the component lies at even indices (Step 0). -/
def ComponentLemma : Prop :=
  ∀ (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (k : Fin (hidingParts A δ).partCount)
    (hg : ∀ v, X.values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
      (X.union W).values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v)),
    X.values.Objective → X.WellLabelled → OpClosed A → (∀ p f, A p f → B p f) → W.Avoids A →
    DiagramRayInjective (presentedDiagramOver δ) → (presentedDiagramOver δ).correct2022 →
    (X.union W).SaturatedAt B (presentedDiagramOver δ) →
      DiagramRayInjective (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2) hg).diagram) ∧
        (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
            hg).diagram).correct2022 ∧
        X.SaturatedAt A (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2) hg).diagram) ∧
        ∃ κ : EnrichedClass X A, κ.val.val = sourceDiagramOf (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2) hg).diagram)

/-- **Target, the contracted stars.** Each `A`-component of a diagram over `X ⊎ W` contracts to a
star of `Hide_A(X) ⊎ W` that is a variant of its output star (`ContractedStar`), whose rays are its
free ports with the same labels: a component at the stars of `X` to the residual of its class `κ`,
at `2·natCode κ`; a vertex at a star of `W` to that star, at the same odd index. This is the
Contraction's "replace `β` by one vertex labelled `ρ_κ`", and "the reattached edges join ports with
the same labels as before". -/
def ContractedStars : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B),
    X.values.Objective → X.WellLabelled → OpClosed A → (∀ p f, A p f → B p f) → W.Avoids A →
    DiagramRayInjective (presentedDiagramOver δ) → (presentedDiagramOver δ).correct2022 →
    (X.union W).SaturatedAt B (presentedDiagramOver δ) →
    ∀ k : Fin (hidingParts A δ).partCount,
      ∃ c : ContractedStar ((hidingParts A δ).decompositionPartOver k)
          ((X.hide hMGU A).union W).values,
        (∀ z, ((X.hide hMGU A).union W).label c.occurrence.val z.val =
          (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
            ((c.variant.rays.trans
              ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val) ∧
        (δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k)) % 2 = 1 →
          c.occurrence.val = δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k))) ∧
        ∀ hg : ∀ v,
            X.values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
              (X.union W).values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v),
          ∃ κ : EnrichedClass X A, κ.val.val = sourceDiagramOf (presentedDiagramOver
              (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
                hg).diagram) ∧
            c.occurrence.val = 2 * κ.val.val.natCode

/-- **Target, Lemma 2.3 of the proof: the contraction.** A ray-injective, correct diagram over
`X ⊎ W` for `B`, saturated against `O(X ⊎ W)`, contracts to a diagram over `Hide_A(X) ⊎ W` for `B`
with one vertex per `A`-component and one edge per link, which is ray-injective, correct, and
saturated against `O(Hide_A(X) ⊎ W)`; its free ports are those of the diagram, with the same
labels, and its output is equivalent to the diagram's along them: "the result `con(δ)` is
correct, with the same residual. It is saturated, because it has the same free ports, with the
same labels, and the same obligations". -/
def ContractionLemma : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B),
    HidingHypotheses X W A B →
    DiagramRayInjective (presentedDiagramOver δ) → (presentedDiagramOver δ).correct2022 →
    (X.union W).SaturatedAt B (presentedDiagramOver δ) →
    ∃ (γ : PresentedDiagram ((X.hide hMGU A).union W).values B)
      (F : IndexBijection {q // FreePort (presentedDiagramOver γ) q}
        {p // FreePort (presentedDiagramOver δ) p}),
      γ.presentation.graph.vertexCount = (hidingParts A δ).partCount ∧
      γ.presentation.graph.edgeCount = (hidingParts A δ).links.length ∧
      DiagramRayInjective (presentedDiagramOver γ) ∧ (presentedDiagramOver γ).correct2022 ∧
      ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver γ) ∧
      (∀ q, ((X.hide hMGU A).union W).portLabel (presentedDiagramOver γ) q.val =
        (X.union W).portLabel (presentedDiagramOver δ) (F.forward q).val) ∧
      ∀ (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
        (uE : (presentedDiagramOver γ).PrincipalProblemSolution),
        OutputEquivalentAlong F uE.actualisation uD.actualisation

/-- **Target, Lemma 2.3 on classes: every class of `X ⊎ W` contracts to a class of
`Hide_A(X) ⊎ W` with the same entry and the same labelled entries.** The contraction half of
HA(1): "every class in `U` contracts to a class in `S`", with "the same residual". -/
def ContractionClasses : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop), HidingHypotheses X W A B →
    ∀ d : EnrichedClass (X.union W) B, ∃ c : EnrichedClass ((X.hide hMGU A).union W) B,
      (∀ s, c.HasEntry s ↔ d.HasEntry s) ∧ (∀ s, c.HasLabelledEntry s ↔ d.HasLabelledEntry s)

end HidingContraction

end TranscendentalSyntax.SourceStellar
