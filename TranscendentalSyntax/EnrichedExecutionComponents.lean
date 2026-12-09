import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.DiagramParts
import TranscendentalSyntax.EnrichedExecution
import TranscendentalSyntax.EnrichedExecutionHiding
import TranscendentalSyntax.EnrichedExecutionLabels
import TranscendentalSyntax.ExecutionUnion

/-!
# Enriched execution: the `A`-components (M3 of hiding adequacy)

The `A`-components of the paper's proof of hiding adequacy (Theorem `thm:HA`), its Step 0, and its
Lemma 2.2, that an `A`-component at the stars of `X` lies in a class of `X` for `A`, on HAP's
representation R2 of `EnrichedExecution`: diagrams over `X ⊎ W` are the library's diagrams over the
values, with value-dual edges, and `X ⊎ W` has the stars of `X` at the even indices and those of
`W` at the odd ones. `EnrichedExecutionContraction` contracts the components (Lemma 2.3).

- **The `A`-edges.** The edges whose two rays are dual for a selection form a part predicate
  (`DiagramOver.dualPredicate`; `HidingContraction.hidingParts` on a presented diagram), whose
  parts, for `A`, are the `A`-components and whose links are the other edges. Isomorphisms keep it
  (`DiagramOver.dualPredicate_iso`), as they rename the rays of each edge, up to reversal
  (`DiagramOverIsomorphism.edge_values_rename`). On a diagram over `X ⊎ W` an edge is dual for `A`
  exactly when the label at one of its ends has a colour of `A`, the paper's definition
  (`EnrichedObject.dualPredicate_iff_label_colour`): a ray whose value has a colour of `A` has a
  label with one (`EnrichedObject.union_label_colour_of_value`), and two rays dual for `B` are dual
  for `A` when the label of one has a colour of `A` (`EnrichedObject.union_dual_of_label_colour`),
  since the partner of a ray with a colour at its head has the opposite colour there
  (`Dual.opposite_head`); together, `EnrichedObject.union_dual_iff_label_colour`. The rays of an
  edge are values, renamed (`EnrichedObject.edge_values_across`), and the labels at its ends are
  those of its rays (`EnrichedObject.portLabel_leftPort`, `EnrichedObject.portLabel_rightPort`).
- **Step 0.** When no colour of `A` occurs in `W`, an `A`-edge joins two stars of `X`
  (`EnrichedObject.dualPredicate_ends_even`), and so do a walk along `A`-edges and two vertices of
  one `A`-component, unless they are equal (`EnrichedObject.dualPredicate_walk`,
  `EnrichedObject.dualPredicate_partOf`). So a component whose first vertex is at a star of `X`
  lies at stars of `X` (`EnrichedObject.component_even`); one whose first vertex is at a star of `W`
  is that vertex (`EnrichedObject.component_odd_vertex`), alone
  (`EnrichedObject.component_odd_vertexCount`) and with no edge
  (`EnrichedObject.component_odd_edgeCount`); and a component with an edge lies at stars of `X`
  (`EnrichedObject.component_even_of_edge`).
- **Lemma 2.2.** A component at stars of `X` (`HidingContraction.ComponentAtX`, given by Step 0:
  `HidingContraction.componentAtX_of_even`) moves onto `X`, each index `i` to `i / 2`
  (`HidingContraction.componentMap`, the library's `PresentedDiagram.relabelMap`), read for `A`
  (`HidingContraction.componentDiagram`). It is ray-injective and correct when the diagram is
  (`HidingContraction.componentDiagram_rayInjective`, `HidingContraction.componentDiagram_correct`),
  and saturated for `A` against `O(X)` when the diagram is saturated for `B` against `O(X ⊎ W)`
  (`HidingContraction.componentDiagram_saturated`): its labels are the diagram's
  (`HidingContraction.componentDiagram_portLabel`), and a label read at an odd index has no colour
  of `A` (`HidingContraction.componentDiagram_label_of_odd`). So it lies in a class of `X` for `A`
  (`HidingContraction.componentClass`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `HidingContraction.DualPredicateIso`, `HidingContraction.AEdgeIffLabelColour`,
  `HidingContraction.ComponentsStepZero` and `HidingContraction.ComponentLemma`.

**Source contract.** The paper defines the `A`-components of a diagram over `X ⊎ W` as "the
connected components of the subgraph of the edges whose labels have a colour in `A`" (before Def
`rigidity`); the library's diagrams read edges on the values, so the components here are those of
the edges dual for `A` (`DiagramOver.PartEdge`), the same edges under HA's hypotheses
(`HidingContraction.AEdgeIffLabelColour`, where one label with a colour of `A` gives both). Step 0
is the proof's "an `A`-edge of a diagram over `X ⊎ W` joins two vertices of `L`, since duality for
`A` needs a colour of `A` at both ends", for the components. Lemma 2.2 is the Contraction's first
paragraph: "`β` is a correct `A`-diagram over `L`, saturated relative to `O(X)`: its equations are
among those of `δ`, and a free port of `β` is either free in `δ`, and then dual for `B`, hence for
`A`, to no element of `O(X ⊎ W) ⊇ O(X)`, or attached in `δ` by an edge that is not an `A`-edge,
and then its label has no colour in `A`. [...] So `β` lies in a class `κ`."

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- `dualPredicate_iso`, `edge_values_rename`, `Dual.opposite_head`, `edge_values_across`, the port
  labels, and Lemma 2.2's ray-injectivity and correctness: none;
- the `A`-edges by label colours (`union_label_colour_of_value`, `union_dual_of_label_colour`,
  `union_dual_iff_label_colour`, `dualPredicate_iff_label_colour`): objective values and (W1) for
  `X`, `A` closed under `op` (not for `union_label_colour_of_value`), and `W` avoiding `A`;
  `union_dual_of_label_colour` uses only the instance half of (W1);
- Step 0 (`dualPredicate_ends_even` to `component_even_of_edge`, `componentAtX_of_even`): `W`
  avoiding `A`, only;
- `componentDiagram_label_of_odd`: (W1) for `X` and `W` avoiding `A`;
- Lemma 2.2's saturation and class (`componentDiagram_saturated`, `componentClass`): objective
  values and (W1) for `X`, `A` closed under `op`, `A ⊆ B`, and `W` avoiding `A`, besides the
  diagram's own ray-injectivity, correctness and saturation.

None uses `OpClosed B`, objective templates, or the objective values or (W1) of `W`.

**Not claimed.** The contraction itself (`EnrichedExecutionContraction`). That the class of a
component is independent of the presentation of the diagram it is read from. That every component
at stars of `X` has an even first vertex: `ComponentAtX` asks only that `X` and `X ⊎ W` have one
star at `i / 2` and `i`, which an odd `i` allows when `X` and `W` have one star there.

**Choices.** The `A`-edges are read on values, as the library's diagrams are, and their reading on
labels is a theorem. A component is moved onto `X` by `i ↦ i / 2`, under `ComponentAtX`, as the
library's `relabelMap` asks; Step 0 gives it at an even first vertex. In the case that
`ComponentAtX` allows at an odd index, the saturation argument still holds, as the label there,
read in `X`, has no colour of `A` (`componentDiagram_label_of_odd`). The targets take the
hypotheses one by one, so that each result's use of them shows.

**`Classical.choice`.** The library decides the walks along a part predicate classically
(`FiniteMultigraph.reachable`), so the decomposition into parts, and every result about a component,
depends on it; classes depend on it through the library's `SourceDiagram.correct2022`. These do
not: `DiagramOver.dualPredicate`, `DiagramOver.dualPredicate_iso`,
`DiagramOverIsomorphism.edge_values_rename`, `Dual.opposite_head`,
`EnrichedObject.union_label_colour_of_value`, `EnrichedObject.union_dual_of_label_colour`,
`EnrichedObject.union_dual_iff_label_colour`, `EnrichedObject.portLabel_leftPort`,
`EnrichedObject.portLabel_rightPort`, `EnrichedObject.edge_values_across`,
`EnrichedObject.dualPredicate_iff_label_colour`, `EnrichedObject.dualPredicate_ends_even`,
`EnrichedObject.dualPredicate_walk`, `HidingContraction.hidingParts`, and the targets
`HidingContraction.DualPredicateIso` and `HidingContraction.AEdgeIffLabelColour` with their proofs.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M3 of hiding
adequacy, #58 records 7540076431 and 7542623622).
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
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
            hg).diagram) ∧
        (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
            hg).diagram).correct2022 ∧
        X.SaturatedAt A (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
            hg).diagram) ∧
        ∃ κ : EnrichedClass X A, κ.val.val = sourceDiagramOf (presentedDiagramOver
          (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2) hg).diagram)

end HidingContraction

/-! ## The `A`-edges under isomorphisms -/

/-- At a ray, `rayTermAt` is the ray, at an equal index and position. -/
private theorem rayTermAt_of_eq {Φ : RawConstellation σ} {i j k : Nat} (r : IndexedRay Φ j)
    (hij : i = j) (hk : k = r.index.val) : Φ.rayTermAt i k = r.value := by
  subst hij hk
  exact RawConstellation.rayTermAt_eq r

namespace DiagramOverIsomorphism

variable {Ψ : Constellation σ} {S : Bool → Nat → Prop}

/-- **An isomorphism renames the rays of each edge**, up to reversal: corresponding ends are at one
star index and one position, and two raw presentations of one constellation differ by a renaming
at each index (`quotientOfRaw_eq_rename_at`). On one raw presentation the renamings are trivial
(`DiagramOverIsomorphism.edge_values`). -/
theorem edge_values_rename {δ ε : DiagramOver Ψ S} (h : DiagramOverIsomorphism δ ε)
    (e : Fin δ.graph.edgeCount) :
    ∃ ρ τ : VariablePermutation,
      ((ε.diagram.presentation.map.edge (h.edge.forward e)).left.value =
          Term.rename ρ.forward (δ.diagram.presentation.map.edge e).left.value ∧
        (ε.diagram.presentation.map.edge (h.edge.forward e)).right.value =
          Term.rename τ.forward (δ.diagram.presentation.map.edge e).right.value) ∨
      ((ε.diagram.presentation.map.edge (h.edge.forward e)).left.value =
          Term.rename ρ.forward (δ.diagram.presentation.map.edge e).right.value ∧
        (ε.diagram.presentation.map.edge (h.edge.forward e)).right.value =
          Term.rename τ.forward (δ.diagram.presentation.map.edge e).left.value) := by
  have hq : quotientOfRaw δ.raw = quotientOfRaw ε.raw := δ.identifies.trans ε.identifies.symm
  obtain ⟨ρ, hρ⟩ := quotientOfRaw_eq_rename_at hq
    (ε.diagram.presentation.map.edge (h.edge.forward e)).source
  obtain ⟨τ, hτ⟩ := quotientOfRaw_eq_rename_at hq
    (ε.diagram.presentation.map.edge (h.edge.forward e)).target
  have hl := IndexedRay.value_eq_rename hρ
    (ε.diagram.presentation.map.edge (h.edge.forward e)).left
  have hr := IndexedRay.value_eq_rename hτ
    (ε.diagram.presentation.map.edge (h.edge.forward e)).right
  have hs := δ.diagram.presentation.map.preservesSource e
  have ht := δ.diagram.presentation.map.preservesTarget e
  have hs' := ε.diagram.presentation.map.preservesSource (h.edge.forward e)
  have ht' := ε.diagram.presentation.map.preservesTarget (h.edge.forward e)
  refine ⟨ρ, τ, ?_⟩
  rcases h.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv1 : ε.graph.source (h.edge.forward e) = h.vertex.forward (δ.graph.source e) :=
      (congrArg RayPort.vertex h1).symm
    have hv2 : ε.graph.target (h.edge.forward e) = h.vertex.forward (δ.graph.target e) :=
      (congrArg RayPort.vertex h2).symm
    refine Or.inl
      ⟨hl.trans (congrArg _ (rayTermAt_of_eq _ ?_ (congrArg RayPort.position h1).symm)),
        hr.trans (congrArg _ (rayTermAt_of_eq _ ?_ (congrArg RayPort.position h2).symm))⟩
    · rw [hs', hv1, ← h.starLabel, hs]
    · rw [ht', hv2, ← h.starLabel, ht]
  · have hv1 : ε.graph.target (h.edge.forward e) = h.vertex.forward (δ.graph.source e) :=
      (congrArg RayPort.vertex h1).symm
    have hv2 : ε.graph.source (h.edge.forward e) = h.vertex.forward (δ.graph.target e) :=
      (congrArg RayPort.vertex h2).symm
    refine Or.inr
      ⟨hl.trans (congrArg _ (rayTermAt_of_eq _ ?_ (congrArg RayPort.position h2).symm)),
        hr.trans (congrArg _ (rayTermAt_of_eq _ ?_ (congrArg RayPort.position h1).symm))⟩
    · rw [hs', hv2, ← h.starLabel, ht]
    · rw [ht', hv1, ← h.starLabel, hs]

end DiagramOverIsomorphism

namespace DiagramOver

variable {Ψ : Constellation σ} {S : Bool → Nat → Prop}

/-- **Isomorphisms keep the edges dual for a selection**: they rename the rays of each edge, up to
reversal (`DiagramOverIsomorphism.edge_values_rename`), and duality is invariant under renaming
(`dual_rename_iff`) and symmetric (`Dual.symm`). No hypothesis. -/
theorem dualPredicate_iso (A : Bool → Nat → Prop) {δ ε : DiagramOver Ψ S}
    (h : DiagramOverIsomorphism δ ε) (e : Fin δ.graph.edgeCount) :
    (δ.dualPredicate A).inPart e ↔ (ε.dualPredicate A).inPart (h.edge.forward e) := by
  show Dual A _ _ ↔ Dual A _ _
  obtain ⟨ρ, τ, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ := h.edge_values_rename e
  · rw [hl, hr, dual_rename_iff]
  · rw [hl, hr, dual_rename_iff]
    exact ⟨Dual.symm, Dual.symm⟩

end DiagramOver

namespace HidingContraction

theorem dualPredicateIso : DualPredicateIso (σ := σ) := fun A _ _ h e =>
  DiagramOver.dualPredicate_iso A h e

end HidingContraction

/-! ## The paper's `A`-edges: by the colours of their labels -/

/-- **The partner of a ray with a colour at its head has the opposite colour at its head**: a
unifier of the two keeps heads, and `opposite` flips the colour at the head. -/
theorem Dual.opposite_head {S : Bool → Nat → Prop} {p : Bool} {f : Nat} {hf : σ.colourable f}
    {args : Fin (σ.arity f) → Term σ} {s : Term σ} (h : Dual S (.app (.colour p f hf) args) s) :
    ∃ args' : Fin (σ.arity f) → Term σ, s = .app (.colour (!p) f hf) args' := by
  obtain ⟨-, hs, θ, heq⟩ := h
  match s, hs, heq with
  | .var _, hs, _ => exact hs.elim
  | .app (.colour q g hg) args', _, heq =>
      injection heq with hhead
      injection hhead with h1 h2
      subst h2
      exact ⟨args', by rw [h1, Bool.not_not]⟩
  | .app (.plain g) _, _, heq =>
      injection heq with hhead
      cases hhead

namespace EnrichedObject

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop}

/-- **A ray of `X ⊎ W` whose value has a colour of `A` has a label with a colour of `A`**, for `X`
with objective values meeting (W1), when no colour of `A` occurs in `W`: the ray is at a star of
`X`, its value is a colour of `A` applied to plain arguments (`ObjectiveRay.selected_head`), and
(W1) gives its label that colour at its head. -/
theorem union_label_colour_of_value (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hW : W.Avoids A) {i : Nat} (r : IndexedRay (X.union W).values i)
    (h : HasSelectedColour A r.value) : HasSelectedColour A ((X.union W).label i r.index.val) := by
  rcases X.union_ray_cases W r with ⟨hi, r', hv, hpos⟩ | ⟨-, r', hv, -⟩
  · rw [X.union_label_of_even W hi, ← hpos]
    rw [← hv] at h
    obtain ⟨p, f, hf, args, heq, -, hp⟩ := (hobj r').selected_head h
    have hh := (hwl r').1
    rw [heq] at hh
    obtain ⟨hf', args', heq'⟩ := Term.eq_app_of_headColour hh.symm
    rw [heq']
    exact Or.inl hp
  · rw [← hv] at h
    exact ((hW.1 r').1 h).elim

/-- **Two rays of `X ⊎ W` dual for `B` are dual for `A` when the first one's label has a colour of
`A`**, for `X` with objective values meeting (W1), `A` closed under `op`, and no colour of `A` in
`W`. The first ray is at a star of `X` (`union_even_of_hasSelectedColour_label`); its value is an
instance of its label (W1), so it has the colour too, and it is a colour of `A` applied to plain
arguments (`ObjectiveRay.selected_head`). Its partner then has the opposite colour at its head
(`Dual.opposite_head`), which is in `A` as `A` is closed under `op`. Only the instance part of
(W1) is used. -/
theorem union_dual_of_label_colour (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hW : W.Avoids A) {i j : Nat} (r : IndexedRay (X.union W).values i)
    (s : IndexedRay (X.union W).values j) (hd : Dual B r.value s.value)
    (h : HasSelectedColour A ((X.union W).label i r.index.val)) : Dual A r.value s.value := by
  have hi := X.union_even_of_hasSelectedColour_label W hW r h
  rw [X.union_label_of_even W hi] at h
  obtain ⟨-, μ, hμ⟩ := hwl (r.relabel (X.values.disjointUnion_of_even W.values hi).symm)
  have hr : HasSelectedColour A r.value := by
    have h' := h.subst μ
    exact hμ ▸ h'
  obtain ⟨p, f, hf, args, heq, -, hp⟩ :=
    (hobj (r.relabel (X.values.disjointUnion_of_even W.values hi).symm)).selected_head hr
  have hd' : Dual B (.app (.colour p f hf) args) s.value := by
    rw [← heq]
    exact hd
  obtain ⟨args', hs⟩ := Dual.opposite_head hd'
  refine ⟨hr, ?_, hd.2.2⟩
  rw [hs]
  exact Or.inl (hA p f hp)

/-- **Two rays of `X ⊎ W` dual for `B` are dual for `A` exactly when the label of one of them has
a colour of `A`**, for `X` with objective values meeting (W1), `A` closed under `op`, and no colour
of `A` in `W`. -/
theorem union_dual_iff_label_colour (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hW : W.Avoids A) {i j : Nat} (r : IndexedRay (X.union W).values i)
    (s : IndexedRay (X.union W).values j) (hd : Dual B r.value s.value) :
    Dual A r.value s.value ↔ HasSelectedColour A ((X.union W).label i r.index.val) ∨
      HasSelectedColour A ((X.union W).label j s.index.val) := by
  constructor
  · intro h
    exact Or.inl (X.union_label_colour_of_value W hobj hwl hW r h.1)
  · rintro (h | h)
    · exact X.union_dual_of_label_colour W hobj hwl hA hW r s hd h
    · exact (X.union_dual_of_label_colour W hobj hwl hA hW s r hd.symm h).symm

/-- **The label at the left end of an edge**: the label of the edge's left ray. -/
theorem portLabel_leftPort {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (e : Fin δ.graph.edgeCount) :
    X.portLabel δ (δ.diagram.presentation.leftPort e) =
      X.label (δ.diagram.presentation.map.edge e).source
        (δ.diagram.presentation.map.edge e).left.index.val := by
  show X.label (δ.diagram.presentation.map.vertex (δ.graph.source e)) _ = _
  rw [← δ.diagram.presentation.map.preservesSource e]
  rfl

/-- **The label at the right end of an edge**: the label of the edge's right ray. -/
theorem portLabel_rightPort {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (e : Fin δ.graph.edgeCount) :
    X.portLabel δ (δ.diagram.presentation.rightPort e) =
      X.label (δ.diagram.presentation.map.edge e).target
        (δ.diagram.presentation.map.edge e).right.index.val := by
  show X.label (δ.diagram.presentation.map.vertex (δ.graph.target e)) _ = _
  rw [← δ.diagram.presentation.map.preservesTarget e]
  rfl

/-- **The rays of an edge of a diagram over the values are values, renamed**: the edge's two rays,
read on the values (`IndexedRay.across`), renamed by one permutation each (`valueDiagram_ray`). -/
theorem edge_values_across {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (e : Fin δ.graph.edgeCount) :
    ∃ ρ τ : VariablePermutation,
      (δ.diagram.presentation.map.edge e).left.value = Term.rename ρ.forward
        ((δ.diagram.presentation.map.edge e).left.across
          (shape_of_quotientOfRaw_eq δ.identifies)).value ∧
      (δ.diagram.presentation.map.edge e).right.value = Term.rename τ.forward
        ((δ.diagram.presentation.map.edge e).right.across
          (shape_of_quotientOfRaw_eq δ.identifies)).value := by
  obtain ⟨ρ, hρ⟩ := X.valueDiagram_ray δ (δ.diagram.presentation.map.edge e).source
  obtain ⟨τ, hτ⟩ := X.valueDiagram_ray δ (δ.diagram.presentation.map.edge e).target
  exact ⟨ρ, τ, (hρ _).trans (congrArg _ (RawConstellation.rayTermAt_eq
      ((δ.diagram.presentation.map.edge e).left.across (shape_of_quotientOfRaw_eq δ.identifies)))),
    (hτ _).trans (congrArg _ (RawConstellation.rayTermAt_eq
      ((δ.diagram.presentation.map.edge e).right.across (shape_of_quotientOfRaw_eq δ.identifies))))⟩

/-- **An edge of a diagram over `X ⊎ W` is dual for `A` exactly when the label at one of its ends
has a colour of `A`**, the paper's reading of the `A`-edges, for `X` with objective values meeting
(W1), `A` closed under `op`, and no colour of `A` in `W`: the edge's rays are renamed values
(`edge_values_across`), and renaming keeps duality (`dual_rename_iff`). Neither the objectivity
nor (W1) of `W` is used, nor any hypothesis on `B`. -/
theorem dualPredicate_iff_label_colour (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hW : W.Avoids A) (δ : DiagramOver (quotientOfRaw (X.union W).values) B)
    (e : Fin δ.graph.edgeCount) :
    (δ.dualPredicate A).inPart e ↔
      HasSelectedColour A ((X.union W).portLabel δ (δ.diagram.presentation.leftPort e)) ∨
        HasSelectedColour A ((X.union W).portLabel δ (δ.diagram.presentation.rightPort e)) := by
  obtain ⟨ρ, τ, hl, hr⟩ := (X.union W).edge_values_across δ e
  have hd := (δ.diagram.presentation.map.edge e).dual
  rw [hl, hr, dual_rename_iff] at hd
  rw [(X.union W).portLabel_leftPort δ e, (X.union W).portLabel_rightPort δ e]
  show Dual A _ _ ↔ _
  rw [hl, hr, dual_rename_iff]
  exact X.union_dual_iff_label_colour W hobj hwl hA hW _ _ hd

end EnrichedObject

namespace HidingContraction

theorem aEdgeIffLabelColour : AEdgeIffLabelColour (σ := σ) := fun X W _ _ δ e hobj hwl hA hW =>
  X.dualPredicate_iff_label_colour W hobj hwl hA hW δ e

end HidingContraction

/-! ## Step 0: the `A`-components with an edge lie at the stars of `X` -/

namespace EnrichedObject

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop}

/-- **An `A`-edge of a diagram over `X ⊎ W` joins two stars of `X`**, at even indices, when no
colour of `A` occurs in `W`: duality for `A` needs a colour of `A` at both ends
(`union_even_of_hasSelectedColour_diagram`). -/
theorem dualPredicate_ends_even (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {e : Fin δ.graph.edgeCount}
    (he : (δ.dualPredicate A).inPart e) :
    δ.diagram.presentation.map.vertex (δ.graph.source e) % 2 = 0 ∧
      δ.diagram.presentation.map.vertex (δ.graph.target e) % 2 = 0 := by
  rw [← δ.diagram.presentation.map.preservesSource e,
    ← δ.diagram.presentation.map.preservesTarget e]
  exact ⟨X.union_even_of_hasSelectedColour_diagram W hW δ _ he.1,
    X.union_even_of_hasSelectedColour_diagram W hW δ _ he.2.1⟩

/-- A walk along `A`-edges stays where it is, or joins two stars of `X`. -/
theorem dualPredicate_walk (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {u w : Fin δ.graph.vertexCount}
    (p : δ.graph.PWalk (δ.dualPredicate A).inPart u w) :
    u = w ∨ (δ.diagram.presentation.map.vertex u % 2 = 0 ∧
      δ.diagram.presentation.map.vertex w % 2 = 0) := by
  induction p with
  | refl v => exact Or.inl rfl
  | @step e he u v w adj _ ih =>
      have he' := X.dualPredicate_ends_even W hW δ he
      have hu : δ.diagram.presentation.map.vertex u % 2 = 0 := by
        rcases adj with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact he'.1
        · rw [h1]; exact he'.2
      have hv : δ.diagram.presentation.map.vertex v % 2 = 0 := by
        rcases adj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact he'.2
        · rw [h2]; exact he'.1
      rcases ih with h | h
      · exact Or.inr ⟨hu, h ▸ hv⟩
      · exact Or.inr ⟨hu, h.2⟩

/-- Two vertices of one `A`-component are equal, or both at stars of `X`. -/
theorem dualPredicate_partOf (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {v w : Fin δ.graph.vertexCount}
    (h : (δ.dualPredicate A).partOf v = (δ.dualPredicate A).partOf w) :
    v = w ∨ (δ.diagram.presentation.map.vertex v % 2 = 0 ∧
      δ.diagram.presentation.map.vertex w % 2 = 0) :=
  X.dualPredicate_walk W hW δ (FiniteMultigraph.component_eq_iff.mp h)

/-- **An `A`-component whose first vertex is at a star of `X` lies at stars of `X`.** -/
theorem component_even (hW : W.Avoids A) (δ : DiagramOver (quotientOfRaw (X.union W).values) B)
    {k : Fin (δ.dualPredicate A).partCount}
    (hk : δ.diagram.presentation.map.vertex
      ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 0)
    (a : Fin ((δ.dualPredicate A).partVertices k).length) :
    δ.diagram.presentation.map.vertex ((δ.dualPredicate A).partVertex k a) % 2 = 0 := by
  rcases X.dualPredicate_partOf W hW δ
      (((δ.dualPredicate A).partOf_partVertex k ((δ.dualPredicate A).firstLocal k)).trans
        ((δ.dualPredicate A).partOf_partVertex k a).symm) with h | h
  · rw [← h]
    exact hk
  · exact h.2

/-- **An `A`-component whose first vertex is at a star of `W` is that vertex.** -/
theorem component_odd_vertex (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {k : Fin (δ.dualPredicate A).partCount}
    (hk : δ.diagram.presentation.map.vertex
      ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 1)
    (a : Fin ((δ.dualPredicate A).partVertices k).length) :
    (δ.dualPredicate A).partVertex k a =
      (δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k) := by
  rcases X.dualPredicate_partOf W hW δ (((δ.dualPredicate A).partOf_partVertex k a).trans
      ((δ.dualPredicate A).partOf_partVertex k ((δ.dualPredicate A).firstLocal k)).symm) with h | h
  · exact h
  · omega

/-- **It has one vertex.** -/
theorem component_odd_vertexCount (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {k : Fin (δ.dualPredicate A).partCount}
    (hk : δ.diagram.presentation.map.vertex
      ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 1) :
    ((δ.dualPredicate A).partVertices k).length = 1 := by
  have hpos := (δ.dualPredicate A).partVertices_length_pos k
  rcases Nat.lt_or_ge 1 ((δ.dualPredicate A).partVertices k).length with h | h
  · have heq := (δ.dualPredicate A).partVertex_injective k
      (X.component_odd_vertex W hW δ hk ⟨1, h⟩)
    have hv : (1 : Nat) = 0 := congrArg Fin.val heq
    exact absurd hv (by decide)
  · omega

/-- **And no edge**: an `A`-edge joins two stars of `X`. -/
theorem component_odd_edgeCount (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {k : Fin (δ.dualPredicate A).partCount}
    (hk : δ.diagram.presentation.map.vertex
      ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k)) % 2 = 1) :
    ((δ.dualPredicate A).partEdges k).length = 0 := by
  rcases hl : (δ.dualPredicate A).partEdges k with _ | ⟨e, l⟩
  · rfl
  · exfalso
    have he : e ∈ (δ.dualPredicate A).partEdges k := by
      rw [hl]
      exact List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨hp, hsrc⟩ := FiniteMultigraph.mem_componentEdges.mp he
    have hmem : δ.graph.source e ∈ (δ.dualPredicate A).partVertices k :=
      FiniteMultigraph.mem_componentVertices.mpr hsrc
    have h0 := X.component_odd_vertex W hW δ hk ((δ.dualPredicate A).localIn k _ hmem)
    rw [(δ.dualPredicate A).partVertex_localIn] at h0
    have h1 := (X.dualPredicate_ends_even W hW δ hp).1
    rw [h0] at h1
    omega

/-- **An `A`-component with an edge lies at stars of `X`.** -/
theorem component_even_of_edge (hW : W.Avoids A)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {k : Fin (δ.dualPredicate A).partCount}
    (hk : ((δ.dualPredicate A).partEdges k).length ≠ 0)
    (a : Fin ((δ.dualPredicate A).partVertices k).length) :
    δ.diagram.presentation.map.vertex ((δ.dualPredicate A).partVertex k a) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (δ.diagram.presentation.map.vertex
    ((δ.dualPredicate A).partVertex k ((δ.dualPredicate A).firstLocal k))) with h | h
  · exact X.component_even W hW δ h a
  · exact absurd (X.component_odd_edgeCount W hW δ h) hk

end EnrichedObject

namespace HidingContraction

/-- Step 0 uses only that no colour of `A` occurs in `W`. -/
theorem componentsStepZero : ComponentsStepZero (σ := σ) := fun X W _ _ δ hW =>
  ⟨fun _ a hk => X.component_even W hW δ hk a,
    fun _ hk => ⟨X.component_odd_vertexCount W hW δ hk, X.component_odd_edgeCount W hW δ hk⟩,
    fun _ a hk => X.component_even_of_edge W hW δ hk a⟩

/-! ## Lemma 2.2: an `A`-component at the stars of `X` is a class of `X` for `A` -/

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop}
  (δ : PresentedDiagram (X.union W).values B)

/-- **Component `k` lies at stars of `X`**: its labels are even, so `X` has at `i / 2` the star
that `X ⊎ W` has at `i`. -/
abbrev ComponentAtX (k : Fin (hidingParts A δ).partCount) : Prop :=
  ∀ v, X.values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
    (X.union W).values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v)

/-- **A component whose first vertex is at a star of `X` lies at stars of `X`**, when no colour of
`A` occurs in `W` (Step 0). -/
theorem componentAtX_of_even (hW : W.Avoids A) {k : Fin (hidingParts A δ).partCount}
    (hk : δ.presentation.map.vertex
      ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k)) % 2 = 0) :
    ComponentAtX X W δ k := fun a =>
  (RawConstellation.disjointUnion_of_even X.values W.values
    (X.component_even W hW (presentedDiagramOver δ) hk a)).symm

/-- **The map that moves component `k` onto `X`**: each label `i`, even, to `i / 2`
(`PresentedDiagram.relabelMap`). -/
noncomputable def componentMap (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k) :
    ((hidingParts A δ).decompositionPart k).PortMap X.values A :=
  ((hidingParts A δ).decompositionPart k).relabelMap (· / 2) hg

/-- **Component `k`, over `X`, for `A`**: the part, relabelled by `componentMap`. For M5. -/
noncomputable def componentDiagram (k : Fin (hidingParts A δ).partCount)
    (hg : ComponentAtX X W δ k) : PresentedDiagram X.values A :=
  (componentMap X W δ k hg).diagram

/-- **A component is ray-injective** when the diagram is. No hypothesis. -/
theorem componentDiagram_rayInjective (hi : DiagramRayInjective (presentedDiagramOver δ))
    (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k) :
    DiagramRayInjective (presentedDiagramOver (componentDiagram X W δ k hg)) :=
  (componentMap X W δ k hg).rayInjective_iff.mpr
    ((hidingParts A δ).decompositionPart_rayInjective hi k)

/-- **A component is correct** when the diagram is: "its equations are among those of `δ`"
(`PartPredicate.decompositionPart_correct`). No hypothesis. -/
theorem componentDiagram_correct (hc : (presentedDiagramOver δ).correct2022)
    (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k) :
    (presentedDiagramOver (componentDiagram X W δ k hg)).correct2022 :=
  ((componentMap X W δ k hg).correct_iff fun _ _ => Iff.rfl).mpr
    ((hidingParts A δ).decompositionPart_correct hc k)

/-- **The label at a port of a component at a star of `X`, over `X`, is the label at the port in
the diagram, over `X ⊎ W`** (`union_label_of_even`). -/
theorem componentDiagram_portLabel (k : Fin (hidingParts A δ).partCount)
    (hg : ComponentAtX X W δ k) (p : RayPort ((hidingParts A δ).partGraph k))
    (h : δ.presentation.map.vertex ((hidingParts A δ).partVertex k p.vertex) % 2 = 0) :
    X.portLabel (presentedDiagramOver (componentDiagram X W δ k hg)) p =
      (X.union W).portLabel (presentedDiagramOver δ) ((hidingParts A δ).liftPort k p) := by
  show X.label (δ.presentation.map.vertex ((hidingParts A δ).partVertex k p.vertex) / 2)
      p.position = (X.union W).label (δ.presentation.map.vertex
        ((hidingParts A δ).partVertex k p.vertex)) p.position
  rw [X.union_label_of_even W h]

/-- **At a port of a vertex at a star of `W`, moved onto the equal star of `X`, the label of `X`
has no colour of `A`**, for `X` meeting (W1), when no colour of `A` occurs in `W`: the value there
is a value of `W`, with no colour of `A`, and it is an instance of the label. This is the case of a
component at an odd index that `ComponentAtX` allows when `X` and `W` have one star there. -/
theorem componentDiagram_label_of_odd (hwl : X.WellLabelled) (hW : W.Avoids A)
    (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k)
    (p : RayPort (presentedDiagramOver (componentDiagram X W δ k hg)).graph)
    (hp : PortAvailable (presentedDiagramOver (componentDiagram X W δ k hg)) p)
    (h : ((hidingParts A δ).decompositionPart k).presentation.map.vertex p.vertex % 2 = 1) :
    ¬ HasSelectedColour A
      (X.portLabel (presentedDiagramOver (componentDiagram X W δ k hg)) p) := by
  obtain ⟨r, hr⟩ : ∃ r : IndexedRay X.values
      ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex
        p.vertex),
      r.index.val = p.position :=
    (presentedDiagramOver (componentDiagram X W δ k hg)).rawRayAtAvailablePort p hp
  have hv : W.values
      ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex
        p.vertex) = X.values
      ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex
        p.vertex) :=
    ((hg p.vertex).trans (RawConstellation.disjointUnion_of_odd X.values W.values h)).symm
  obtain ⟨-, μ, hμ⟩ := hwl r
  intro hc
  have hr' : HasSelectedColour A r.value := by
    rw [← hμ, hr]
    exact hc.subst μ
  exact (hW.1 (r.relabel hv)).1 hr'

/-- **Lemma 2.2, saturation: a component is saturated for `A` against `O(X)`** when the diagram
is saturated for `B` against `O(X ⊎ W)`, for `X` with objective values meeting (W1), `A` closed
under `op` and contained in `B`, and no colour of `A` in `W`. A free port of the component is free
in the diagram, and then dual for `B`, hence for `A` (`Dual.mono`), to no element of
`O(X ⊎ W) ⊇ O(X)` (`obligation_union_iff`); or it is attached in the diagram by an edge that is
not an `A`-edge, and then its label has no colour of `A` (`dualPredicate_iff_label_colour`), which
duality for `A` needs. A port at a star of `W` (`componentDiagram_label_of_odd`) has none either. -/
theorem componentDiagram_saturated (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hAB : ∀ p f, A p f → B p f) (hW : W.Avoids A)
    (hs : (X.union W).SaturatedAt B (presentedDiagramOver δ))
    (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k) :
    X.SaturatedAt A (presentedDiagramOver (componentDiagram X W δ k hg)) := by
  intro p hp t ht hd
  have hfree : FreePort ((hidingParts A δ).decompositionPartOver k) p :=
    ((componentMap X W δ k hg).freePort_iff p).mp hp
  obtain ⟨havail, hnot⟩ := ((hidingParts A δ).decompositionPart_freePort_iff k p).mp hfree
  rcases Nat.mod_two_eq_zero_or_one
      (δ.presentation.map.vertex ((hidingParts A δ).partVertex k p.vertex)) with h | h
  · rw [componentDiagram_portLabel X W δ k hg p h] at hd
    by_cases hinc : PortIncident (presentedDiagramOver δ) ((hidingParts A δ).liftPort k p)
    · obtain ⟨e, he⟩ := hinc
      have hne := hnot e he
      rw [X.dualPredicate_iff_label_colour W hobj hwl hA hW] at hne
      rcases he with he | he
      · exact hne (Or.inl (by rw [he]; exact hd.1))
      · exact hne (Or.inr (by rw [he]; exact hd.1))
    · exact hs _ ⟨havail, hinc⟩ t ((X.obligation_union_iff W).mpr (Or.inl ht)) (Dual.mono hAB hd)
  · exact componentDiagram_label_of_odd X W δ hwl hW k hg p hp.1 h hd.1

/-- **Lemma 2.2: an `A`-component at the stars of `X`, moved onto `X` and read for `A`, lies in a
class of `X` for `A`**: it is ray-injective and correct when the diagram is, and saturated against
`O(X)` (`componentDiagram_saturated`). For M5: the class of component `k`. -/
noncomputable def componentClass (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hAB : ∀ p f, A p f → B p f) (hW : W.Avoids A)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
    (hs : (X.union W).SaturatedAt B (presentedDiagramOver δ))
    (k : Fin (hidingParts A δ).partCount) (hg : ComponentAtX X W δ k) : EnrichedClass X A :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (componentDiagram X W δ k hg)),
      componentDiagram_rayInjective X W δ hi k hg⟩,
    componentDiagram_saturated X W δ hobj hwl hA hAB hW hs k hg,
    componentDiagram_correct X W δ hc k hg⟩

theorem componentLemma : ComponentLemma (σ := σ) :=
  fun X W _ _ δ k hg hobj hwl hA hAB hW hi hc hs =>
    ⟨componentDiagram_rayInjective X W δ hi k hg, componentDiagram_correct X W δ hc k hg,
      componentDiagram_saturated X W δ hobj hwl hA hAB hW hs k hg,
      componentClass X W δ hobj hwl hA hAB hW hi hc hs k hg, rfl⟩

end HidingContraction

end TranscendentalSyntax.SourceStellar
