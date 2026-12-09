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
        (δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k)) % 2 = 0 →
          ∀ hg : ∀ v,
            X.values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
              (X.union W).values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v),
          ∃ κ : EnrichedClass X A, κ.val.val = sourceDiagramOf (presentedDiagramOver
              (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
                hg).diagram) ∧
            c.occurrence.val = 2 * κ.val.val.natCode)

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
    ¬ HasSelectedColour A (X.portLabel (presentedDiagramOver (componentDiagram X W δ k hg)) p) := by
  obtain ⟨r, hr⟩ : ∃ r : IndexedRay X.values
      ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex p.vertex),
      r.index.val = p.position :=
    (presentedDiagramOver (componentDiagram X W δ k hg)).rawRayAtAvailablePort p hp
  have hv : W.values ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex
      p.vertex) = X.values ((presentedDiagramOver (componentDiagram X W δ k hg)).diagram.presentation.map.vertex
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

/-! ## Contracting the parts of a diagram to stars

The contraction of T1 (`StagedExecutionContraction`, PR 590), for any part predicate and any
contracted stars of its parts: a diagram `δ` over `R`, its parts for `S₀`, and for each part a
contracted star in `V` (`ContractedStar`) give a diagram over `V` for `S` with one vertex per part
and one edge per link, each link attached at the positions of the contracted stars that the
variants give its ends. The proofs are T1's, with the staged parts and stars made parameters. -/

namespace PartContraction

variable {R V : RawConstellation σ} {S S₀ : Bool → Nat → Prop} {δ : PresentedDiagram R S}
  {P : (presentedDiagramOver δ).PartPredicate S₀}

/-! ### The contracted stars -/

section Stars

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)

/-- **The ray positions of a contracted star are the free ports of its part.** For M5. -/
noncomputable def contractedPort (k : Fin P.partCount) :
    IndexBijection (Fin (V.starAt (c k).occurrence).1) {p // FreePort (P.decompositionPartOver k) p} :=
  (c k).variant.rays.trans (P.decompositionPartOver k).freePortOrder

/-- **The ray at a position, renamed by the variant, is the free ray of the part there with the
part's principal solution substituted.** -/
theorem contractedPort_value (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    Term.rename (c k).variant.permutation.forward ((V.starAt (c k).occurrence).2 z) =
      Term.subst (fun x => ((c k).solution.substitution
          ((contractedPort c k).forward z).val.vertex x).toSource (ScopeCode.forFin _))
        ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value :=
  ((c k).variant.maps z).trans (SourceDualDescent.toSource_subst_fromTerm _ _ _ _)

/-- **The ray of a contracted star at a position**: the free ray of the part there, under the
part's principal solution, reified and renamed back by the variant. -/
theorem contractedStar_value (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    (V.starAt (c k).occurrence).2 z =
      Term.rename (c k).variant.permutation.backward
        ((ScopedTerm.subst (c k).solution.substitution
          (ScopedTerm.fromTerm ((contractedPort c k).forward z).val.vertex
            ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value)).toSource
          (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)) :=
  (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _)
    ((contractedPort_value c k z).trans (SourceDualDescent.toSource_subst_fromTerm
      (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)
      (c k).solution.substitution ((contractedPort c k).forward z).val.vertex
      ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value).symm))

end Stars

/-! ### The ends of the links -/

section Links

variable (P)

/-- The vertex of `δ` at an end of link `j`: its source end (`true`) or its target end
(`false`). -/
noncomputable abbrev linkEndVertex (j : Fin P.links.length) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source (P.linkAt j)) (δ.presentation.graph.target (P.linkAt j))

/-- The ray of `δ` at an end of a link, at its vertex. -/
noncomputable def linkEndRay (j : Fin P.links.length) :
    (b : Bool) → IndexedRay R (δ.presentation.map.vertex (linkEndVertex P j b))
  | true => (δ.presentation.map.edge (P.linkAt j)).left.castOcc
      (δ.presentation.map.preservesSource _)
  | false => (δ.presentation.map.edge (P.linkAt j)).right.castOcc
      (δ.presentation.map.preservesTarget _)

/-- The port of `δ` at an end of a link. -/
theorem linkEndPort (j : Fin P.links.length) (b : Bool) :
    cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) =
      ⟨linkEndVertex P j b, (linkEndRay P j b).index.val⟩ := by
  cases b <;> rfl

/-- The part at an end of a link. -/
noncomputable abbrev linkEndPart (j : Fin P.links.length) (b : Bool) : Fin P.partCount :=
  P.partOf (linkEndVertex P j b)

/-- The port of a part at an end of a link. -/
noncomputable def linkEndLocal (j : Fin P.links.length) (b : Bool) :
    RayPort (P.partGraph (linkEndPart P j b)) :=
  ⟨P.localVertex (linkEndVertex P j b), (linkEndRay P j b).index.val⟩

/-- Lifted to `δ`, it is the end's port. -/
theorem liftPort_linkEndLocal (j : Fin P.links.length) (b : Bool) :
    P.liftPort (linkEndPart P j b) (linkEndLocal P j b) =
      cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) :=
  (show P.liftPort (linkEndPart P j b) (linkEndLocal P j b) =
      ⟨linkEndVertex P j b, (linkEndRay P j b).index.val⟩ from
    RayPort.ext (P.partVertex_localVertex _) rfl).trans (linkEndPort P j b).symm

/-- The link uses the end's port. -/
theorem linkAt_usedBy (j : Fin P.links.length) (b : Bool) :
    PortUsedBy (presentedDiagramOver δ)
      (cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)))
      (P.linkAt j) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **An end of a link is a free port of its part**: it is available, and only the link uses
it, by ray-injectivity, and the link is not an edge of a part. -/
theorem linkEndLocal_free (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    FreePort (P.decompositionPartOver (linkEndPart P j b)) (linkEndLocal P j b) := by
  refine (P.decompositionPart_freePort_iff _ _).mpr ⟨?_, ?_⟩
  · rw [liftPort_linkEndLocal, linkEndPort]
    exact portAvailable_of_ray _ _ (linkEndRay P j b) rfl
  · intro e he
    rw [liftPort_linkEndLocal] at he
    have heq : e = P.linkAt j := hi _ e _ he (linkAt_usedBy P j b)
    rw [heq]
    exact P.not_partEdge_linkAt j

/-- The free port of a part at an end of a link. -/
noncomputable abbrev linkEndFree (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    {p // FreePort (P.decompositionPartOver (linkEndPart P j b)) p} :=
  ⟨linkEndLocal P j b, linkEndLocal_free P hi j b⟩

/-- The ray of `δ` at an end of a link, at its part's vertex. -/
noncomputable def linkEndSource (j : Fin P.links.length) (b : Bool) :
    IndexedRay R ((P.decompositionPartOver (linkEndPart P j b)).diagram.presentation.map.vertex
      (linkEndLocal P j b).vertex) :=
  (linkEndRay P j b).castOcc
    (congrArg δ.presentation.map.vertex (P.partVertex_localVertex _).symm)

/-- The free ray at an end of a link is the link's ray there. -/
theorem freeRay_linkEnd (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    ((P.decompositionPartOver (linkEndPart P j b)).freeRay (linkEndFree P hi j b)).value =
      (linkEndRay P j b).value :=
  IndexedRay.value_eq_of_position _ (linkEndSource P j b)
    (((P.decompositionPartOver (linkEndPart P j b)).freeRay_index (linkEndFree P hi j b)).trans rfl)

/-- The rays of `δ` at the two ends of a link are dual. -/
theorem linkEnd_dual (j : Fin P.links.length) :
    Dual S (linkEndRay P j true).value (linkEndRay P j false).value :=
  (δ.presentation.map.edge (P.linkAt j)).dual

variable {P} (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- The position of an end of a link in the contracted star of its part. For M5. -/
noncomputable def linkEndPos (j : Fin P.links.length) (b : Bool) :
    Fin (V.starAt (c (linkEndPart P j b)).occurrence).1 :=
  (contractedPort c (linkEndPart P j b)).backward (linkEndFree P hi j b)

/-- **The ray of `V` at an end of a link is the link's ray there**, with the part's principal
solution substituted, as plain terms, and renamed back by the variant. -/
theorem linkEnd_value_subst (j : Fin P.links.length) (b : Bool) :
    (V.rayAt _ (linkEndPos c hi j b)).value =
      Term.rename (c (linkEndPart P j b)).variant.permutation.backward
        (Term.subst (fun x => ((c (linkEndPart P j b)).solution.substitution
          (linkEndLocal P j b).vertex x).toSource (ScopeCode.forFin _)) (linkEndRay P j b).value) := by
  have hv := contractedPort_value c (linkEndPart P j b) (linkEndPos c hi j b)
  have hp : (contractedPort c (linkEndPart P j b)).forward (linkEndPos c hi j b) =
      linkEndFree P hi j b :=
    (contractedPort c (linkEndPart P j b)).rightInv _
  rw [hp, freeRay_linkEnd] at hv
  exact (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _) hv)

/-- Without colours, the same: the link's ray without colours, tagged at its part's vertex,
under the part's principal solution, reified and renamed back. -/
theorem linkEnd_underlying (j : Fin P.links.length) (b : Bool) :
    Term.underlying (V.rayAt _ (linkEndPos c hi j b)).value =
      Term.rename (c (linkEndPart P j b)).variant.permutation.backward
        ((ScopedTerm.subst (c (linkEndPart P j b)).solution.substitution
          (ScopedTerm.fromTerm (ι := Fin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount)
            (linkEndLocal P j b).vertex (Term.underlying (linkEndRay P j b).value))).toSource
          (ScopeCode.forFin _)) := by
  let u := (c (linkEndPart P j b)).solution
  let cd := ScopeCode.forFin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount
  let a : Fin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount :=
    (linkEndLocal P j b).vertex
  let r := (linkEndRay P j b).value
  have hray := (linkEnd_value_subst c hi j b).trans (congrArg
    (Term.rename (c (linkEndPart P j b)).variant.permutation.backward)
    (SourceDualDescent.toSource_subst_fromTerm cd u.substitution a r).symm)
  exact (congrArg Term.underlying hray).trans ((Term.underlying_rename _ _).trans
    (congrArg (Term.rename _) ((ScopedTerm.toSource_underlying cd _).trans
      (congrArg (ScopedTerm.toSource cd)
        ((ScopedTerm.underlying_subst_plain _ u.plain_substitution _).trans
          (congrArg (ScopedTerm.subst u.substitution)
            (ScopedTerm.fromTerm_underlying a r).symm))))))

end Links

/-! ### One solution at every link (F2) -/

section Solutions

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- **A solution of `δ`, carried to the contracted stars** (F2). A solution `θ` of `δ`, followed
by `κ` into a finite scope and moved to a part, solves the part's equations, so it factors through
the part's principal solution (`ScopedEquation.PrincipalFamilySolution.factor_substAcross`); the
factors, read through the variants of the contracted stars, give `τ`. -/
theorem exists_contractedSolution
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n)) :
    ∃ τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n),
      ∀ (k : Fin P.partCount) (a : Fin (P.decompositionPartOver k).graph.vertexCount) (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (c k).variant.permutation.backward
            ((ScopedTerm.subst (c k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm (P.partVertex k a) t)) := by
  let ζ : (k : Fin P.partCount) → Fin (P.decompositionPartOver k).graph.vertexCount →
      Nat → ScopedTerm σ (Fin n) :=
    fun k a x => ScopedTerm.substAcross κ (θ (P.partVertex k a) x)
  have hζ : ∀ k (f : Fin (P.decompositionPartOver k).graph.edgeCount),
      ScopedTerm.substAcross (ζ k) ((P.decompositionPartOver k).underlyingEquation f).lhs =
        ScopedTerm.substAcross (ζ k) ((P.decompositionPartOver k).underlyingEquation f).rhs := by
    intro k f
    let e := P.partEdgeAt k f
    let L := Term.underlying (δ.presentation.map.edge e).left.value
    let R' := Term.underlying (δ.presentation.map.edge e).right.value
    exact ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        (P.partVertex_source k f))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) R').trans
          (congrArg
            (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R')))
            (P.partVertex_target k f))).symm)
  have hfactor : ∀ k, ∃ ρ : Fin (P.decompositionPartOver k).graph.vertexCount → Nat →
      ScopedTerm σ (Fin n),
      ∀ v x, ζ k v x = ScopedTerm.substAcross ρ ((c k).solution.substitution v x) :=
    fun k => (c k).solution.factor_substAcross (P.firstLocal k) (ζ k) (hζ k)
  let ρ := fun k => Classical.choose (hfactor k)
  have hρ : ∀ k v x, ζ k v x = ScopedTerm.substAcross (ρ k) ((c k).solution.substitution v x) :=
    fun k => Classical.choose_spec (hfactor k)
  let dec := fun k (z : Nat) => ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
    (P.partVertices_length_pos k) ((c k).variant.permutation.forward z)
  let τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n) := fun k z => ρ k (dec k z).1 (dec k z).2
  refine ⟨τ, fun k a t => ?_⟩
  have hfun : (fun (b : Fin (P.decompositionPartOver k).graph.vertexCount) y =>
      τ k ((c k).variant.permutation.backward
        ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y))) = ρ k := by
    funext b y
    show ρ k (ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
          (P.partVertices_length_pos k)
          ((c k).variant.permutation.forward ((c k).variant.permutation.backward
            ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y)))).1
        (ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
          (P.partVertices_length_pos k)
          ((c k).variant.permutation.forward ((c k).variant.permutation.backward
            ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y)))).2 =
        ρ k b y
    rw [(c k).variant.permutation.rightInv,
      ScopeCode.forFinDecode_encode (P.decompositionPartOver k).graph.vertexCount
        (P.partVertices_length_pos k)]
  have hfun' : (fun v x => ScopedTerm.substAcross (ρ k) ((c k).solution.substitution v x)) =
      ζ k := by
    funext v x
    exact (hρ k v x).symm
  rw [ScopedTerm.substAcross_fromTerm_rename_toSource, hfun, ScopedTerm.substAcross_comp, hfun']
  exact ScopedTerm.substAcross_fromTerm_of_eq (ζ k) a θ (P.partVertex k a) κ (fun _ => rfl) t

/-- **The carried solution solves every link**: a family `τ` with the property of
`exists_contractedSolution`, for a solution `θ` of `δ`, unifies the underlying rays of `V` at the
two ends of every link (`linkEnd_underlying`), in any finite scope. -/
theorem contractedSolution_solves
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n))
    (τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n))
    (hτ : ∀ (k : Fin P.partCount) (a : Fin (P.decompositionPartOver k).graph.vertexCount)
        (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (c k).variant.permutation.backward
            ((ScopedTerm.subst (c k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm (P.partVertex k a) t)))
    (j : Fin P.links.length) :
    ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j true) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j true)).value)) =
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j false) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j false)).value)) := by
  have side : ∀ b : Bool,
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j b) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j b)).value)) =
        ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm (linkEndVertex P j b)
          (Term.underlying (linkEndRay P j b).value))) := fun b =>
    (congrArg (fun T => ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j b) T))
      (linkEnd_underlying c hi j b)).trans
      ((hτ (linkEndPart P j b) (linkEndLocal P j b).vertex
        (Term.underlying (linkEndRay P j b).value)).trans
        (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ
          (ScopedTerm.fromTerm v (Term.underlying (linkEndRay P j b).value))))
          (P.partVertex_localVertex _)))
  exact (side true).trans ((congrArg (ScopedTerm.substAcross κ) (hθ (P.linkAt j))).trans
    (side false).symm)

/-- **One solution at every link**: a solution of `δ`, carried to the contracted stars
(`exists_contractedSolution`), unifies the underlying rays at the two ends of every link
(`contractedSolution_solves`). -/
theorem exists_linkSolution (hc : (presentedDiagramOver δ).correct2022) :
    ∃ τ : Fin P.partCount → Nat → ScopedTerm σ (Fin P.partCount),
      ∀ j : Fin P.links.length,
        ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart P j true) (Term.underlying
            (V.rayAt _ (linkEndPos c hi j true)).value)) =
          ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart P j false) (Term.underlying
            (V.rayAt _ (linkEndPos c hi j false)).value)) := by
  obtain ⟨θ, hθ⟩ := hc
  have hm : 0 < P.partCount := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (P.partOf ⟨0, δ.connected.1⟩).isLt
  let κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount) :=
    fun _ y => .var ⟨0, hm⟩ y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution c θ hθ κ
  exact ⟨τ, fun j => (ScopedTerm.substAcross_sameScope τ _).symm.trans
    ((contractedSolution_solves c hi θ hθ κ τ hτ j).trans
      (ScopedTerm.substAcross_sameScope τ _))⟩

/-- **The rays of `V` at the two ends of a link are dual**, with `R` objective: they are plain
instances of the link's rays, renamed (`linkEnd_value_subst`), which are a colour and its opposite
applied to plain arguments (`ObjectiveRay.dual_prefix`), and one solution unifies their underlying
terms (`exists_linkSolution`, `dual_prefix_of_erased_instances`). -/
theorem contractionEdge_dual (hc : (presentedDiagramOver δ).correct2022) (hobj : R.Objective)
    (j : Fin P.links.length) :
    Dual S (V.rayAt _ (linkEndPos c hi j true)).value (V.rayAt _ (linkEndPos c hi j false)).value := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution c hi hc
  obtain ⟨pol, f, hf, u, v, hu, hv, hpu, hpv, hp, hn⟩ :=
    ObjectiveRay.dual_prefix (hobj (linkEndRay P j true)) (hobj (linkEndRay P j false))
      (linkEnd_dual P j)
  have hlink := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) (hτ j)
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm,
    linkEnd_value_subst c hi j true, linkEnd_value_subst c hi j false, hu, hv] at hlink
  rw [linkEnd_value_subst c hi j true, linkEnd_value_subst c hi j false, hu, hv]
  refine dual_prefix_of_erased_instances S pol f hf _ _ ?_ ?_ hp hn _ _ hlink
  · exact fun i => ((hpu i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _ ((c _).solution.plain_substitution _ x)).rename _
  · exact fun i => ((hpv i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _ ((c _).solution.plain_substitution _ x)).rename _

end Solutions

/-! ### The contraction -/

section Contraction

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- The edge of the contraction at a link. -/
noncomputable def contractionEdge (j : Fin P.links.length) : DependencyEdge V S where
  source := (c (linkEndPart P j true)).occurrence.val
  target := (c (linkEndPart P j false)).occurrence.val
  left := V.rayAt _ (linkEndPos c hi j true)
  right := V.rayAt _ (linkEndPos c hi j false)
  dual := contractionEdge_dual c hi hc hobj j

variable (P) in
/-- The skeleton of the decomposition: one vertex per part, one edge per link. -/
noncomputable abbrev contractionGraph : FiniteMultigraph :=
  (P.decompositionData mono).skeleton

/-- **The contraction's map into `V`**: each part to the occurrence of its contracted star, each
link to its edge. -/
noncomputable def contractionHomomorphism :
    GraphHomomorphism V S (contractionGraph P mono) where
  vertex k := (c k).occurrence.val
  vertexDefined k := (c k).occurrence.property
  edge j := contractionEdge c hi hc hobj j
  preservesSource _ := rfl
  preservesTarget _ := rfl

/-- The contraction's presentation. -/
noncomputable def contractionDiagramPresentation : DiagramPresentation V S :=
  ⟨contractionGraph P mono, contractionHomomorphism c hi hc hobj mono⟩

/-- The ports of the contraction at the ends of a link: the positions of the link's ends in the
contracted stars of their parts. For M5. -/
theorem contraction_port (j : Fin P.links.length) (b : Bool) :
    cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
      ⟨linkEndPart P j b, (linkEndPos c hi j b).val⟩ := by
  cases b <;> rfl

/-- The port of `δ` at a position of a contracted star: the free port of the part that the
position corresponds to (`contractedPort`), lifted to `δ`. -/
noncomputable def positionOrigin (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    RayPort δ.presentation.graph :=
  P.liftPort k ((contractedPort c k).forward z).val

/-- **The port of `δ` a port of the contraction comes from**: `positionOrigin` at the positions
of the contracted star, and a dummy port at the first vertex of the part elsewhere. For M5. -/
noncomputable def portOrigin (k : Fin P.partCount) (z : Nat) : RayPort δ.presentation.graph :=
  if hz : z < (V.starAt (c k).occurrence).1 then positionOrigin c k ⟨z, hz⟩
  else ⟨P.partVertex k (P.firstLocal k), z⟩

/-- At a position of the contracted star, `portOrigin` is `positionOrigin`. -/
theorem portOrigin_of_lt (k : Fin P.partCount) {z : Nat} (hz : z < (V.starAt (c k).occurrence).1) :
    portOrigin c k z = positionOrigin c k ⟨z, hz⟩ := by
  unfold portOrigin
  exact dite_eq_left hz

/-- The port of `δ` an end of a link of the contraction comes from is the link's end. -/
theorem portOrigin_linkEnd (j : Fin P.links.length) (b : Bool) :
    portOrigin c (linkEndPart P j b) (linkEndPos c hi j b).val =
      cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) := by
  unfold portOrigin
  rw [dite_eq_left (linkEndPos c hi j b).isLt]
  exact (congrArg (fun q : {p // FreePort (P.decompositionPartOver (linkEndPart P j b)) p} =>
      P.liftPort (linkEndPart P j b) q.val)
    ((contractedPort c (linkEndPart P j b)).rightInv (linkEndFree P hi j b))).trans
    (liftPort_linkEndLocal P j b)

/-- **No two ends of links of the contraction are at one port**, as `δ` is ray-injective. -/
theorem contraction_ends_distinct (j : Fin P.links.length) (b : Bool) (j' : Fin P.links.length)
    (b' : Bool)
    (heq : cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
      cond b' ((contractionDiagramPresentation c hi hc hobj mono).leftPort j')
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j')) :
    j = j' ∧ b = b' := by
  rw [contraction_port, contraction_port] at heq
  have ho := congrArg (fun q : RayPort (contractionGraph P mono) =>
    portOrigin c q.vertex q.position) heq
  simp only at ho
  rw [portOrigin_linkEnd, portOrigin_linkEnd] at ho
  have hj : P.linkAt j = P.linkAt j' :=
    hi _ _ _ (linkAt_usedBy P j b) (ho ▸ linkAt_usedBy P j' b')
  have hj' := P.linkAt_injective hj
  subst hj'
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd ho.symm (δ.rayLinksSimple.1 _)
  · exact absurd ho (δ.rayLinksSimple.1 _)
  · rfl

/-- **The contraction's ray links are simple**: no two ends of links share a port. -/
theorem contraction_simple : SimpleRayLinks (contractionDiagramPresentation c hi hc hobj mono) := by
  constructor
  · intro j hj
    exact absurd (contraction_ends_distinct c hi hc hobj mono j true j false hj).2 (by decide)
  · intro j j' hne hlink
    rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (contraction_ends_distinct c hi hc hobj mono j true j' true h1).1
    · exact hne (contraction_ends_distinct c hi hc hobj mono j true j' false h1).1

/-- **The contraction**, presented on `V`: one vertex per part, at the occurrence of its
contracted star, and one edge per link, between the positions of the link's ends
(`linkEndPos`). Its graph is the skeleton of the decomposition. For M5. -/
noncomputable def contraction : PresentedDiagram V S where
  presentation := contractionDiagramPresentation c hi hc hobj mono
  connected := P.decompositionData_skeleton_connected mono
  rayLinksSimple := contraction_simple c hi hc hobj mono

/-- **The contraction is ray-injective.** -/
theorem contraction_rayInjective :
    DiagramRayInjective (presentedDiagramOver (contraction c hi hc hobj mono)) := by
  intro p e f he hf
  have key : ∀ e' : Fin P.links.length,
      PortUsedBy (presentedDiagramOver (contraction c hi hc hobj mono)) p e' →
        ∃ b, cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort e')
          ((contractionDiagramPresentation c hi hc hobj mono).rightPort e') = p := by
    intro e' he'
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b, hb⟩ := key e he
  obtain ⟨b', hb'⟩ := key f hf
  exact (contraction_ends_distinct c hi hc hobj mono e b f b' (hb.trans hb'.symm)).1

/-- **The contraction is correct**: the substitution of `exists_linkSolution` solves its
equations, one at each link. -/
theorem contraction_correct : (presentedDiagramOver (contraction c hi hc hobj mono)).correct2022 := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution c hi hc
  exact ⟨τ, hτ⟩

end Contraction

/-! ### The free ports -/

section FreePorts

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- **`portOrigin` tells the ports of the contraction apart**: positions of the contracted stars
go to distinct ports of `δ`. -/
theorem portOrigin_injective {k k' : Fin P.partCount} {z z' : Nat}
    (hz : z < (V.starAt (c k).occurrence).1) (hz' : z' < (V.starAt (c k').occurrence).1)
    (heq : portOrigin c k z = portOrigin c k' z') : k = k' ∧ z = z' := by
  unfold portOrigin at heq
  rw [dite_eq_left hz, dite_eq_left hz'] at heq
  have hk : k = k' := by
    have hv := congrArg (fun Q : RayPort δ.presentation.graph => P.partOf Q.vertex) heq
    exact (P.partOf_partVertex k _).symm.trans (hv.trans (P.partOf_partVertex k' _))
  subst hk
  have hq := P.liftPort_injective k heq
  have hq' := (contractedPort c k).forward_injective (Subtype.ext hq)
  exact ⟨rfl, congrArg Fin.val hq'⟩

/-- **The port of `δ` behind a position of a contracted star is free** when no link of the
contraction ends there: it is available, the part's free port being so; no edge of a part uses
it, the part's port being free; and a link of `δ` using it would end at that position of the
contraction (`portOrigin_linkEnd`, `portOrigin_injective`). -/
theorem positionOrigin_free (k : Fin P.partCount) (z : Nat) (hz : z < (V.starAt (c k).occurrence).1)
    (hnotinc : ¬ PortIncident (presentedDiagramOver (contraction c hi hc hobj mono)) ⟨k, z⟩) :
    FreePort (presentedDiagramOver δ) (positionOrigin (δ := δ) c k ⟨z, hz⟩) := by
  let fp := (contractedPort c k).forward ⟨z, hz⟩
  have hnopart := ((P.decompositionPart_freePort_iff k fp.val).mp fp.property).2
  refine ⟨portAvailable_of_ray _ _ ((P.decompositionPartOver k).freeRay fp)
    ((P.decompositionPartOver k).freeRay_index fp), ?_⟩
  rintro ⟨e', he'⟩
  have hmem : e' ∈ P.links := P.mem_links.mpr (hnopart e' he')
  let j' := P.linkNumbering.backward ⟨e', hmem⟩
  have hj' : P.linkAt j' = e' := P.linkAt_backward e' hmem
  have hend : ∃ b', cond b' (δ.presentation.leftPort (P.linkAt j'))
      (δ.presentation.rightPort (P.linkAt j')) = positionOrigin c k ⟨z, hz⟩ := by
    rw [hj']
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b', hb'⟩ := hend
  have ho := (portOrigin_linkEnd c hi j' b').trans (hb'.trans (portOrigin_of_lt c k hz).symm)
  obtain ⟨hk', hz'⟩ := portOrigin_injective c (linkEndPos c hi j' b').isLt hz ho
  apply hnotinc
  refine ⟨j', ?_⟩
  have hport := contraction_port c hi hc hobj mono j' b'
  cases b'
  · exact Or.inr (hport.trans (RayPort.ext hk' hz'))
  · exact Or.inl (hport.trans (RayPort.ext hk' hz'))

/-- An available port of the contraction is a position of its contracted star. -/
theorem contraction_position_lt {q : RayPort (contractionGraph P mono)}
    (hq : PortAvailable (presentedDiagramOver (contraction c hi hc hobj mono)) q) :
    q.position < (V.starAt (c q.vertex).occurrence).1 := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver (contraction c hi hc hobj mono)).rawRayAtAvailablePort q hq
  have hs : V.starAt (c q.vertex).occurrence = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  rw [hs, ← hr]
  exact r.index.isLt

/-- **The port of `δ` a free port of the contraction comes from is free**
(`positionOrigin_free`). -/
theorem portOrigin_free
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    FreePort (presentedDiagramOver δ) (portOrigin (δ := δ) c q.val.vertex q.val.position) := by
  have hz := contraction_position_lt c hi hc hobj mono q.property.1
  rw [portOrigin_of_lt c q.val.vertex hz]
  exact positionOrigin_free c hi hc hobj mono q.val.vertex q.val.position hz q.property.2

variable (P) in
/-- The port of its part at a free port of `δ` is free. -/
theorem partPort_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (P.decompositionPartOver (P.partOf p.val.vertex))
      ⟨P.localVertex p.val.vertex, p.val.position⟩ := by
  have hlift : P.liftPort (P.partOf p.val.vertex) ⟨P.localVertex p.val.vertex, p.val.position⟩ =
      p.val :=
    RayPort.ext (P.partVertex_localVertex _) rfl
  exact (P.decompositionPart_freePort_iff _ _).mpr
    ⟨(congrArg (PortAvailable (presentedDiagramOver δ)) hlift).mpr p.property.1,
      fun e he _ => p.property.2
        ⟨e, (congrArg (fun x => PortUsedBy (presentedDiagramOver δ) x e) hlift).mp he⟩⟩

/-- **The port of the contraction at a free port of `δ`**: at the part of its vertex, at the
position of the contracted star that corresponds to the part's free port there
(`contractedPort`). For M5. -/
noncomputable def contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    RayPort (contractionGraph P mono) :=
  ⟨P.partOf p.val.vertex,
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).val⟩

/-- `portOrigin` undoes `contractionPortOf`. -/
theorem portOrigin_contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    portOrigin c (contractionPortOf c mono p).vertex (contractionPortOf c mono p).position =
      p.val :=
  (portOrigin_of_lt c (P.partOf p.val.vertex)
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).isLt).trans
    ((congrArg (fun q : {q // FreePort (P.decompositionPartOver (P.partOf p.val.vertex)) q} =>
        P.liftPort (P.partOf p.val.vertex) q.val)
      ((contractedPort c (P.partOf p.val.vertex)).rightInv ⟨_, partPort_free P p⟩)).trans
      (RayPort.ext (P.partVertex_localVertex _) rfl))

/-- The port of the contraction at a free port of `δ` is free: it is a position of its
contracted star, and a link ending there would use the free port of `δ` (`portOrigin_linkEnd`). -/
theorem contractionPortOf_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) (contractionPortOf c mono p) := by
  refine ⟨portAvailable_of_ray _ _ (V.rayAt (c (P.partOf p.val.vertex)).occurrence
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩)) rfl, ?_⟩
  rintro ⟨j, hj⟩
  have hend : ∃ b, cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
      ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
        contractionPortOf c mono p := by
    rcases hj with hj | hj
    · exact ⟨true, hj⟩
    · exact ⟨false, hj⟩
  obtain ⟨b, hb⟩ := hend
  have hb' : (⟨linkEndPart P j b, (linkEndPos c hi j b).val⟩ : RayPort (contractionGraph P mono)) =
      contractionPortOf c mono p :=
    (contraction_port c hi hc hobj mono j b).symm.trans hb
  have ho : cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) =
      p.val :=
    (portOrigin_linkEnd c hi j b).symm.trans
      ((congrArg (fun q : RayPort (contractionGraph P mono) => portOrigin c q.vertex q.position)
        hb').trans (portOrigin_contractionPortOf c mono p))
  apply p.property.2
  refine ⟨P.linkAt j, ?_⟩
  cases b
  · exact Or.inr ho
  · exact Or.inl ho

/-- **The free ports of the contraction are those of `δ`**: forwards through `portOrigin`,
backwards through `contractionPortOf`. For M5. -/
noncomputable def contractionFreePorts :
    IndexBijection {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}
      {p // FreePort (presentedDiagramOver δ) p} where
  forward q :=
    ⟨portOrigin (δ := δ) c q.val.vertex q.val.position, portOrigin_free c hi hc hobj mono q⟩
  backward p := ⟨contractionPortOf c mono p, contractionPortOf_free c hi hc hobj mono p⟩
  leftInv q := by
    apply Subtype.ext
    let p : {p // FreePort (presentedDiagramOver δ) p} :=
      ⟨portOrigin (δ := δ) c q.val.vertex q.val.position, portOrigin_free c hi hc hobj mono q⟩
    have hz : (contractionPortOf c mono p).position <
        (V.starAt (c (contractionPortOf c mono p).vertex).occurrence).1 :=
      ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).isLt
    obtain ⟨hk, hz'⟩ := portOrigin_injective c hz
      (contraction_position_lt c hi hc hobj mono q.property.1) (portOrigin_contractionPortOf c mono p)
    exact RayPort.ext hk hz'
  rightInv p := Subtype.ext (portOrigin_contractionPortOf c mono p)

/-- The port of `δ` at a free port of the contraction, `positionOrigin` at its position. -/
theorem contractionFreePorts_forward
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    ((contractionFreePorts c hi hc hobj mono).forward q).val =
      positionOrigin c q.val.vertex
        ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩ :=
  portOrigin_of_lt c q.val.vertex _

end FreePorts

/-! ### The outputs -/

section Outputs

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- The free ray term at a free port is that of any ray at the port's vertex and position. -/
private theorem freeRayTerm_of_ray {Φ : Constellation σ} {A : Bool → Nat → Prop}
    (D : DiagramOver Φ A) (p : {p // FreePort D p}) {v : Fin D.graph.vertexCount}
    (r : IndexedRay D.raw (D.diagram.presentation.map.vertex v)) (hv : p.val.vertex = v)
    (hr : r.index.val = p.val.position) :
    D.freeRayTerm p = ScopedTerm.fromTerm v r.value := by
  subst hv
  exact DiagramOver.freeRayTerm_witness ⟨p.val, r, hr, p.property⟩

/-- The free ray term of the contraction at a free port: the ray of the contracted star at its
position. -/
theorem freeRayTerm_contraction
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    (presentedDiagramOver (contraction c hi hc hobj mono)).freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex ((V.starAt (c q.val.vertex).occurrence).2
        ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩) :=
  freeRayTerm_of_ray _ q (v := q.val.vertex)
    (V.rayAt (c q.val.vertex).occurrence
      ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩) rfl rfl

/-- The free ray term of `δ` at the lift of a free port of a part: the part's free ray, at the
part's vertex. -/
theorem freeRayTerm_lift (p : {p // FreePort (presentedDiagramOver δ) p}) (k : Fin P.partCount)
    (fq : {q // FreePort (P.decompositionPartOver k) q}) (hp : p.val = P.liftPort k fq.val) :
    (presentedDiagramOver δ).freeRayTerm p =
      ScopedTerm.fromTerm (P.partVertex k fq.val.vertex)
        ((P.decompositionPartOver k).freeRay fq).value :=
  freeRayTerm_of_ray _ p (v := P.partVertex k fq.val.vertex)
    ((P.decompositionPartOver k).freeRay fq) (congrArg RayPort.vertex hp)
    (((P.decompositionPartOver k).freeRay_index fq).trans (congrArg RayPort.position hp).symm)

/-- **The contraction's output goes to `δ`'s.** A principal solution of `δ`, carried to the
contracted stars (`exists_contractedSolution`), solves the contraction
(`contractedSolution_solves`), so it factors through the contraction's principal solution; at a
free port of the contraction, it gives `δ`'s output at the corresponding free port. -/
theorem contraction_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    ∃ μ : Fin P.partCount → Nat → ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      ∀ q, ScopedTerm.substAcross μ (uE.actualisation q) =
        uD.actualisation ((contractionFreePorts c hi hc hobj mono).forward q) := by
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) := fun v y => .var v y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution c uD.substitution uD.solves κ
  obtain ⟨μ, hμ⟩ := uE.factor_substAcross ⟨0, (contraction c hi hc hobj mono).connected.1⟩ τ
    (contractedSolution_solves c hi uD.substitution uD.solves κ τ hτ)
  refine ⟨μ, fun q => ?_⟩
  have hz := contraction_position_lt c hi hc hobj mono q.property.1
  have hμ' : (fun k z => ScopedTerm.substAcross μ (uE.substitution k z)) = τ :=
    funext fun k => funext fun z => (hμ k z).symm
  have hL : ScopedTerm.substAcross μ (uE.actualisation q) =
      ScopedTerm.subst uD.substitution (ScopedTerm.fromTerm
        (P.partVertex q.val.vertex ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩).val.vertex)
        ((P.decompositionPartOver q.val.vertex).freeRay
          ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩)).value) := by
    refine (ScopedTerm.substAcross_comp uE.substitution μ _).trans ?_
    rw [hμ', freeRayTerm_contraction c hi hc hobj mono q,
      contractedStar_value c q.val.vertex ⟨q.val.position, hz⟩]
    exact (hτ _ _ _).trans (ScopedTerm.substAcross_var _)
  exact hL.trans (congrArg (ScopedTerm.subst uD.substitution)
    (freeRayTerm_lift ((contractionFreePorts c hi hc hobj mono).forward q) q.val.vertex
      ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩)
      (portOrigin_of_lt c q.val.vertex hz))).symm

/-- **`δ`'s output goes to the contraction's.** The contraction's principal solution, read on
each part's variables through the variant of its contracted star, after the part's principal
solution, solves `δ`: the edges of a part by the part's solution, the links by the contraction's
(`linkEnd_underlying`). So it factors through `δ`'s principal solution; at a free port of `δ`, it
gives the contraction's output at the corresponding free port. -/
theorem lift_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    ∃ ν : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount),
      ∀ p, ScopedTerm.substAcross ν (uD.actualisation p) =
        uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p) := by
  let G : (k : Fin P.partCount) → Fin (P.decompositionPartOver k).graph.vertexCount → Nat →
      ScopedTerm σ (Fin P.partCount) := fun k b y =>
    uE.substitution k ((c k).variant.permutation.backward
      ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y))
  let F : (Σ k : Fin P.partCount, Fin (P.partVertices k).length) → Nat →
      ScopedTerm σ (Fin P.partCount) := fun s x =>
    ScopedTerm.substAcross (G s.1) ((c s.1).solution.substitution s.2 x)
  let ζ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount) :=
    fun v x => F ⟨P.partOf v, P.localVertex v⟩ x
  have hZ : ∀ (k : Fin P.partCount) (a : Fin (P.partVertices k).length) (t : Term σ),
      ScopedTerm.substAcross ζ (ScopedTerm.fromTerm (P.partVertex k a) t) =
        ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
          (ScopedTerm.fromTerm a t)) :=
    fun k a t => ScopedTerm.substAcross_fromTerm_of_eq ζ _ (c k).solution.substitution a (G k)
      (fun x => congrArg (fun s => F s x) (P.sigma_partVertex k a)) t
  have hpart : ∀ (k : Fin P.partCount) (f : Fin (P.partEdges k).length),
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation (P.partEdgeAt k f)).lhs =
        ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation (P.partEdgeAt k f)).rhs := by
    intro k f
    let L := Term.underlying (δ.presentation.map.edge (P.partEdgeAt k f)).left.value
    let R' := Term.underlying (δ.presentation.map.edge (P.partEdgeAt k f)).right.value
    exact ((congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v L))
      (P.partVertex_source k f).symm).trans
      ((hZ k _ L).trans
        ((congrArg (ScopedTerm.substAcross (G k)) ((c k).solution.solves f)).trans
          (hZ k _ R').symm))).trans
      (congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v R'))
        (P.partVertex_target k f))
  have hlink : ∀ j : Fin P.links.length,
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation (P.linkAt j)).lhs =
        ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation (P.linkAt j)).rhs := by
    intro j
    have side : ∀ b : Bool, ScopedTerm.substAcross ζ (ScopedTerm.fromTerm (linkEndVertex P j b)
        (Term.underlying (linkEndRay P j b).value)) =
          ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm (linkEndPart P j b)
            (Term.underlying (V.rayAt _ (linkEndPos c hi j b)).value)) := fun b =>
      (ScopedTerm.substAcross_fromTerm_of_eq ζ (linkEndVertex P j b)
        (c (linkEndPart P j b)).solution.substitution (linkEndLocal P j b).vertex
        (G (linkEndPart P j b)) (fun _ => rfl) _).trans
        ((ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution (linkEndPart P j b)
          (c (linkEndPart P j b)).variant.permutation.backward
          (ScopeCode.forFin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount)
          (ScopedTerm.subst (c (linkEndPart P j b)).solution.substitution
            (ScopedTerm.fromTerm (linkEndLocal P j b).vertex
              (Term.underlying (linkEndRay P j b).value)))).symm.trans
          ((ScopedTerm.substAcross_sameScope uE.substitution _).trans
            (congrArg (fun T => ScopedTerm.subst uE.substitution
              (ScopedTerm.fromTerm (linkEndPart P j b) T)) (linkEnd_underlying c hi j b).symm)))
    exact (side true).trans ((uE.solves j).trans (side false).symm)
  have hζ : ∀ e, ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).lhs =
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).rhs := by
    intro e
    by_cases he : P.inPart e
    · have hmem : e ∈ P.partEdges (P.partOf (δ.presentation.graph.source e)) :=
        FiniteMultigraph.mem_componentEdges.mpr ⟨he, rfl⟩
      rw [← P.partEdgeAt_backward _ e hmem]
      exact hpart _ _
    · rw [← P.linkAt_backward e (P.mem_links.mpr he)]
      exact hlink _
  obtain ⟨ν, hν⟩ := uD.factor_substAcross ⟨0, δ.connected.1⟩ ζ hζ
  refine ⟨ν, fun p => ?_⟩
  have hν' : (fun v x => ScopedTerm.substAcross ν (uD.substitution v x)) = ζ :=
    funext fun v => funext fun x => (hν v x).symm
  let k := P.partOf p.val.vertex
  let fq : {q // FreePort (P.decompositionPartOver k) q} := ⟨_, partPort_free P p⟩
  have hL : ScopedTerm.substAcross ν (uD.actualisation p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((P.decompositionPartOver k).freeRay fq).value)) := by
    refine (ScopedTerm.substAcross_comp uD.substitution ν _).trans ?_
    rw [hν', freeRayTerm_lift p k fq (RayPort.ext (P.partVertex_localVertex _).symm rfl)]
    exact hZ k fq.val.vertex _
  have h1 := freeRayTerm_contraction c hi hc hobj mono
    ((contractionFreePorts c hi hc hobj mono).backward p)
  have h2 := contractedStar_value c k ((contractedPort c k).backward fq)
  have h3 : (contractedPort c k).forward ((contractedPort c k).backward fq) = fq :=
    (contractedPort c k).rightInv fq
  have hR : uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((P.decompositionPartOver k).freeRay fq).value)) := by
    calc uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p)
        = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            ((V.starAt (c k).occurrence).2 ((contractedPort c k).backward fq))) :=
          congrArg (ScopedTerm.subst uE.substitution) h1
      _ = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            (Term.rename (c k).variant.permutation.backward
              ((ScopedTerm.subst (c k).solution.substitution
                (ScopedTerm.fromTerm fq.val.vertex ((P.decompositionPartOver k).freeRay fq).value)).toSource
                (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) := by
          rw [h2, h3]
      _ = _ := (ScopedTerm.substAcross_sameScope uE.substitution _).symm.trans
          (ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution k
            (c k).variant.permutation.backward
            (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount) _)
  exact hL.trans hR.symm

/-- **The two outputs are equivalent along the bijection of free ports**, whichever principal
solutions are chosen. -/
theorem contraction_outputEquivalent (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    OutputEquivalentAlong (contractionFreePorts c hi hc hobj mono) uE.actualisation
      uD.actualisation :=
  ⟨contraction_output_instance c hi hc hobj mono uD uE, lift_output_instance c hi hc hobj mono uD uE⟩

end Outputs

end PartContraction

/-! ## The contracted stars of the `A`-components -/

namespace HidingContraction

/-- **The hypotheses of the contraction of a diagram `δ` over `X ⊎ W` for `B`**: those of
Lemma 2.2 (objective values meeting (W1) for `X`, `A` closed under `op` and contained in `B`, no
colour of `A` in `W`), and `δ` ray-injective, correct, and saturated against `O(X ⊎ W)`. -/
structure ComponentHypotheses (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : PresentedDiagram (X.union W).values B) : Prop where
  objective : X.values.Objective
  wellLabelled : X.WellLabelled
  opClosed : OpClosed A
  subset : ∀ p f, A p f → B p f
  avoids : W.Avoids A
  rayInjective : DiagramRayInjective (presentedDiagramOver δ)
  correct : (presentedDiagramOver δ).correct2022
  saturated : (X.union W).SaturatedAt B (presentedDiagramOver δ)

variable {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram (X.union W).values B}

variable (A δ) in
/-- The label of the first vertex of component `k`: even for a component at the stars of `X`, odd
for a vertex at a star of `W` (Step 0). -/
noncomputable abbrev firstLabel (k : Fin (hidingParts A δ).partCount) : Nat :=
  δ.presentation.map.vertex ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k))

section XStars

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : ComponentHypotheses X W A B δ)

include H in
/-- A component whose first vertex is at a star of `X` lies at stars of `X` (Step 0). -/
theorem xComponentAt {k : Fin (hidingParts A δ).partCount} (hk : firstLabel A δ k % 2 = 0) :
    ComponentAtX X W δ k :=
  componentAtX_of_even X W δ H.avoids hk

/-- **The class of an `A`-component at the stars of `X`** (Lemma 2.2, `componentClass`). For M5:
the component's class `κ`. -/
noncomputable def xClass (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    EnrichedClass X A :=
  componentClass X W δ H.objective H.wellLabelled H.opClosed H.subset H.avoids H.rayInjective
    H.correct H.saturated k (xComponentAt H hk)

/-- **The chosen isomorphism `φ_β`**, from the chosen presentation of the component's class onto
the component (the reverse of the paper's direction; isomorphisms invert). Both present the class.
For M5. -/
noncomputable def xIso (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    DiagramOverIsomorphism ((xClass H k hk).chosenPresentation hMGU).diagram
      (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))) :=
  Classical.choice (Quotient.exact ((xClass H k hk).chosenPresentation hMGU).represents)

/-- The chosen presentation's raw constellation is the values of `X`, renamed. -/
theorem exists_xRenaming (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ∃ ρ : Nat → VariablePermutation,
      renameRawConstellation ρ ((xClass H k hk).chosenPresentation hMGU).diagram.raw = X.values :=
  (quotientOfRaw_eq_iff_renaming _ X.values).mp
    ((xClass H k hk).chosenPresentation hMGU).diagram.identifies

/-- **The component presents its class**, with the chosen presentation's principal solution
transported along the chosen isomorphism. -/
noncomputable def xPresentation (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) : (xClass H k hk).Presentation where
  diagram := presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))
  represents := rfl
  solution := (xIso hMGU H k hk).principalProblemSolution_transport
    (Classical.choose (exists_xRenaming hMGU H k hk))
    (Classical.choose_spec (exists_xRenaming hMGU H k hk))
    ((xClass H k hk).chosenPresentation hMGU).solution

/-- The component's principal solution, as one of the part: the component is the part
relabelled, with the same equations. -/
noncomputable def xPartSolution (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    ((hidingParts A δ).decompositionPartOver k).PrincipalProblemSolution :=
  (componentMap X W δ k (xComponentAt H hk)).principalProblemSolutionBack (fun _ _ => Iff.rfl)
    (xPresentation hMGU H k hk).solution

/-- **The component's output star is a variant of the part's**: the same principal solution,
the free ports matched by `componentMap`, which keeps the rays. -/
noncomputable def xPartVariant (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    (outputRawStar (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder
        (ScopeCode.forFin _) (xPresentation hMGU H k hk).solution.actualisation).VariantMap
      (outputRawStar ((hidingParts A δ).decompositionPartOver k).freePortOrder (ScopeCode.forFin _)
        (xPartSolution hMGU H k hk).actualisation) where
  rays := (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.trans
    ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.trans
      ((hidingParts A δ).decompositionPartOver k).freePortOrder.symm)
  permutation := VariablePermutation.identity
  maps i := by
    let q := (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.forward i
    have hray := (componentMap X W δ k (xComponentAt H hk)).freeRayTerm q.val
      (((componentMap X W δ k (xComponentAt H hk)).freePort_iff q.val).mp q.property) q.property
      (fun r hr => ⟨r.relabel (xComponentAt H hk q.val.vertex), hr, rfl⟩)
    change Term.rename id (((xPresentation hMGU H k hk).solution.actualisation q).toSource _) =
      ((xPartSolution hMGU H k hk).actualisation
        (((hidingParts A δ).decompositionPartOver k).freePortOrder.forward
          (((hidingParts A δ).decompositionPartOver k).freePortOrder.backward
            ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward q)))).toSource _
    rw [((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
      ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward q), Term.rename_id]
    exact congrArg (fun t => (ScopedTerm.subst
      (xPresentation hMGU H k hk).solution.substitution t).toSource (ScopeCode.forFin _)) hray

/-- **The occurrence of `Hide_A(X) ⊎ W` at the component's class**, `2·natCode κ`. -/
noncomputable def xOcc (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ((X.hide hMGU A).union W).values.Occurrence :=
  ⟨2 * (xClass H k hk).val.val.natCode, by
    rw [X.union_hide_values_natCode hMGU W (xClass H k hk)]
    rfl⟩

/-- The star there is the residual of the class's chosen presentation. -/
theorem xOcc_starAt (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ((X.hide hMGU A).union W).values.starAt (xOcc hMGU H k hk) =
      ((xClass H k hk).chosenPresentation hMGU).residual.values :=
  Option.get_of_eq_some _ (X.union_hide_values_natCode hMGU W (xClass H k hk))

/-- **The contracted star of a component at the stars of `X`**: the residual `ρ_κ` of its class,
at `2·natCode κ`, a variant of the component's output star along the chosen isomorphism
(`DiagramOverIsomorphism.outputVariantMap`) and of the part's (`xPartVariant`). There is no
`execVariant`: the star of `Hide_A(X)` is the chosen residual itself. -/
noncomputable def xContracted (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k) ((X.hide hMGU A).union W).values where
  occurrence := xOcc hMGU H k hk
  solution := xPartSolution hMGU H k hk
  variant := (RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).trans
    (((xIso hMGU H k hk).outputVariantMap (Classical.choose (exists_xRenaming hMGU H k hk))
      (Classical.choose_spec (exists_xRenaming hMGU H k hk))
      ((xClass H k hk).chosenPresentation hMGU).solution
      ((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder
      (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder).trans
      (xPartVariant hMGU H k hk))

/-- **The rays of the contracted star are the component's free ports**: a position goes to the
free port of the chosen presentation there, carried to the component by the chosen isomorphism.
For M5. -/
theorem xContracted_port (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (xContracted hMGU H k hk).occurrence).1) :
    (((xContracted hMGU H k hk).variant.rays.trans
        ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val =
      mapRayPort (xIso hMGU H k hk).vertex
        (((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward
          ((RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z)).val := by
  let Wp := (xIso hMGU H k hk).freePortBijection.forward
    (((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward
      ((RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z))
  have h1 := ((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
    ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward
      ((presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.forward
        ((presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.backward
          Wp)))
  have h2 := (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.rightInv
    Wp
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2)

/-- **The rays of the contracted star have the labels of the component's free ports**: the
residual's labels are those of `X` at the chosen presentation's free ports
(`union_hide_label_natCode`), which the chosen isomorphism keeps (`starLabel`), and `X`'s label at
`i / 2` is the label of `X ⊎ W` at an even `i`. -/
theorem xContracted_label (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (xContracted hMGU H k hk).occurrence).1) :
    ((X.hide hMGU A).union W).label (xContracted hMGU H k hk).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        (((xContracted hMGU H k hk).variant.rays.trans
          ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val := by
  rw [xContracted_port]
  let z' := (RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z
  have hz : z'.val = z.val := RawStar.VariantMap.ofEq_rays_val _ z
  let q := ((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward z'
  have hlabel : ((xClass H k hk).chosenPresentation hMGU).residual.labelAt z.val =
      X.label (((xClass H k hk).chosenPresentation hMGU).diagram.diagram.presentation.map.vertex
        q.val.vertex) q.val.position := by
    rw [← hz]
    exact dite_eq_left z'.isLt
  have hstar := (xIso hMGU H k hk).starLabel q.val.vertex
  have heven := X.component_even W H.avoids (presentedDiagramOver δ) hk
    ((xIso hMGU H k hk).vertex.forward q.val.vertex)
  change ((X.hide hMGU A).union W).label (2 * (xClass H k hk).val.val.natCode) z.val =
    (X.union W).label (δ.presentation.map.vertex
      ((hidingParts A δ).partVertex k ((xIso hMGU H k hk).vertex.forward q.val.vertex)))
      q.val.position
  rw [X.union_hide_label_natCode hMGU W, hlabel, hstar]
  exact (X.union_label_of_even W heven _).symm

end XStars

section WStars

variable (H : ComponentHypotheses X W A B δ)

/-- A part whose first vertex is not at a star of `X` is at a star of `W`. -/
theorem firstLabel_odd {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    firstLabel A δ k % 2 = 1 := by
  omega

include H in
/-- A part at a star of `W` has one vertex (Step 0). -/
theorem w_local {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (a : Fin ((hidingParts A δ).partVertices k).length) : a = (hidingParts A δ).firstLocal k :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq a.isLt
    (X.component_odd_vertexCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk))))

include H in
/-- And no edge (Step 0). -/
theorem w_edgeCount {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    ((hidingParts A δ).decompositionPartOver k).graph.edgeCount = 0 :=
  X.component_odd_edgeCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk)

/-- The occurrence of `W` at a part at a star of `W`: the star of its vertex. -/
noncomputable def wOcc {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    W.values.Occurrence :=
  ⟨firstLabel A δ k / 2, by
    have hd : (X.values.disjointUnion W.values (firstLabel A δ k)).isSome :=
      δ.presentation.map.vertexDefined _
    rwa [RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk)] at hd⟩

/-- The ray at a position of that star, as a ray of `X ⊎ W` at the part's vertex. -/
noncomputable def wRay {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (W.values.starAt (wOcc hk)).1) : IndexedRay (X.union W).values (firstLabel A δ k) :=
  (W.values.rayAt (wOcc hk) z).relabel
    (RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk))

include H in
/-- Every position of that star is a free port of the part, which has no edge. -/
theorem w_free {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (W.values.starAt (wOcc hk)).1) :
    FreePort ((hidingParts A δ).decompositionPartOver k) ⟨(hidingParts A δ).firstLocal k, z.val⟩ :=
  ⟨portAvailable_of_ray _ _ (wRay hk z) rfl, fun ⟨e, _⟩ =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt (w_edgeCount H hk))⟩

include H in
private theorem w_position_lt {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0)
    (p : {p // FreePort ((hidingParts A δ).decompositionPartOver k) p}) :
    p.val.position < (W.values.starAt (wOcc hk)).1 := by
  obtain ⟨r, hr⟩ := ((hidingParts A δ).decompositionPartOver k).rawRayAtAvailablePort p.val
    p.property.1
  let r' : IndexedRay (X.union W).values (firstLabel A δ k) :=
    r.castOcc (congrArg (fun a => δ.presentation.map.vertex ((hidingParts A δ).partVertex k a))
      (w_local H hk p.val.vertex))
  have hs : W.values.starAt (wOcc hk) = ⟨r'.count, r'.star⟩ :=
    Option.get_of_eq_some _
      ((RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk)).symm.trans
        r'.found)
  rw [hs, ← hr]
  exact r.index.isLt

/-- **The ray positions of that star are the part's free ports.** For M5. -/
noncomputable def wPorts {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    IndexBijection (Fin (W.values.starAt (wOcc hk)).1)
      {p // FreePort ((hidingParts A δ).decompositionPartOver k) p} where
  forward z := ⟨⟨(hidingParts A δ).firstLocal k, z.val⟩, w_free H hk z⟩
  backward p := ⟨p.val.position, w_position_lt H hk p⟩
  leftInv _ := rfl
  rightInv p := Subtype.ext (RayPort.ext (w_local H hk p.val.vertex).symm rfl)

/-- **The star of `W` at a part at a star of `W` is a variant of the part's output star**, with
no edge to solve (`PrincipalProblemSolution.ofNoEdges`): the same rays, at the part's free ports,
with the identity renaming, as the part has one vertex. -/
noncomputable def wVariant {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    (W.values.starAt (wOcc hk)).VariantMap
      (outputRawStar ((hidingParts A δ).decompositionPartOver k).freePortOrder (ScopeCode.forFin _)
        (DiagramOver.PrincipalProblemSolution.ofNoEdges ((hidingParts A δ).decompositionPartOver k)
          (w_edgeCount H hk)).actualisation) where
  rays := (wPorts H hk).trans ((hidingParts A δ).decompositionPartOver k).freePortOrder.symm
  permutation := VariablePermutation.identity
  maps z := by
    have hcode : ∀ t : Term σ,
        Term.rename ((ScopeCode.forFin
          ((hidingParts A δ).decompositionPartOver k).graph.vertexCount).encode
          ((hidingParts A δ).firstLocal k)) t = t := by
      intro t
      have h1 : (ScopeCode.forFin
          ((hidingParts A δ).decompositionPartOver k).graph.vertexCount).encode
          ((hidingParts A δ).firstLocal k) = id := funext fun x => by
        show ((hidingParts A δ).decompositionPartOver k).graph.vertexCount * x + 0 = x
        rw [show ((hidingParts A δ).decompositionPartOver k).graph.vertexCount = 1 from
          X.component_odd_vertexCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk)]
        omega
      rw [h1, Term.rename_id]
    have hfree : ((hidingParts A δ).decompositionPartOver k).freeRayTerm ((wPorts H hk).forward z) =
        ScopedTerm.fromTerm (ι := Fin ((hidingParts A δ).decompositionPartOver k).graph.vertexCount)
          ((hidingParts A δ).firstLocal k) (wRay hk z).value :=
      DiagramOver.freeRayTerm_witness (δ := (hidingParts A δ).decompositionPartOver k)
        ⟨⟨(hidingParts A δ).firstLocal k, z.val⟩, wRay hk z, rfl, w_free H hk z⟩
    change Term.rename id ((W.values.starAt (wOcc hk)).2 z) =
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges ((hidingParts A δ).decompositionPartOver k)
        (w_edgeCount H hk)).actualisation
          (((hidingParts A δ).decompositionPartOver k).freePortOrder.forward
            (((hidingParts A δ).decompositionPartOver k).freePortOrder.backward
              ((wPorts H hk).forward z)))).toSource (ScopeCode.forFin _)
    rw [((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv ((wPorts H hk).forward z),
      Term.rename_id, DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
        ((hidingParts A δ).decompositionPartOver k) (w_edgeCount H hk) ((wPorts H hk).forward z),
      hfree, ScopedTerm.toSource_fromTerm
        (ScopeCode.forFin ((hidingParts A δ).decompositionPartOver k).graph.vertexCount)
        ((hidingParts A δ).firstLocal k) (wRay hk z).value, hcode]
    rfl

/-- **The contracted star of a part at a star of `W`**: that star, at the same odd index of
`Hide_A(X) ⊎ W`. -/
noncomputable def wContracted (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k) ((X.hide hMGU A).union W).values where
  occurrence := (RawConstellation.disjointUnionOccurrences (X.hide hMGU A).values W.values).backward
    (.inr (wOcc hk))
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ (w_edgeCount H hk)
  variant := (RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr _ _ _)).trans
    (wVariant H hk)

/-- It is at the vertex's own index. -/
theorem wContracted_occurrence (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    (wContracted H hMGU hk).occurrence.val = firstLabel A δ k := by
  change 2 * (firstLabel A δ k / 2) + 1 = firstLabel A δ k
  have := firstLabel_odd hk
  omega

/-- **Its rays have the labels of the part's free ports**: the labels of `W` there, in both
unions. -/
theorem wContracted_label (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (wContracted H hMGU hk).occurrence).1) :
    ((X.hide hMGU A).union W).label (wContracted H hMGU hk).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        (((wContracted H hMGU hk).variant.rays.trans
          ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val := by
  have hport : (((wContracted H hMGU hk).variant.rays.trans
      ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val =
      ⟨(hidingParts A δ).firstLocal k,
        ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
          (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z).val⟩ :=
    congrArg Subtype.val (((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
      ((wPorts H hk).forward ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
        (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z)))
  have hpos : ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
      (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z).val = z.val :=
    RawStar.VariantMap.ofEq_rays_val _ z
  rw [hport]
  calc ((X.hide hMGU A).union W).label (wContracted H hMGU hk).occurrence.val z.val
      = ((X.hide hMGU A).union W).label (firstLabel A δ k) z.val := by
        rw [wContracted_occurrence H hMGU hk]
    _ = W.label (firstLabel A δ k / 2) z.val :=
        (X.hide hMGU A).union_label_of_odd W (firstLabel_odd hk) _
    _ = (X.union W).label (firstLabel A δ k) z.val :=
        (X.union_label_of_odd W (firstLabel_odd hk) _).symm
    _ = _ := congrArg ((X.union W).label (firstLabel A δ k)) hpos.symm

end WStars

/-! ### The contracted star of each component -/

section Stars

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : ComponentHypotheses X W A B δ)

/-- **The contracted star of component `k`**: for a component at the stars of `X`, the residual of
its class (`xContracted`); for a vertex at a star of `W`, that star (`wContracted`). For M5. -/
noncomputable def contractedStar (k : Fin (hidingParts A δ).partCount) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k) ((X.hide hMGU A).union W).values :=
  if hk : firstLabel A δ k % 2 = 0 then xContracted hMGU H k hk else wContracted H hMGU hk

theorem contractedStar_of_even {k : Fin (hidingParts A δ).partCount}
    (hk : firstLabel A δ k % 2 = 0) : contractedStar hMGU H k = xContracted hMGU H k hk :=
  dite_eq_left hk

theorem contractedStar_of_odd {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0) : contractedStar hMGU H k = wContracted H hMGU hk :=
  dite_eq_right hk

/-- **The rays of a contracted star have the labels of its component's free ports**, as
`PartContraction.contractedPort` matches them: "the reattached edges join ports with the same
labels as before". -/
theorem contractedStar_label (k : Fin (hidingParts A δ).partCount)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (contractedStar hMGU H k).occurrence).1) :
    ((X.hide hMGU A).union W).label (contractedStar hMGU H k).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        ((PartContraction.contractedPort (contractedStar hMGU H) k).forward z).val := by
  revert z
  show ∀ z, ((X.hide hMGU A).union W).label (contractedStar hMGU H k).occurrence.val z.val =
    (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
      ((((contractedStar hMGU H k)).variant.rays.trans
        ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val
  by_cases hk : firstLabel A δ k % 2 = 0
  · rw [contractedStar_of_even hMGU H hk]
    exact xContracted_label hMGU H k hk
  · rw [contractedStar_of_odd hMGU H hk]
    exact wContracted_label H hMGU hk

end Stars

theorem contractedStars : ContractedStars (σ := σ) := by
  intro hMGU X W A B δ hobj hwl hA hAB hW hi hc hs k
  let H : ComponentHypotheses X W A B δ := ⟨hobj, hwl, hA, hAB, hW, hi, hc, hs⟩
  refine ⟨contractedStar hMGU H k, contractedStar_label hMGU H k, fun hk => ?_, fun hk hg => ?_⟩
  · rw [contractedStar_of_odd hMGU H (fun h => Nat.zero_ne_one (h.symm.trans hk)),
      wContracted_occurrence]
  · exact ⟨xClass H k hk, rfl, by rw [contractedStar_of_even hMGU H hk]; rfl⟩

end HidingContraction

end TranscendentalSyntax.SourceStellar
