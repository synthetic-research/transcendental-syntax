import TranscendentalSyntax.DiagramGluing
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionFragment

/-!
# Expanding a diagram over the execution

A diagram `Δ` over `Ex_B(Φ)`, the ray-injective execution for `B`
(`rayInjectiveExecutionRaw`), expands into a diagram over `Φ` for `A ∪ B`: each
star of `Ex_B(Φ)` is the entry of a correct saturated class for `B`, and the
expansion glues those classes' diagrams along `Δ`'s links (`Gluing`, #182). This
is the expansion of the proof of ES2022 Lemma 3.17 (its "blow-up") and of thesis
Lemma 64.9 (its "star expansion"), for the repaired version planned on #135
(gate 5, core part 4b).
- **Aligned presentations.** Each class has a presentation on the raw `Φ`
  itself (`RayInjectiveCorrectSaturatedDiagram.aligned`), ray-injective and
  saturated as its class is.
- **Ports.** The star of `Ex_B(Φ)` at an occurrence is a variant of its class's
  output star (`execVariant`), so its ray positions are the free ports of the
  aligned diagram (`execPort`), and each ray, renamed, is the output there
  (`execPort_value`): the free ray with the principal solution's plain terms
  substituted.
- **The expansion.** For `Δ` presented on the raw `Ex_B(Φ)`, the parts are the
  aligned diagrams of the classes at `Δ`'s vertices, and each edge of `Δ` is a
  link between the source rays at the corresponding free ports, which are dual
  because the edge's rays are renamed plain instances of them (`endSource_dual`).
  No two ends of links share a port, since `Δ` is ray-injective
  (`expansion_ends_distinct`), so this is a gluing (`expansion`); the expanded
  diagram (`expandedDiagram`) is ray-injective (`expandedDiagram_rayInjective`).
- **Correctness.** If `Δ` is correct, so is its expansion
  (`expandedDiagram_correct`): the parts' principal solutions, followed by `Δ`'s
  solution read through the variants of its stars (`liftSolution`), solve every
  part's equations and every link's (`liftSolution_solves`).
- **Saturation.** If `Δ` is saturated, so is its expansion
  (`expandedDiagram_saturated`), when `Φ` is objective, `A` and `B` are disjoint
  and closed under `op`, `Φ` meets H1′ (`RawConstellation.RenamesSelected`, which
  separation, H1, implies) and is normalising for `B` (H2), the fragment and
  hypotheses of #184. No free port of the expansion can be linked
  (`rayInjectiveSaturated_of_not_linkable`, #185): a link for `B` there would
  extend its part's class (`not_linkable_B`); a link from a ray with a colour in
  `A` would extend `Δ`, as the partner ray is a free ray of some class for `B`
  (`exists_freeRay_of_normalising`) and, by H1′, the two outputs are dual
  renamings of the rays (`not_linkable_A`); an uncoloured ray has no link.
- With nothing executed first, normalisation and separation hold
  (`RawConstellation.normalising_empty`, `RawConstellation.separated_empty`).

Scope: the ray-injective reconstruction of ES2022's execution (ES2020 Def 18,
ES2022 Defs 2.19 and 2.23), under `hMGU`, for a diagram presented on the raw
`Ex_B(Φ)` (any diagram over `Ex_B(Φ)` can be re-presented there, `DiagramOver.onRaw`).
It is new mathematics, not a source definition. Not here: that isomorphic
diagrams have isomorphic expansions, the contraction in the other direction, the
correspondence of classes, and the equality of entries (#135, core parts 4c and
4d). The proofs of ES2022 Lemma 3.17 and thesis Lemma 64.9 assert saturation of
the expansion without these hypotheses; #180 shows that it can fail.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Presentations on the raw constellation -/

section Aligned

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- A **presentation of a class on `Φ` itself**: the chosen presentation,
re-presented on `Φ` with its principal solution. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.aligned
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) : d.Presentation where
  diagram := (d.chosenPresentation hMGU).diagram.transportVia
    (RawConstellation.PresentationEquiv.refl Φ)
  represents := by
    change SourceDiagram.transport (RawConstellation.PresentationEquiv.refl Φ)
      (sourceDiagramOf (d.chosenPresentation hMGU).diagram) = d.val.val
    rw [(d.chosenPresentation hMGU).represents, SourceDiagram.transport_refl]
  solution := (d.chosenPresentation hMGU).solution.transport
    (((d.chosenPresentation hMGU).diagram.represent rfl).trans
      (RawConstellation.PresentationEquiv.refl Φ))

/-- Its diagram, as a presented diagram on `Φ`. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.alignedDiagram
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) : PresentedDiagram Φ B :=
  (d.aligned hMGU).diagram.diagram

/-- It is ray-injective, as its class is. -/
theorem RayInjectiveCorrectSaturatedDiagram.aligned_rayInjective
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) :
    DiagramRayInjective (d.aligned hMGU).diagram := by
  have h := d.val.property
  rw [← (d.aligned hMGU).represents] at h
  exact h

/-- It is saturated, as its class is. -/
theorem RayInjectiveCorrectSaturatedDiagram.aligned_saturated
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) :
    RayInjectiveSaturated (⟨sourceDiagramOf (d.aligned hMGU).diagram,
      d.aligned_rayInjective hMGU⟩ : RayInjectiveDiagram (quotientOfRaw Φ) B) := by
  have h := d.property.1
  rwa [show d.val = ⟨sourceDiagramOf (d.aligned hMGU).diagram, d.aligned_rayInjective hMGU⟩ from
    Subtype.ext (d.aligned hMGU).represents.symm] at h

end Aligned

/-! ## The ports of the execution -/

section Ports

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- The class at an occurrence of the execution. -/
noncomputable def execClass (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
  (rayInjectiveExecutionRaw_occurrences hMGU).forward o

/-- **The star at an occurrence of the execution is a variant of its class's
output star**, as data. -/
noncomputable def execVariant (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence) :
    ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).VariantMap
      (outputRawStar ((execClass hMGU o).aligned hMGU).diagram.freePortOrder
        (ScopeCode.forFin _) ((execClass hMGU o).aligned hMGU).output) :=
  RawStar.Variant.toVariantMap (Quotient.exact
    ((rayInjectiveExecutionRaw_starAt hMGU o).trans (rayInjectiveExecution_eq hMGU _)))

/-- **The ray positions of a star of the execution are the free ports of its
class's aligned diagram.** -/
noncomputable def execPort (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence) :
    IndexBijection (Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1)
      {p // FreePort ((execClass hMGU o).aligned hMGU).diagram p} :=
  (execVariant hMGU o).rays.trans ((execClass hMGU o).aligned hMGU).diagram.freePortOrder

/-- The ray at a position, renamed by the variant's permutation, is the output at
the corresponding free port. -/
theorem execPort_value (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence)
    (k : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1) :
    Term.rename (execVariant hMGU o).permutation.forward
        (((rayInjectiveExecutionRaw hMGU Φ B).starAt o).2 k) =
      (((execClass hMGU o).aligned hMGU).output ((execPort hMGU o).forward k)).toSource
        (ScopeCode.forFin _) :=
  (execVariant hMGU o).maps k

end Ports

/-! ## Free rays of a presentation -/

section FreeRays

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The raw ray at a free port. -/
noncomputable def DiagramOver.freeRay (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    IndexedRay δ.raw (δ.diagram.presentation.map.vertex p.val.vertex) :=
  Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)

theorem DiagramOver.freeRay_index (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.freeRay p).index.val = p.val.position :=
  Classical.choose_spec (δ.rawRayAtAvailablePort p.val p.property.1)

/-- **An output is the free ray with the principal solution's terms substituted**,
and those terms are plain. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource_freeRay
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p}) :
    (P.output p).toSource (ScopeCode.forFin _) =
      Term.subst (fun x => (P.solution.substitution p.val.vertex x).toSource
        (ScopeCode.forFin _)) (P.diagram.freeRay p).value :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_plain
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation) (v : _) (x : Nat) :
    PlainTerm ((P.solution.substitution v x).toSource
      (ScopeCode.forFin P.diagram.diagram.presentation.graph.vertexCount)) :=
  PlainScopedTerm.toSource _ (P.solution.plain_substitution v x)

end FreeRays

/-! ## Nothing executed first -/

section Empty

/-- No ray has a colour in the empty selection. -/
theorem HasSelectedColour.not_empty {t : Term σ} : ¬ HasSelectedColour (fun _ _ => False) t := by
  induction t with
  | var x => exact fun h => h
  | app head args ih =>
      cases head with
      | plain f => exact fun ⟨i, hi⟩ => ih i hi
      | colour p f hf => exact fun h => h.elim id fun ⟨i, hi⟩ => ih i hi

/-- **Normalisation holds for the empty selection**: with no colour selected there
is no link, so each star is a one-vertex class on its own (#179). -/
theorem RawConstellation.normalising_empty (Φ : RawConstellation σ) :
    Φ.Normalising (fun _ _ => False) := by
  intro o
  have hR : DependencyEdge Φ (fun _ _ => False) → False := fun e =>
    HasSelectedColour.not_empty e.dual.1
  exact ⟨RayInjectiveCorrectSaturatedDiagram.single hR o, DiagramOver.single _ o, rfl,
    ⟨0, Nat.zero_lt_one⟩, rfl⟩

/-- Separation holds for the empty selection. -/
theorem RawConstellation.separated_empty (Φ : RawConstellation σ) (A : Bool → Nat → Prop) :
    Φ.Separated A (fun _ _ => False) :=
  fun _ _ _ _ hB => (HasSelectedColour.not_empty hB).elim

/-- The empty selection is closed under `op`. -/
theorem opClosed_empty : OpClosed (fun _ _ => False) :=
  fun _ _ h => h

end Empty

/-! ## Substitutions across scopes -/

section Terms

/-- Substituting into a ray tagged at one vertex, where the substitution there is
another substitution followed by a cross-scope one. -/
theorem ScopedTerm.subst_fromTerm_of_eq {ι κ : Type} (Θ : κ → Nat → ScopedTerm σ κ) (w : κ)
    (θ : ι → Nat → ScopedTerm σ ι) (a : ι) (η : ι → Nat → ScopedTerm σ κ)
    (h : ∀ x, Θ w x = ScopedTerm.substAcross η (θ a x)) (t : Term σ) :
    ScopedTerm.subst Θ (ScopedTerm.fromTerm w t) =
      ScopedTerm.substAcross η (ScopedTerm.subst θ (ScopedTerm.fromTerm a t)) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst Θ (ScopedTerm.fromTerm w (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.substAcross η
          (ScopedTerm.subst θ (ScopedTerm.fromTerm a (args i))))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- Substituting into a reified scoped term, renamed and tagged at one vertex, is
substituting across scopes into the scoped term. -/
theorem ScopedTerm.subst_fromTerm_rename_toSource {ι κ : Type} (τ : κ → Nat → ScopedTerm σ κ)
    (v : κ) (ρ : Nat → Nat) (c : ScopeCode ι) (U : ScopedTerm σ ι) :
    ScopedTerm.subst τ (ScopedTerm.fromTerm v (Term.rename ρ (U.toSource c))) =
      ScopedTerm.substAcross (fun b y => τ v (ρ (c.encode b y))) U := by
  induction U with
  | var b y => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.subst τ (ScopedTerm.fromTerm v (Term.rename ρ ((args i).toSource c)))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross (fun b y => τ v (ρ (c.encode b y))) (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

end Terms

/-! ## The expansion -/

/-- A ray at an index, under another name of the index. -/
private def IndexedRay.renameIndex {R : RawConstellation σ} {i j : Nat} (h : i = j)
    (r : IndexedRay R i) : IndexedRay R j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

section Expansion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f))

/-- The occurrence of the execution at a vertex. -/
noncomputable def vertexOcc (v : Fin δ.presentation.graph.vertexCount) :
    (rayInjectiveExecutionRaw hMGU Φ B).Occurrence :=
  ⟨δ.presentation.map.vertex v, δ.presentation.map.vertexDefined v⟩

/-- The class at a vertex. -/
noncomputable abbrev vertexClass (v : Fin δ.presentation.graph.vertexCount) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
  execClass hMGU (vertexOcc hMGU δ v)

/-- The ray at an end of an edge, at the end's vertex: its source end (`true`) or
its target end (`false`). -/
noncomputable def endRay (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → IndexedRay (rayInjectiveExecutionRaw hMGU Φ B)
      (δ.presentation.map.vertex (cond b (δ.presentation.graph.source g)
        (δ.presentation.graph.target g)))
  | true => (δ.presentation.map.edge g).left.renameIndex (δ.presentation.map.preservesSource g)
  | false => (δ.presentation.map.edge g).right.renameIndex (δ.presentation.map.preservesTarget g)

/-- The vertex of an end of an edge. -/
abbrev endVertex (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source g) (δ.presentation.graph.target g)

/-- The free port of the class's aligned diagram at an end of an edge. -/
noncomputable def endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    {p // FreePort ((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).diagram p} :=
  (execPort hMGU (vertexOcc hMGU δ (endVertex hMGU δ g b))).forward (endRay hMGU δ g b).position

/-- The source ray at an end of an edge. -/
noncomputable def endSource (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    IndexedRay Φ ((vertexClass hMGU δ (endVertex hMGU δ g b)).alignedDiagram hMGU
      |>.presentation.map.vertex (endPort hMGU δ g b).val.vertex) :=
  ((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).diagram.freeRay (endPort hMGU δ g b)

/-- An edge's ray at its end is the output at its free port, renamed. -/
theorem endRay_value (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Term.rename (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g b))).permutation.forward
        (endRay hMGU δ g b).value =
      Term.subst (fun x =>
          (((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).solution.substitution
            (endPort hMGU δ g b).val.vertex x).toSource (ScopeCode.forFin _))
        (endSource hMGU δ g b).value := by
  rw [(endRay hMGU δ g b).value_eq]
  exact (execPort_value hMGU _ _).trans
    (((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).output_toSource_freeRay _)

/-- **The source rays at the two ends of an edge are dual**: the edge's rays are
renamed plain instances of them. -/
theorem endSource_dual (g : Fin δ.presentation.graph.edgeCount) :
    Dual (fun p f => A p f ∨ B p f) (endSource hMGU δ g true).value
      (endSource hMGU δ g false).value := by
  have h := dual_rename _ _ _ (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g true))).permutation
    (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g false))).permutation
    (δ.presentation.map.edge g).dual
  change Dual _ (Term.rename _ (endRay hMGU δ g true).value)
    (Term.rename _ (endRay hMGU δ g false).value) at h
  rw [endRay_value, endRay_value] at h
  exact SourceDualDescent.dual_of_subst _ _ _ _ _
    (HasSelectedColour.of_subst_plain
      (fun x => ((vertexClass hMGU δ (endVertex hMGU δ g true)).aligned hMGU).output_plain _ x) h.1)
    (HasSelectedColour.of_subst_plain
      (fun x => ((vertexClass hMGU δ (endVertex hMGU δ g false)).aligned hMGU).output_plain _ x)
      h.2.1) h

/-- The link at an edge: the two source rays. -/
noncomputable def edgeLink (g : Fin δ.presentation.graph.edgeCount) :
    DependencyEdge Φ (fun p f => A p f ∨ B p f) where
  source := _
  target := _
  left := endSource hMGU δ g true
  right := endSource hMGU δ g false
  dual := endSource_dual hMGU δ g

/-- **The expansion's gluing data**: the aligned diagrams of the classes at `Δ`'s
vertices, and a link for each of `Δ`'s edges. -/
noncomputable def expansionData : GluingData Φ B (fun p f => A p f ∨ B p f) where
  mono := fun _ _ h => Or.inr h
  parts := δ.presentation.graph.vertexCount
  part := fun v => (vertexClass hMGU δ v).alignedDiagram hMGU
  links := δ.presentation.graph.edgeCount
  linkSource := δ.presentation.graph.source
  linkTarget := δ.presentation.graph.target
  sourceVertex := fun g => (endPort hMGU δ g true).val.vertex
  targetVertex := fun g => (endPort hMGU δ g false).val.vertex
  link := edgeLink hMGU δ
  link_source := fun _ => rfl
  link_target := fun _ => rfl

theorem endSource_index (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    (endSource hMGU δ g b).index.val = (endPort hMGU δ g b).val.position :=
  DiagramOver.freeRay_index _ _

theorem endRay_index (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (endRay hMGU δ g b).index.val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position
  | true => rfl
  | false => rfl

theorem linkEnd_expansion (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (expansionData hMGU δ).linkEnd g b =
      (⟨endVertex hMGU δ g b, (endPort hMGU δ g b).val.vertex⟩, (endPort hMGU δ g b).val.position)
  | true => by
      change (_, (endSource hMGU δ g true).index.val) = _
      rw [endSource_index]
      rfl
  | false => by
      change (_, (endSource hMGU δ g false).index.val) = _
      rw [endSource_index]
      rfl

/-- **No part edge uses an end of a link**: the ends are free ports. -/
theorem expansion_ends_free (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ¬ (expansionData hMGU δ).PartPortUsed ((expansionData hMGU δ).linkEnd g b).1.1
      ((expansionData hMGU δ).linkEnd g b).1.2 ((expansionData hMGU δ).linkEnd g b).2 := by
  rw [linkEnd_expansion]
  rintro ⟨f, hf⟩
  exact (endPort hMGU δ g b).property.2 ⟨f, hf⟩

open Classical in
/-- The position, in the star of the execution at a vertex, of a free port of its
class's aligned diagram, and `0` at any other port. -/
noncomputable def portPosition (v : Fin δ.presentation.graph.vertexCount)
    (q : RayPort ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.graph) : Nat :=
  if h : FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram q then
    ((execPort hMGU (vertexOcc hMGU δ v)).backward ⟨q, h⟩).val
  else 0

theorem portPosition_endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    portPosition hMGU δ (endVertex hMGU δ g b) (endPort hMGU δ g b).val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position := by
  unfold portPosition
  rw [dite_eq_left (endPort hMGU δ g b).property]
  change ((execPort hMGU _).backward ((execPort hMGU _).forward (endRay hMGU δ g b).position)).val = _
  rw [(execPort hMGU _).leftInv]
  exact endRay_index hMGU δ g b

/-- The port of `Δ` an end of a link comes from. -/
noncomputable def endOrigin (e : (expansionData hMGU δ).Vertex × Nat) :
    Fin δ.presentation.graph.vertexCount × Nat :=
  (e.1.1, portPosition hMGU δ e.1.1 ⟨e.1.2, e.2⟩)

theorem endOrigin_linkEnd (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    endOrigin hMGU δ ((expansionData hMGU δ).linkEnd g b) =
      (endVertex hMGU δ g b,
        (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) := by
  rw [linkEnd_expansion]
  exact Prod.ext rfl (portPosition_endPort hMGU δ g b)

/-- **No two ends of links are at one port**, as `Δ` is ray-injective. -/
theorem expansion_ends_distinct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (g' : Fin δ.presentation.graph.edgeCount) (b' : Bool)
    (h : (expansionData hMGU δ).linkEnd g b = (expansionData hMGU δ).linkEnd g' b') :
    g = g' ∧ b = b' := by
  have h' := congrArg (endOrigin hMGU δ) h
  rw [endOrigin_linkEnd, endOrigin_linkEnd] at h'
  have hport : ∀ (e : Fin δ.presentation.graph.edgeCount) (c : Bool),
      cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e) =
        ⟨endVertex hMGU δ e c,
          (cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e)).position⟩ := by
    intro e c
    cases c <;> rfl
  have hused : ∀ (e : Fin δ.presentation.graph.edgeCount) (c : Bool),
      PortUsedBy (presentedDiagramOver δ)
        (cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e)) e := by
    intro e c
    cases c
    · exact Or.inr rfl
    · exact Or.inl rfl
  have heq : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) =
      cond b' (δ.presentation.leftPort g') (δ.presentation.rightPort g') := by
    rw [hport g b, hport g' b']
    exact RayPort.ext (congrArg Prod.fst h') (congrArg Prod.snd h')
  have hg : g = g' := hi _ g g' (hused g b) (heq ▸ hused g' b')
  subst hg
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd heq.symm (δ.rayLinksSimple.1 g)
  · exact absurd heq (δ.rayLinksSimple.1 g)
  · rfl

/-- **The expansion, as a gluing.** -/
noncomputable def expansion (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    Gluing Φ B (fun p f => A p f ∨ B p f) where
  toGluingData := expansionData hMGU δ
  skeleton_connected := δ.connected
  ends_free := expansion_ends_free hMGU δ
  ends_distinct := expansion_ends_distinct hMGU δ hi

/-- **The expanded diagram**, over `Φ`'s constellation. -/
noncomputable def expandedDiagram (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    DiagramOver (quotientOfRaw Φ) (fun p f => A p f ∨ B p f) :=
  (expansion hMGU δ hi).diagramOver rfl

/-- **It is ray-injective**, as the classes are. -/
theorem expandedDiagram_rayInjective (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    DiagramRayInjective (expandedDiagram hMGU δ hi) :=
  (expansion hMGU δ hi).rayInjective rfl fun v => (vertexClass hMGU δ v).aligned_rayInjective hMGU

/-! ### Correctness -/

/-- The number of vertices of the aligned diagram at a vertex. -/
noncomputable abbrev partSize (v : Fin δ.presentation.graph.vertexCount) : Nat :=
  ((vertexClass hMGU δ v).aligned hMGU).diagram.diagram.presentation.graph.vertexCount

/-- A substitution on `Δ`'s vertices, read at a part through the variant of its
star, and moved to another scope by `κ`. -/
noncomputable def partLift {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (v : Fin δ.presentation.graph.vertexCount) :
    Fin (partSize hMGU δ v) → Nat → ScopedTerm σ W :=
  fun b y => ScopedTerm.substAcross κ (τ v
    ((execVariant hMGU (vertexOcc hMGU δ v)).permutation.backward
      ((ScopeCode.forFin (partSize hMGU δ v)).encode b y)))

/-- At an end of an edge, `Δ`'s equation side, moved by `κ`, is the part's
output side with `partLift` substituted. -/
theorem endEquation_side {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ScopedTerm.substAcross κ (ScopedTerm.subst τ (ScopedTerm.fromTerm (endVertex hMGU δ g b)
        (Term.underlying (endRay hMGU δ g b).value))) =
      ScopedTerm.substAcross (partLift hMGU δ τ κ (endVertex hMGU δ g b))
        (ScopedTerm.subst ((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).solution.substitution
          (ScopedTerm.fromTerm (endPort hMGU δ g b).val.vertex
            (Term.underlying (endSource hMGU δ g b).value))) := by
  let P := (vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU
  let ρ := (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g b))).permutation
  let c := ScopeCode.forFin (partSize hMGU δ (endVertex hMGU δ g b))
  let a := (endPort hMGU δ g b).val.vertex
  have hray : (endRay hMGU δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm a (endSource hMGU δ g b).value)).toSource c) := by
    rw [← Term.rename_backward_forward ρ (endRay hMGU δ g b).value, endRay_value,
      SourceDualDescent.toSource_subst_fromTerm]
  have hund : Term.underlying (endRay hMGU δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm a (Term.underlying (endSource hMGU δ g b).value))).toSource c) := by
    rw [hray, Term.underlying_rename, ScopedTerm.toSource_underlying,
      ScopedTerm.underlying_subst_plain _ P.solution.plain_substitution,
      ScopedTerm.fromTerm_underlying]
  rw [hund, ScopedTerm.subst_fromTerm_rename_toSource, ScopedTerm.substAcross_substAcross]
  rfl

/-- **The parts' principal solutions, followed by a substitution `τ` on `Δ`'s
vertices** read through the variants of the stars and moved to the expansion's
scope by `κ`: at a vertex of a part, the part's principal solution, then `τ`. -/
noncomputable def liftSolution (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount)) :
    Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount) :=
  fun w x => ScopedTerm.substAcross
    (partLift hMGU δ τ κ ((expansion hMGU δ hi).vertexNumbering.forward w).1)
    (((vertexClass hMGU δ ((expansion hMGU δ hi).vertexNumbering.forward w).1).aligned
      hMGU).solution.substitution ((expansion hMGU δ hi).vertexNumbering.forward w).2 x)

/-- At a vertex of a part, it is the part's principal solution followed by `partLift`. -/
theorem liftSolution_embed (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount))
    (v : Fin δ.presentation.graph.vertexCount) (a : Fin (partSize hMGU δ v)) (x : Nat) :
    liftSolution hMGU δ hi τ κ ((expansion hMGU δ hi).embed v a) x =
      ScopedTerm.substAcross (partLift hMGU δ τ κ v)
        (((vertexClass hMGU δ v).aligned hMGU).solution.substitution a x) := by
  show ScopedTerm.substAcross
      (partLift hMGU δ τ κ ((expansion hMGU δ hi).vertexNumbering.forward
        ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).1)
      (((vertexClass hMGU δ ((expansion hMGU δ hi).vertexNumbering.forward
        ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).1).aligned
          hMGU).solution.substitution
        ((expansion hMGU δ hi).vertexNumbering.forward
          ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).2 x) = _
  rw [(expansion hMGU δ hi).vertexNumbering.rightInv]

/-- **It solves the expansion** when `τ` solves `Δ`, whatever `κ` is. -/
theorem liftSolution_solves (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hτ : ∀ g, ScopedEquation.Satisfied τ ((presentedDiagramOver δ).underlyingEquation g))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount)) :
    ∀ e, ScopedEquation.Satisfied (liftSolution hMGU δ hi τ κ)
      ((expandedDiagram hMGU δ hi).underlyingEquation e) := by
  let G := expansion hMGU δ hi
  let θ := fun v : Fin δ.presentation.graph.vertexCount =>
    ((vertexClass hMGU δ v).aligned hMGU).solution.substitution
  have hΘ := liftSolution_embed hMGU δ hi τ κ
  refine (G.satisfied_iff rfl _).mpr ⟨fun v f => ?_, fun g => ?_⟩
  · have hfun : (fun a x => liftSolution hMGU δ hi τ κ (G.embed v a) x) =
        fun a x => ScopedTerm.substAcross (partLift hMGU δ τ κ v) (θ v a x) := by
      funext a x
      exact hΘ v a x
    rw [hfun]
    exact (ScopedTerm.substAcross_comp (θ v) (partLift hMGU δ τ κ v) _).symm.trans
      ((congrArg (ScopedTerm.substAcross (partLift hMGU δ τ κ v))
        (((vertexClass hMGU δ v).aligned hMGU).solution.solves f)).trans
        (ScopedTerm.substAcross_comp (θ v) (partLift hMGU δ τ κ v) _))
  · rw [G.underlyingEquation_linkEdge rfl g]
    change ScopedTerm.subst (liftSolution hMGU δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort hMGU δ g true).val.vertex)
          (Term.underlying (endSource hMGU δ g true).value)) =
      ScopedTerm.subst (liftSolution hMGU δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort hMGU δ g false).val.vertex)
          (Term.underlying (endSource hMGU δ g false).value))
    exact (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).trans
      ((endEquation_side hMGU δ τ κ g true).symm.trans
        ((congrArg (ScopedTerm.substAcross κ) (hτ g)).trans
          ((endEquation_side hMGU δ τ κ g false).trans
            (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).symm)))

/-- **If `Δ` is correct, so is its expansion**: the parts' principal solutions,
followed by `Δ`'s solution read through the variants of its stars, solve the
expansion's equations (`liftSolution_solves`). -/
theorem expandedDiagram_correct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022) :
    (expandedDiagram hMGU δ hi).correct2022 := by
  obtain ⟨τ, hτ⟩ := hc
  have hN : 0 < (expansion hMGU δ hi).graph.vertexCount :=
    ((expansion hMGU δ hi).graph_connected (expansion hMGU δ hi).skeleton_connected).1
  exact ⟨liftSolution hMGU δ hi τ (fun _ y => .var ⟨0, hN⟩ y),
    liftSolution_solves hMGU δ hi τ hτ _⟩

/-! ### Saturation -/

/-- **The end of a link at a port of `Δ`**: an end of an edge of `Δ` at the port
of position `k` of a vertex `v` is the corresponding free port of `v`'s part. -/
theorem linkEnd_of_port (v : Fin δ.presentation.graph.vertexCount)
    (k : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ v)).1)
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (h : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) = ⟨v, k.val⟩) :
    (expansionData hMGU δ).linkEnd g b =
      (⟨v, ((execPort hMGU (vertexOcc hMGU δ v)).forward k).val.vertex⟩,
        ((execPort hMGU (vertexOcc hMGU δ v)).forward k).val.position) := by
  rw [linkEnd_expansion]
  have hv : endVertex hMGU δ g b = v := by
    have := congrArg RayPort.vertex h
    cases b <;> exact this
  have hk : (endRay hMGU δ g b).position.val = k.val :=
    (endRay_index hMGU δ g b).trans (congrArg RayPort.position h)
  have gen : ∀ (w : Fin δ.presentation.graph.vertexCount)
      (k' : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ w)).1),
      w = v → k'.val = k.val →
      ((⟨w, ((execPort hMGU (vertexOcc hMGU δ w)).forward k').val.vertex⟩,
          ((execPort hMGU (vertexOcc hMGU δ w)).forward k').val.position) :
        (expansionData hMGU δ).Vertex × Nat) =
        (⟨v, ((execPort hMGU (vertexOcc hMGU δ v)).forward k).val.vertex⟩,
          ((execPort hMGU (vertexOcc hMGU δ v)).forward k).val.position) := by
    rintro w k' rfl hk'
    rw [Fin.ext hk']
  exact gen _ (endRay hMGU δ g b).position hv hk

/-- **A free port of a part that no link uses comes from a free port of `Δ`.** -/
theorem port_free_of_noLink (v : Fin δ.presentation.graph.vertexCount)
    (q : {p // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram p})
    (hnolink : ∀ g b, (expansionData hMGU δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position)) :
    ¬ PortIncident (presentedDiagramOver δ)
      ⟨v, ((execPort hMGU (vertexOcc hMGU δ v)).backward q).val⟩ := by
  rintro ⟨g, hg⟩
  have hq : (execPort hMGU (vertexOcc hMGU δ v)).forward
      ((execPort hMGU (vertexOcc hMGU δ v)).backward q) = q :=
    (execPort hMGU (vertexOcc hMGU δ v)).rightInv q
  rcases hg with hg | hg
  · apply hnolink g true
    rw [linkEnd_of_port hMGU δ v _ g true hg, hq]
  · apply hnolink g false
    rw [linkEnd_of_port hMGU δ v _ g false hg, hq]

/-- **A ray with a colour in `A` is a free ray of some class for `B`**, under
normalisation: the class containing its star (`RawConstellation.Normalising`) has
no `B`-link at it, as the ray has no colour in `B`. -/
theorem exists_freeRay_of_normalising (hobj : Φ.Objective) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hnorm : Φ.Normalising B) {j : Nat} (t : IndexedRay Φ j) (hAt : HasSelectedColour A t.value) :
    ∃ o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence,
      ∃ q : {p // FreePort ((execClass hMGU o).aligned hMGU).diagram p},
        ∃ t' : IndexedRay Φ (((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex
            q.val.vertex),
          t'.index.val = q.val.position ∧ t'.value = t.value := by
  obtain ⟨d', δ', hδ', v', hv'⟩ := hnorm t.occurrence
  let o := (rayInjectiveExecutionRaw_occurrences hMGU).backward d'
  have he : execClass hMGU o = d' := (rayInjectiveExecutionRaw_occurrences hMGU).rightInv d'
  let D := ((execClass hMGU o).aligned hMGU).diagram
  have hcls : sourceDiagramOf δ' = sourceDiagramOf D := by
    rw [hδ', ((execClass hMGU o).aligned hMGU).represents, he]
  obtain ⟨iso⟩ := Quotient.exact hcls
  let w := iso.vertex.forward v'
  have hw : D.diagram.presentation.map.vertex w = j := (iso.starLabel v').symm.trans hv'
  let t' : IndexedRay Φ (D.diagram.presentation.map.vertex w) := t.renameIndex hw.symm
  have hnotB : ¬ HasSelectedColour B t.value :=
    ObjectiveRay.not_hasSelectedColour_of_disjoint hdisj (hobj t) hAt
  have hfree : FreePort D ⟨w, t.index.val⟩ := by
    refine ⟨portAvailable_of_ray D ⟨w, t.index.val⟩ t' rfl, ?_⟩
    rintro ⟨e, he | he⟩
    · have hsrc : (D.diagram.presentation.map.edge e).source = D.diagram.presentation.map.vertex w := by
        rw [D.diagram.presentation.map.preservesSource e]
        exact congrArg (fun p : RayPort D.diagram.presentation.graph =>
          D.diagram.presentation.map.vertex p.vertex) he
      have hval : (D.diagram.presentation.map.edge e).left.value = t.value :=
        IndexedRay.value_eq_of_position ((D.diagram.presentation.map.edge e).left.renameIndex hsrc) t'
          (congrArg RayPort.position he)
      exact hnotB (hval ▸ (D.diagram.presentation.map.edge e).dual.1)
    · have htgt : (D.diagram.presentation.map.edge e).target = D.diagram.presentation.map.vertex w := by
        rw [D.diagram.presentation.map.preservesTarget e]
        exact congrArg (fun p : RayPort D.diagram.presentation.graph =>
          D.diagram.presentation.map.vertex p.vertex) he
      have hval : (D.diagram.presentation.map.edge e).right.value = t.value :=
        IndexedRay.value_eq_of_position ((D.diagram.presentation.map.edge e).right.renameIndex htgt) t'
          (congrArg RayPort.position he)
      exact hnotB (hval ▸ (D.diagram.presentation.map.edge e).dual.2.1)
  exact ⟨o, ⟨⟨w, t.index.val⟩, hfree⟩, t', rfl, rfl⟩

/-- **A link for `B` at a free port of a part contradicts the part's saturation.** -/
theorem not_linkable_B (v : Fin δ.presentation.graph.vertexCount)
    (q : {p // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram p})
    (s : IndexedRay Φ (((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.map.vertex
      q.val.vertex))
    (hs : s.index.val = q.val.position) {j : Nat} (t : IndexedRay Φ j) (out : Bool)
    (hdual : cond out (Dual B s.value t.value) (Dual B t.value s.value)) : False := by
  let P := (vertexClass hMGU δ v).aligned hMGU
  cases out with
  | true =>
      let e : DependencyEdge P.diagram.raw B :=
        { source := _, target := j, left := s, right := t, dual := hdual }
      exact not_rayInjectiveSaturated_of_linkable P.diagram
        ((vertexClass hMGU δ v).aligned_rayInjective hMGU) q.val.vertex true e rfl
        (by change ¬ PortIncident P.diagram ⟨q.val.vertex, s.index.val⟩
            rw [hs]
            exact q.property.2)
        ((vertexClass hMGU δ v).aligned_saturated hMGU)
  | false =>
      let e : DependencyEdge P.diagram.raw B :=
        { source := j, target := _, left := t, right := s, dual := hdual }
      exact not_rayInjectiveSaturated_of_linkable P.diagram
        ((vertexClass hMGU δ v).aligned_rayInjective hMGU) q.val.vertex false e rfl
        (by change ¬ PortIncident P.diagram ⟨q.val.vertex, s.index.val⟩
            rw [hs]
            exact q.property.2)
        ((vertexClass hMGU δ v).aligned_saturated hMGU)

/-- **A link for `A ∪ B` from a ray with a colour in `A`, at a free port of a part
that no link uses, contradicts `Δ`'s saturation**, under H1′ and normalisation:
the partner ray is a free ray of a class for `B`, and the two
outputs, renamings of the rays, are dual in `Ex_B(Φ)`. -/
theorem not_linkable_A (hobj : Φ.Objective) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)))
    (v : Fin δ.presentation.graph.vertexCount)
    (q : {p // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram p})
    (hnolink : ∀ g b, (expansionData hMGU δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position))
    (s : IndexedRay Φ (((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.map.vertex
      q.val.vertex))
    (hs : s.index.val = q.val.position) {j : Nat} (t : IndexedRay Φ j)
    (hAs : HasSelectedColour A s.value) (hAt : HasSelectedColour A t.value) (out : Bool)
    (hdual : cond out (Dual (fun p f => A p f ∨ B p f) s.value t.value)
      (Dual (fun p f => A p f ∨ B p f) t.value s.value)) : False := by
  obtain ⟨o', q', t', ht', htv⟩ := exists_freeRay_of_normalising hMGU hobj hdisj hnorm t hAt
  let P := (vertexClass hMGU δ v).aligned hMGU
  let P' := (execClass hMGU o').aligned hMGU
  let k := (execPort hMGU (vertexOcc hMGU δ v)).backward q
  let k' := (execPort hMGU o').backward q'
  have hEk : Term.rename (execVariant hMGU (vertexOcc hMGU δ v)).permutation.forward
      (((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ v)).2 k) =
      (P.output q).toSource (ScopeCode.forFin _) := by
    rw [execPort_value]
    exact congrArg (fun x => (P.output x).toSource (ScopeCode.forFin _))
      ((execPort hMGU (vertexOcc hMGU δ v)).rightInv q)
  have hEk' : Term.rename (execVariant hMGU o').permutation.forward
      (((rayInjectiveExecutionRaw hMGU Φ B).starAt o').2 k') =
      (P'.output q').toSource (ScopeCode.forFin _) := by
    rw [execPort_value]
    exact congrArg (fun x => (P'.output x).toSource (ScopeCode.forFin _))
      ((execPort hMGU o').rightInv q')
  have hAt' : HasSelectedColour A t'.value := htv ▸ hAt
  cases out with
  | true =>
      have h := (P.output_dual_iff (fun p f => A p f ∨ B p f) hren P' q q' s hs t' ht' hAs hAt').mpr
        (htv ▸ hdual)
      rw [← hEk, ← hEk'] at h
      let e : DependencyEdge (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f) :=
        { source := (vertexOcc hMGU δ v).val
          target := o'.val
          left := (rayInjectiveExecutionRaw hMGU Φ B).rayAt (vertexOcc hMGU δ v) k
          right := (rayInjectiveExecutionRaw hMGU Φ B).rayAt o' k'
          dual := (dual_rename_iff _ _ _ _ _).mp h }
      exact not_rayInjectiveSaturated_of_linkable (presentedDiagramOver δ) hi v true e rfl
        (port_free_of_noLink hMGU δ v q hnolink) hsat
  | false =>
      have h := (P'.output_dual_iff (fun p f => A p f ∨ B p f) hren P q' q t' ht' s hs hAt' hAs).mpr
        (htv ▸ hdual)
      rw [← hEk, ← hEk'] at h
      let e : DependencyEdge (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f) :=
        { source := o'.val
          target := (vertexOcc hMGU δ v).val
          left := (rayInjectiveExecutionRaw hMGU Φ B).rayAt o' k'
          right := (rayInjectiveExecutionRaw hMGU Φ B).rayAt (vertexOcc hMGU δ v) k
          dual := (dual_rename_iff _ _ _ _ _).mp h }
      exact not_rayInjectiveSaturated_of_linkable (presentedDiagramOver δ) hi v false e rfl
        (port_free_of_noLink hMGU δ v q hnolink) hsat

/-- **If `Δ` is saturated, so is its expansion**, inside the fragment, under H1′
and normalisation (`expandedDiagram_saturated`): no free port of the
expansion can be linked (`rayInjectiveSaturated_of_not_linkable`). A link for `B`
there would extend its part's class; a link from a ray with a colour in `A` would
extend `Δ`; an uncoloured ray has no link. -/
theorem expandedDiagram_saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f))) :
    RayInjectiveSaturated (⟨sourceDiagramOf (expandedDiagram hMGU δ hi),
      expandedDiagram_rayInjective hMGU δ hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨qv, pos⟩ hq ⟨out, d, hd, hpos⟩
  obtain ⟨v, a, rfl⟩ := (expansion hMGU δ hi).vertex_cases qv
  have hlabel : (expandedDiagram hMGU δ hi).diagram.presentation.map.vertex
      ((expansion hMGU δ hi).embed v a) =
      ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.map.vertex a :=
    (expansion hMGU δ hi).label_embed v a
  cases out with
  | true =>
      have hd' : d.source = ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.map.vertex a :=
        hd.trans hlabel
      have hqfree : FreePort (expandedDiagram hMGU δ hi) ⟨(expansion hMGU δ hi).embed v a, pos⟩ :=
        ⟨portAvailable_of_ray _ _ (d.left.renameIndex hd) hpos, hq⟩
      obtain ⟨hpart, hnolink⟩ := ((expansion hMGU δ hi).freePort_embed_iff rfl v a pos).mp hqfree
      let q : {p // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram p} := ⟨⟨a, pos⟩, hpart⟩
      rcases ObjectiveRay.dual_union hA hB (hobj d.left) (hobj d.right) d.dual with hAd | hBd
      · exact not_linkable_A hMGU δ hobj hdisj hren hnorm hi hsat v q hnolink
          (d.left.renameIndex hd') hpos d.right hAd.1 hAd.2.1 true d.dual
      · exact not_linkable_B hMGU δ v q (d.left.renameIndex hd') hpos d.right true hBd
  | false =>
      have hd' : d.target = ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.map.vertex a :=
        hd.trans hlabel
      have hqfree : FreePort (expandedDiagram hMGU δ hi) ⟨(expansion hMGU δ hi).embed v a, pos⟩ :=
        ⟨portAvailable_of_ray _ _ (d.right.renameIndex hd) hpos, hq⟩
      obtain ⟨hpart, hnolink⟩ := ((expansion hMGU δ hi).freePort_embed_iff rfl v a pos).mp hqfree
      let q : {p // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram p} := ⟨⟨a, pos⟩, hpart⟩
      rcases ObjectiveRay.dual_union hA hB (hobj d.left) (hobj d.right) d.dual with hAd | hBd
      · exact not_linkable_A hMGU δ hobj hdisj hren hnorm hi hsat v q hnolink
          (d.right.renameIndex hd') hpos d.left hAd.2.1 hAd.1 false d.dual
      · exact not_linkable_B hMGU δ v q (d.right.renameIndex hd') hpos d.left false hBd

end Expansion

end TranscendentalSyntax.SourceStellar
