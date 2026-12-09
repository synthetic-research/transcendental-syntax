import TranscendentalSyntax.EnrichedExecution
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.ExecutionRecolouring

/-!
# Enriched execution: the paper's diagrams, read on labels

`EnrichedExecution` reads a diagram's edges on **values**, as the library's diagrams read rays
(HAP's representation R2). The paper's Def `enriched-execution` reads them on **labels**: a
diagram over `X` for `B` is a diagram over the stars of `L` whose edges join ports with labels
dual for `B`; it is correct when the equations between the values at the ends of its edges
have a solution, the values of each vertex renamed apart from those of the others; and
saturated when no free port has a label dual for `B` to an obligation. The review made the
correspondence between the two readings M1's acceptance criterion (#58 record 7540076431).
This module states the paper's reading without value duality and proves the correspondence:
for objective values meeting (W1), the two readings have the same correct diagrams, by maps
that keep the graph, the star indices and the positions, and the same classes, with the same
residuals, entries and labelled entries.

- **Diagrams over two constellations with the same ports.** A `DiagramOverCorrespondence`
  between diagrams over two constellations is a bijection of vertices keeping star indices and
  one of edges keeping each link's two ports, the fields of `DiagramOverIsomorphism` across
  constellations. Correspondences invert and compose (`DiagramOverCorrespondence.symm`,
  `DiagramOverCorrespondence.trans`) and keep ray-injectivity
  (`DiagramOverCorrespondence.rayInjective_iff`); between constellations of the same shape they
  keep available and free ports (`DiagramOverCorrespondence.portAvailable_iff`,
  `DiagramOverCorrespondence.freePort_iff`). Equations and residuals are read on any raw
  constellation at the star indices and positions of a diagram's ports
  (`DiagramOver.rayTermOn`, `DiagramOver.equationOn`, `DiagramOver.labelledResidualOn`), and
  correspondences carry the solvability of these equations
  (`DiagramOverCorrespondence.familySolvable_equationOn_iff`). Read on two presentations of one
  constellation, the equations differ by a renaming at each vertex
  (`DiagramOver.equationOn_renameLocal`), principal solutions are carried through it
  (`ScopedEquation.PrincipalFamilySolution.renameLocal`,
  `ScopedEquation.PrincipalFamilySolution.unrenameLocal`), and the residuals agree
  (`DiagramOver.labelledResidualOn_rename`).
- **The paper's diagrams** (Def `enriched-execution`). The label constellation has the shape of
  the values, with the label at each star index and position where there is a ray
  (`EnrichedObject.labelConstellation`). The paper's diagrams are the library's diagrams over it
  (`EnrichedObject.LabelDiagram`). Correctness solves the underlying equations of the values at
  the same star indices and positions, one scope per vertex (`EnrichedObject.LabelCorrectAt`).
  Saturation reads the labels at the free ports against the obligations
  (`EnrichedObject.SaturatedOn`, `EnrichedObject.LabelSaturatedAt`). Both are invariant under
  isomorphism (`EnrichedObject.labelCorrectAt_of_iso`, `EnrichedObject.saturatedOn_of_iso`), so
  they are properties of classes (`EnrichedObject.LabelCorrect`, `EnrichedObject.LabelSaturated`).
  The classes `Cl_B(X)` are `LabelClass`, with presentations (`LabelClass.Presentation`), the
  residual (`LabelClass.Presentation.residual`: each value of a free port under the principal
  solution, each label unchanged), entries (`LabelClass.HasEntry`), labelled entries
  (`LabelClass.HasLabelledEntry`) and the set of entries (`EnrichedObject.LabelEntries`).
- **The edge lemmas**, for objective values meeting (W1). Value-dual rays have label-dual labels
  (`EnrichedObject.edgeValueLabel`), and label-dual labels whose values' underlying equation is
  solved in per-vertex scopes have dual values (`EnrichedObject.edgeLabelValue`).
- **The diagram maps**, for objective values meeting (W1). By the edge lemmas, a correct diagram
  over `X` is a diagram over the values with the same graph, star indices and positions
  (`EnrichedObject.valueDiagramOf`, `EnrichedObject.valueCorrespondence`), and a diagram over
  the values is one over `X` (`EnrichedObject.labelDiagramOf`,
  `EnrichedObject.labelCorrespondence`); the two maps are inverse up to isomorphism
  (`EnrichedObject.labelDiagramOf_valueDiagramOf`,
  `EnrichedObject.valueDiagramOf_labelDiagramOf`). Every correspondence keeps ray-injectivity,
  the free ports, the value and the label at each port, correctness, and saturation, read on the
  values' side as `EnrichedObject.SaturatedAt` (`EnrichedObject.correspondenceKeeps`); it
  determines each side up to isomorphism, and isomorphisms carry it
  (`EnrichedObject.correspondenceUnique`). So the correct diagrams correspond
  (`EnrichedObject.correctDiagramsCorrespond`), and so do presentations, with the same labelled
  residual (`EnrichedObject.presentationsCorrespond`).
- **The class bijection**, for objective values meeting (W1). Each class of `Cl_B(X)`
  corresponds to exactly one class of `EnrichedClass X B`, and conversely
  (`LabelClass.Corresponds`, `EnrichedObject.exists_corresponds`,
  `EnrichedObject.exists_corresponded`, `LabelClass.Corresponds.unique_right`,
  `LabelClass.Corresponds.unique_left`), which gives a bijection keeping entries and labelled
  entries (`EnrichedObject.classesCorrespond`).
- **Edges under isomorphisms and over the values**, moved here from `EnrichedExecutionComponents`
  by #58 record 7552934197. An isomorphism renames the rays of each edge, up to reversal
  (`DiagramOverIsomorphism.edge_values_rename`), and the rays of an edge of a diagram over the
  values are values, renamed (`EnrichedObject.edge_values_across`). Neither uses a hypothesis, and
  neither depends on `Classical.choice`.
- **The targets** (M1's gate), each proved by the theorem of the same name in lower case:
  `EnrichedObject.EdgeValueLabel`, `EnrichedObject.EdgeLabelValue`,
  `EnrichedObject.CorrectDiagramsCorrespond`, `EnrichedObject.CorrespondenceKeeps`,
  `EnrichedObject.CorrespondenceUnique`, `EnrichedObject.PresentationsCorrespond` and
  `EnrichedObject.ClassesCorrespond`.

**Hypotheses.** Objective values (`RawConstellation.Objective`) and (W1)
(`EnrichedObject.WellLabelled`) are used by the edge lemmas: `EnrichedObject.edgeValueLabel`
uses (W1)'s head colours and instances, `EnrichedObject.edgeLabelValue` its instances only.
Through them the diagram maps, `EnrichedObject.correctDiagramsCorrespond`,
`EnrichedObject.presentationsCorrespond` and the class bijection use both.
`EnrichedObject.correspondenceKeeps` and `EnrichedObject.correspondenceUnique` use neither.

**Readings.**
- "Each label has variables of its own and is taken up to renaming on its own" (Def
  `enriched`(2)) is read as invariance: the labels of one star sit in one raw star of the label
  constellation and may share variables there, but nothing reads that sharing. Edges compare two
  labels by `Dual`, which renames its two sides apart and is invariant under renaming each side
  on its own (`dual_rename_iff`); saturation compares one label with an obligation by `Dual`;
  labelled entries rename each label on its own (`LabelledStar.Iso`); and correctness and
  residuals read values, not labels.
- "The values of each vertex being renamed apart from those of the others" is read as the
  library's scopes: one scope per vertex (`ScopedTerm.fromTerm`), so two vertices at one star
  have their values renamed apart, and the two ends of a loop share the scope of their vertex.
- Classes are isomorphism classes of ray-injective diagrams, which keep star indices and
  positions, as the paper's Section 5 says throughout.

**Choices.** The correspondence keeps vertices, edges, star indices and positions; it is not an
isomorphism, which compares diagrams over one constellation. Two presentations of one
constellation differ by a renaming at each star index; the renamings at the vertices of a
diagram are chosen by induction on their number (`exists_fin_family`), with no axiom. The class
bijection picks, for each class, the class it corresponds to (`Classical.choose`).

**Not claimed.** The correspondence for values that are not objective or labels that do not
meet (W1): the edge lemmas use both. Nothing about hiding adequacy.

**`Classical.choice`.** Residuals read the library's order of the free ports
(`DiagramOver.freePortList`, which decides freeness classically), so
`DiagramOver.labelledResidualOn`, `LabelClass.Presentation.residual`, the entries
(`LabelClass.HasEntry`, `LabelClass.HasLabelledEntry`, `EnrichedObject.LabelEntries`), the
targets that mention them (`EnrichedObject.PresentationsCorrespond`,
`EnrichedObject.ClassesCorrespond`), and the results about residuals depend on it:
`DiagramOver.freeRayTerm_eq_rayTermOn`, `DiagramOver.labelledResidualOn_rename`,
`PresentedDiagram.PortMap.freePortList_eq`, `PresentedDiagram.PortMap.labelledResidualOn_eq`,
`DiagramOver.labelledResidual_eq_labelledResidualOn` and
`EnrichedObject.presentationsCorrespond`. What mentions `EnrichedClass` depends on it through the
library's `SourceDiagram.correct2022` (`LabelClass.Corresponds` and its lemmas,
`EnrichedObject.exists_corresponds`, `EnrichedObject.exists_corresponded`), and
`EnrichedObject.classesCorrespond` also chooses. The rest does not depend on it: the paper's
diagrams and classes (`LabelClass` included), the edge lemmas, the diagram maps,
`EnrichedObject.correspondenceKeeps`, `EnrichedObject.correspondenceUnique` and
`EnrichedObject.correctDiagramsCorrespond`.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the definitions and the correspondence are
original (#58 records 7527128604 and 7540076431).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Diagrams over two constellations with the same ports -/

/-- **A correspondence** between a diagram over `Ψ` for `A` and a diagram over `Ψ'` for `A'`: a
bijection of the vertices that keeps each vertex's star index, and one of the edges that keeps
each link's two ports, a vertex with a ray position, up to orientation. These are the fields of
`DiagramOverIsomorphism`, which asks for one constellation and one selection; the rays at the
ports are not compared. -/
structure DiagramOverCorrespondence {Ψ Ψ' : Constellation σ} {A A' : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (ε : DiagramOver Ψ' A') where
  /-- The vertices. -/
  vertex : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount)
  /-- The edges. -/
  edge : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount)
  /-- A vertex and its image are at one star index. -/
  starLabel : ∀ v,
    δ.diagram.presentation.map.vertex v = ε.diagram.presentation.map.vertex (vertex.forward v)
  /-- An edge and its image join the same ports, up to orientation. -/
  rayLink : ∀ e,
    SameUndirectedLink
      (mapRayPort vertex (δ.diagram.presentation.leftPort e))
      (mapRayPort vertex (δ.diagram.presentation.rightPort e))
      (ε.diagram.presentation.leftPort (edge.forward e))
      (ε.diagram.presentation.rightPort (edge.forward e))

namespace DiagramOverCorrespondence

variable {Ψ Ψ' : Constellation σ} {A A' : Bool → Nat → Prop}

/-- An isomorphism is a correspondence. -/
def ofIso {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) :
    DiagramOverCorrespondence δ ε where
  vertex := h.vertex
  edge := h.edge
  starLabel := h.starLabel
  rayLink := h.rayLink

/-- A correspondence over one constellation, for one selection, is an isomorphism. -/
def toIso {δ ε : DiagramOver Ψ A} (f : DiagramOverCorrespondence δ ε) :
    DiagramOverIsomorphism δ ε where
  vertex := f.vertex
  edge := f.edge
  starLabel := f.starLabel
  rayLink := f.rayLink

end DiagramOverCorrespondence

/-! ## Equations and residuals read on a raw constellation -/

section ReadOn

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **The ray of `R` at a port** of a diagram: at the port's star index and position
(`RawConstellation.rayTermAt`). -/
def DiagramOver.rayTermOn (R : RawConstellation σ) (δ : DiagramOver Ψ A)
    (p : RayPort δ.graph) : Term σ :=
  R.rayTermAt (δ.diagram.presentation.map.vertex p.vertex) p.position

/-- **The equation of an edge, read on `R`**: the underlying equation of the rays of `R` at the
edge's two ports, each in the scope of its vertex. On the diagram's own raw presentation it is
the edge's underlying equation (`DiagramOver.underlyingEquation`). -/
def DiagramOver.equationOn (R : RawConstellation σ) (δ : DiagramOver Ψ A)
    (e : Fin δ.graph.edgeCount) : ScopedEquation σ (Fin δ.graph.vertexCount) where
  lhs := ScopedTerm.fromTerm (δ.diagram.presentation.leftPort e).vertex
    (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.leftPort e)))
  rhs := ScopedTerm.fromTerm (δ.diagram.presentation.rightPort e).vertex
    (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.rightPort e)))

/-- **The labelled residual, read on `R`**: at the free ports, in `freePortOrder`, each value the
ray of `R` at the port under a principal solution of the equations read on `R`, and each label
read by `label` at the port's star index and position. On the diagram's own raw presentation it
is `DiagramOver.labelledResidual`. -/
noncomputable def DiagramOver.labelledResidualOn (R : RawConstellation σ)
    (label : Nat → Nat → Term σ) (δ : DiagramOver Ψ A)
    (u : ScopedEquation.PrincipalFamilySolution (δ.equationOn R)) : LabelledStar σ where
  size := δ.freePortList.length
  value k := (ScopedTerm.subst u.substitution
    (ScopedTerm.fromTerm (δ.freePortOrder.forward k).val.vertex
      (δ.rayTermOn R (δ.freePortOrder.forward k).val))).toSource (ScopeCode.forFin _)
  label k := label (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward k).val.vertex)
    (δ.freePortOrder.forward k).val.position

end ReadOn

/-- **A correspondence carries the equations read on `R`**: the equation of an edge, its scopes
moved along the vertices, is that of the corresponding edge, up to orientation. -/
theorem DiagramOverCorrespondence.equationOn_map {Ψ Ψ' : Constellation σ}
    {A A' : Bool → Nat → Prop} {δ : DiagramOver Ψ A} {ε : DiagramOver Ψ' A'}
    (f : DiagramOverCorrespondence δ ε) (R : RawConstellation σ) (e : Fin δ.graph.edgeCount) :
    ScopedEquation.mapScope f.vertex.forward (δ.equationOn R e) =
        ε.equationOn R (f.edge.forward e) ∨
      ScopedEquation.mapScope f.vertex.forward (δ.equationOn R e) =
        ⟨(ε.equationOn R (f.edge.forward e)).rhs, (ε.equationOn R (f.edge.forward e)).lhs⟩ := by
  have hport : ∀ p : RayPort δ.graph,
      ScopedTerm.mapScope f.vertex.forward
          (ScopedTerm.fromTerm p.vertex (Term.underlying (δ.rayTermOn R p))) =
        ScopedTerm.fromTerm (mapRayPort f.vertex p).vertex
          (Term.underlying (ε.rayTermOn R (mapRayPort f.vertex p))) := by
    intro p
    rw [ScopedTerm.mapScope_fromTerm]
    change ScopedTerm.fromTerm (f.vertex.forward p.vertex)
        (Term.underlying (R.rayTermAt (δ.diagram.presentation.map.vertex p.vertex) p.position)) =
      ScopedTerm.fromTerm (f.vertex.forward p.vertex)
        (Term.underlying (R.rayTermAt
          (ε.diagram.presentation.map.vertex (f.vertex.forward p.vertex)) p.position))
    rw [f.starLabel p.vertex]
  rcases f.rayLink e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    apply ScopedEquation.ext
    · change ScopedTerm.mapScope f.vertex.forward
          (ScopedTerm.fromTerm (δ.diagram.presentation.leftPort e).vertex
            (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.leftPort e)))) = _
      rw [hport, hl]
      rfl
    · change ScopedTerm.mapScope f.vertex.forward
          (ScopedTerm.fromTerm (δ.diagram.presentation.rightPort e).vertex
            (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.rightPort e)))) = _
      rw [hport, hr]
      rfl
  · right
    apply ScopedEquation.ext
    · change ScopedTerm.mapScope f.vertex.forward
          (ScopedTerm.fromTerm (δ.diagram.presentation.leftPort e).vertex
            (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.leftPort e)))) = _
      rw [hport, hl]
      rfl
    · change ScopedTerm.mapScope f.vertex.forward
          (ScopedTerm.fromTerm (δ.diagram.presentation.rightPort e).vertex
            (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.rightPort e)))) = _
      rw [hport, hr]
      rfl

/-- **Solvability of the equations read on `R` is carried by a correspondence**: the scopes
move along the vertices, the equations along the edges, and an equation may change
orientation. No renaming is chosen: both sides read the same `R`. -/
theorem DiagramOverCorrespondence.familySolvable_equationOn_iff {Ψ Ψ' : Constellation σ}
    {A A' : Bool → Nat → Prop} {δ : DiagramOver Ψ A} {ε : DiagramOver Ψ' A'}
    (f : DiagramOverCorrespondence δ ε) (R : RawConstellation σ) :
    ScopedEquation.FamilySolvable (δ.equationOn R) ↔
      ScopedEquation.FamilySolvable (ε.equationOn R) :=
  (ScopedEquation.familySolvable_mapScope_iff f.vertex (δ.equationOn R)).symm.trans
    ((ScopedEquation.familySolvable_pointwise_swap_iff _
      (fun e => ε.equationOn R (f.edge.forward e)) (f.equationOn_map R)).trans
      (ScopedEquation.familySolvable_reindex_iff f.edge.symm (ε.equationOn R)))

/-! ## Correspondences: inverse, composite, and what they keep -/

namespace DiagramOverCorrespondence

variable {Ψ Ψ' Ψ'' : Constellation σ} {A A' A'' : Bool → Nat → Prop}
  {δ : DiagramOver Ψ A} {ε : DiagramOver Ψ' A'}

/-- **The inverse correspondence.** -/
def symm (f : DiagramOverCorrespondence δ ε) : DiagramOverCorrespondence ε δ where
  vertex := f.vertex.symm
  edge := f.edge.symm
  starLabel v := by
    have k := f.starLabel (f.vertex.backward v)
    rw [f.vertex.rightInv] at k
    exact k.symm
  rayLink e := by
    have k := f.rayLink (f.edge.backward e)
    have k' := SameUndirectedLink.map (mapRayPort f.vertex.symm) k
    have k'' := SameUndirectedLink.symm k'
    simp [mapRayPort_symm, f.edge.rightInv] at k''
    exact k''

/-- **The composite of two correspondences.** -/
def trans {ζ : DiagramOver Ψ'' A''} (f : DiagramOverCorrespondence δ ε)
    (g : DiagramOverCorrespondence ε ζ) : DiagramOverCorrespondence δ ζ where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  starLabel v := (f.starLabel v).trans (g.starLabel (f.vertex.forward v))
  rayLink e := SameUndirectedLink.trans
    (SameUndirectedLink.map (mapRayPort g.vertex) (f.rayLink e)) (g.rayLink (f.edge.forward e))

/-- An edge uses a port exactly when its image uses the image port. -/
theorem portUsedBy_forward (f : DiagramOverCorrespondence δ ε) (p : RayPort δ.graph)
    (e : Fin δ.graph.edgeCount) (hp : PortUsedBy δ p e) :
    PortUsedBy ε (mapRayPort f.vertex p) (f.edge.forward e) := by
  obtain ⟨hl, hr⟩ | ⟨hl, hr⟩ := f.rayLink e
  · rcases hp with hp | hp
    · exact Or.inl (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inr (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))
  · rcases hp with hp | hp
    · exact Or.inr (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inl (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))

/-- Ray-injectivity moves forward along a correspondence. -/
theorem rayInjective_forward (f : DiagramOverCorrespondence δ ε) (hi : DiagramRayInjective δ) :
    DiagramRayInjective ε := by
  intro p e e' he he'
  have hsame := hi (mapRayPort f.vertex.symm p) (f.edge.backward e) (f.edge.backward e')
    (f.symm.portUsedBy_forward p e he) (f.symm.portUsedBy_forward p e' he')
  have hforward := congrArg f.edge.forward hsame
  rwa [f.edge.rightInv, f.edge.rightInv] at hforward

/-- **A correspondence keeps ray-injectivity.** -/
theorem rayInjective_iff (f : DiagramOverCorrespondence δ ε) :
    DiagramRayInjective δ ↔ DiagramRayInjective ε :=
  ⟨f.rayInjective_forward, f.symm.rayInjective_forward⟩

/-- **A correspondence keeps the ports that edges use.** -/
theorem portIncident_iff (f : DiagramOverCorrespondence δ ε) (p : RayPort δ.graph) :
    PortIncident δ p ↔ PortIncident ε (mapRayPort f.vertex p) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨f.edge.forward e, f.portUsedBy_forward p e he⟩
  · rintro ⟨e, he⟩
    have h := f.symm.portUsedBy_forward _ e he
    change PortUsedBy δ (mapRayPort f.vertex.symm (mapRayPort f.vertex p)) _ at h
    rw [mapRayPort_symm] at h
    exact ⟨_, h⟩

/-- **Between constellations of one shape, a correspondence keeps the available ports**: a
vertex and its image are at one star index. -/
theorem portAvailable_iff (f : DiagramOverCorrespondence δ ε)
    (hshape : ∀ i, (Ψ i).map Sigma.fst = (Ψ' i).map Sigma.fst) (p : RayPort δ.graph) :
    PortAvailable δ p ↔ PortAvailable ε (mapRayPort f.vertex p) := by
  have key : ∀ (C : Constellation σ) (k : Nat),
      (∃ s : IndexedAlphaStar σ, C k = some s ∧ p.position < s.1) ↔
        ∃ n, (C k).map Sigma.fst = some n ∧ p.position < n := by
    intro C k
    cases C k with
    | none => simp
    | some a => simp
  change (∃ s : IndexedAlphaStar σ,
      Ψ (δ.diagram.presentation.map.vertex p.vertex) = some s ∧ p.position < s.1) ↔
    ∃ s : IndexedAlphaStar σ,
      Ψ' (ε.diagram.presentation.map.vertex (f.vertex.forward p.vertex)) = some s ∧
        p.position < s.1
  rw [key, key, ← f.starLabel p.vertex, hshape]

/-- **And so the free ports.** -/
theorem freePort_iff (f : DiagramOverCorrespondence δ ε)
    (hshape : ∀ i, (Ψ i).map Sigma.fst = (Ψ' i).map Sigma.fst) (p : RayPort δ.graph) :
    FreePort δ p ↔ FreePort ε (mapRayPort f.vertex p) :=
  and_congr (f.portAvailable_iff hshape p) (not_congr (f.portIncident_iff p))

/-- **A correspondence keeps the ray of `R` at each port**: a vertex and its image are at one
star index, and the position stays. -/
theorem rayTermOn_map (f : DiagramOverCorrespondence δ ε) (R : RawConstellation σ)
    (p : RayPort δ.graph) : δ.rayTermOn R p = ε.rayTermOn R (mapRayPort f.vertex p) := by
  change R.rayTermAt (δ.diagram.presentation.map.vertex p.vertex) p.position =
    R.rayTermAt (ε.diagram.presentation.map.vertex (f.vertex.forward p.vertex)) p.position
  rw [f.starLabel p.vertex]

end DiagramOverCorrespondence

/-! ## Finite choice, shapes and renamings -/

/-- **Choice over a finite index**, by induction on its size, with no axiom. -/
theorem exists_fin_family {α : Type} :
    ∀ {n : Nat} {P : Fin n → α → Prop}, (∀ i, ∃ a, P i a) → ∃ f : Fin n → α, ∀ i, P i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | _ + 1, P, h => by
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨f, hf⟩ := exists_fin_family (P := fun i => P i.succ) fun i => h i.succ
      exact ⟨Fin.cases a f, fun i => Fin.cases ha hf i⟩

/-- The number of rays at each index of the constellation that `R` presents is that of `R`. -/
theorem quotientOfRaw_map_fst (R : RawConstellation σ) (i : Nat) :
    (quotientOfRaw R i).map Sigma.fst = (R i).map Sigma.fst := by
  unfold quotientOfRaw
  cases R i <;> rfl

/-- **Two presentations of one constellation have one shape.** -/
theorem shape_of_quotientOfRaw_eq {R R' : RawConstellation σ}
    (h : quotientOfRaw R = quotientOfRaw R') (i : Nat) :
    (R i).map Sigma.fst = (R' i).map Sigma.fst := by
  rw [← quotientOfRaw_map_fst, ← quotientOfRaw_map_fst, h]

/-- **At each index, two presentations of one constellation differ by one renaming**
(`renameRawStar_of_alphaClassEq`); no renaming of all indices is chosen. -/
theorem quotientOfRaw_eq_rename_at {R R' : RawConstellation σ}
    (h : quotientOfRaw R = quotientOfRaw R') (i : Nat) :
    ∃ ρ : VariablePermutation, (R i).map (renameRawStar ρ) = R' i := by
  have hi : (R i).map alphaClassOfRaw = (R' i).map alphaClassOfRaw := congrFun h i
  cases ha : R i with
  | none =>
      cases hb : R' i with
      | none => exact ⟨VariablePermutation.identity, rfl⟩
      | some b => rw [ha, hb] at hi; cases hi
  | some a =>
      cases hb : R' i with
      | none => rw [ha, hb] at hi; cases hi
      | some b =>
          rw [ha, hb] at hi
          obtain ⟨ρ, hρ⟩ := renameRawStar_of_alphaClassEq a b (Option.some.inj hi)
          exact ⟨ρ, congrArg some hρ⟩

/-- At the position of a ray, the star renamed has the ray renamed. -/
theorem RawConstellation.rayTermAt_rename {R R' : RawConstellation σ} {i : Nat}
    {ρ : VariablePermutation} (h : (R i).map (renameRawStar ρ) = R' i) (r : IndexedRay R i) :
    R'.rayTermAt i r.index.val = Term.rename ρ.forward r.value := by
  unfold RawConstellation.rayTermAt
  rw [← h, r.found]
  change (if hk : r.index.val < r.count then renameStar ρ.forward r.star ⟨r.index.val, hk⟩
    else .var 0) = _
  rw [dite_eq_left r.index.isLt]
  rfl

/-- A ray of a star renamed is the ray of the star at its position, renamed. -/
theorem IndexedRay.value_eq_rename {R R' : RawConstellation σ} {i : Nat}
    {ρ : VariablePermutation} (h : (R i).map (renameRawStar ρ) = R' i) (r : IndexedRay R' i) :
    r.value = Term.rename ρ.forward (R.rayTermAt i r.index.val) := by
  obtain ⟨count, star, found, index⟩ := r
  cases hR : R i with
  | none =>
      rw [hR] at h
      rw [← h] at found
      cases found
  | some s =>
      rw [hR] at h
      rw [← h] at found
      obtain ⟨n, t⟩ := s
      change some (⟨n, renameStar ρ.forward t⟩ : RawStar σ) = some ⟨count, star⟩ at found
      injection found with h'
      cases h'
      unfold RawConstellation.rayTermAt
      rw [hR]
      dsimp only
      rw [dite_eq_left index.isLt]
      rfl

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

/-! ## Ports, rays and equations on presentations -/

section Ports

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The left end of an edge is an available port. -/
theorem DiagramOver.portAvailable_leftPort (δ : DiagramOver Ψ A) (e : Fin δ.graph.edgeCount) :
    PortAvailable δ (δ.diagram.presentation.leftPort e) :=
  portAvailable_of_ray δ _
    ((δ.diagram.presentation.map.edge e).left.castOcc
      (δ.diagram.presentation.map.preservesSource e)) rfl

/-- The right end of an edge is an available port. -/
theorem DiagramOver.portAvailable_rightPort (δ : DiagramOver Ψ A) (e : Fin δ.graph.edgeCount) :
    PortAvailable δ (δ.diagram.presentation.rightPort e) :=
  portAvailable_of_ray δ _
    ((δ.diagram.presentation.map.edge e).right.castOcc
      (δ.diagram.presentation.map.preservesTarget e)) rfl

/-- **An available port has a ray in every presentation of the constellation.** -/
theorem DiagramOver.rayAt_of_portAvailable (δ : DiagramOver Ψ A) {R : RawConstellation σ}
    (hR : quotientOfRaw R = Ψ) {p : RayPort δ.graph} (hp : PortAvailable δ p) :
    ∃ r : IndexedRay R (δ.diagram.presentation.map.vertex p.vertex), r.index.val = p.position := by
  obtain ⟨s, hs, hlt⟩ := hp
  have hq : (R (δ.diagram.presentation.map.vertex p.vertex)).map alphaClassOfRaw = some s :=
    (congrFun hR _).trans hs
  cases hraw : R (δ.diagram.presentation.map.vertex p.vertex) with
  | none => rw [hraw] at hq; cases hq
  | some raw =>
      obtain ⟨n, star⟩ := raw
      rw [hraw] at hq
      have hn : n = s.1 := congrArg Sigma.fst (Option.some.inj hq)
      have hlt' : p.position < n := by rw [hn]; exact hlt
      exact ⟨⟨n, star, hraw, ⟨p.position, hlt'⟩⟩, rfl⟩

/-- The ray at the left end of an edge, read on the diagram's raw presentation, is the edge's
left ray. -/
theorem DiagramOver.rayTermOn_raw_leftPort (δ : DiagramOver Ψ A) (e : Fin δ.graph.edgeCount) :
    δ.rayTermOn δ.raw (δ.diagram.presentation.leftPort e) =
      (δ.diagram.presentation.map.edge e).left.value := by
  unfold DiagramOver.rayTermOn
  change δ.raw.rayTermAt (δ.diagram.presentation.map.vertex (δ.graph.source e)) _ = _
  rw [← δ.diagram.presentation.map.preservesSource e]
  exact RawConstellation.rayTermAt_eq _

/-- The ray at the right end of an edge, read on the diagram's raw presentation, is the edge's
right ray. -/
theorem DiagramOver.rayTermOn_raw_rightPort (δ : DiagramOver Ψ A) (e : Fin δ.graph.edgeCount) :
    δ.rayTermOn δ.raw (δ.diagram.presentation.rightPort e) =
      (δ.diagram.presentation.map.edge e).right.value := by
  unfold DiagramOver.rayTermOn
  change δ.raw.rayTermAt (δ.diagram.presentation.map.vertex (δ.graph.target e)) _ = _
  rw [← δ.diagram.presentation.map.preservesTarget e]
  exact RawConstellation.rayTermAt_eq _

/-- **Read on the diagram's raw presentation, the equations are its underlying equations.** -/
theorem DiagramOver.equationOn_raw (δ : DiagramOver Ψ A) (e : Fin δ.graph.edgeCount) :
    δ.equationOn δ.raw e = δ.underlyingEquation e := by
  apply ScopedEquation.ext
  · change ScopedTerm.fromTerm (δ.graph.source e)
      (Term.underlying (δ.rayTermOn δ.raw (δ.diagram.presentation.leftPort e))) = _
    rw [δ.rayTermOn_raw_leftPort]
    rfl
  · change ScopedTerm.fromTerm (δ.graph.target e)
      (Term.underlying (δ.rayTermOn δ.raw (δ.diagram.presentation.rightPort e))) = _
    rw [δ.rayTermOn_raw_rightPort]
    rfl

/-- **Read on two presentations of the diagram's constellation, the rays and equations differ by
a renaming at each vertex**: at an available port, and at each edge. The renamings are chosen
for the finitely many vertices only (`exists_fin_family`). -/
theorem DiagramOver.equationOn_renameLocal (δ : DiagramOver Ψ A) {R R' : RawConstellation σ}
    (hR : quotientOfRaw R = Ψ) (hR' : quotientOfRaw R' = Ψ) :
    ∃ ν : Fin δ.graph.vertexCount → VariablePermutation,
      (∀ p, PortAvailable δ p →
        δ.rayTermOn R' p = Term.rename (ν p.vertex).forward (δ.rayTermOn R p)) ∧
      ∀ e, δ.equationOn R' e = ScopedEquation.renameLocal ν (δ.equationOn R e) := by
  obtain ⟨ν, hν⟩ := exists_fin_family fun v =>
    quotientOfRaw_eq_rename_at (hR.trans hR'.symm) (δ.diagram.presentation.map.vertex v)
  have hray : ∀ p, PortAvailable δ p →
      δ.rayTermOn R' p = Term.rename (ν p.vertex).forward (δ.rayTermOn R p) := by
    intro p hp
    obtain ⟨r, hr⟩ := δ.rayAt_of_portAvailable hR hp
    unfold DiagramOver.rayTermOn
    rw [← hr, RawConstellation.rayTermAt_rename (hν p.vertex) r, RawConstellation.rayTermAt_eq]
  refine ⟨ν, hray, fun e => ?_⟩
  apply ScopedEquation.ext
  · change ScopedTerm.fromTerm (δ.graph.source e)
      (Term.underlying (δ.rayTermOn R' (δ.diagram.presentation.leftPort e))) =
      ScopedTerm.renameLocal ν (ScopedTerm.fromTerm (δ.graph.source e)
        (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.leftPort e))))
    rw [hray _ (δ.portAvailable_leftPort e), ScopedTerm.renameLocal_fromTerm,
      Term.underlying_rename]
    rfl
  · change ScopedTerm.fromTerm (δ.graph.target e)
      (Term.underlying (δ.rayTermOn R' (δ.diagram.presentation.rightPort e))) =
      ScopedTerm.renameLocal ν (ScopedTerm.fromTerm (δ.graph.target e)
        (Term.underlying (δ.rayTermOn R (δ.diagram.presentation.rightPort e))))
    rw [hray _ (δ.portAvailable_rightPort e), ScopedTerm.renameLocal_fromTerm,
      Term.underlying_rename]
    rfl

/-- **A free port's ray is the ray of the raw presentation at the port.** -/
theorem DiagramOver.freeRayTerm_eq_rayTermOn (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.graph // FreePort δ p}) :
    δ.freeRayTerm p = ScopedTerm.fromTerm p.val.vertex (δ.rayTermOn δ.raw p.val) := by
  obtain ⟨r, hr⟩ := δ.rawRayAtAvailablePort p.val p.property.1
  refine (DiagramOver.freeRayTerm_witness (δ := δ) ⟨p.val, r, hr, p.property⟩).trans ?_
  unfold DiagramOver.FreeRayWitness.scopedTerm DiagramOver.rayTermOn
  change ScopedTerm.fromTerm p.val.vertex r.value = _
  rw [← hr, RawConstellation.rayTermAt_eq]

end Ports

/-! ## More on rays read on presentations -/

section Rays

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The ray of `R` at the left end of an edge, at the edge's star index. -/
theorem DiagramOver.rayTermOn_leftPort (R : RawConstellation σ) (δ : DiagramOver Ψ A)
    (e : Fin δ.graph.edgeCount) :
    δ.rayTermOn R (δ.diagram.presentation.leftPort e) =
      R.rayTermAt (δ.diagram.presentation.map.edge e).source
        (δ.diagram.presentation.map.edge e).left.index.val := by
  change R.rayTermAt (δ.diagram.presentation.map.vertex (δ.graph.source e)) _ = _
  rw [← δ.diagram.presentation.map.preservesSource e]
  rfl

/-- The ray of `R` at the right end of an edge, at the edge's star index. -/
theorem DiagramOver.rayTermOn_rightPort (R : RawConstellation σ) (δ : DiagramOver Ψ A)
    (e : Fin δ.graph.edgeCount) :
    δ.rayTermOn R (δ.diagram.presentation.rightPort e) =
      R.rayTermAt (δ.diagram.presentation.map.edge e).target
        (δ.diagram.presentation.map.edge e).right.index.val := by
  change R.rayTermAt (δ.diagram.presentation.map.vertex (δ.graph.target e)) _ = _
  rw [← δ.diagram.presentation.map.preservesTarget e]
  rfl

/-- **Read on two presentations with the same rays at a diagram's available ports, up to a
renaming at each vertex, the labelled residuals are equal** for principal solutions related by the
renamings. -/
theorem DiagramOver.labelledResidualOn_rename (δ : DiagramOver Ψ A) {R R' : RawConstellation σ}
    (label : Nat → Nat → Term σ) (ν : Fin δ.graph.vertexCount → VariablePermutation)
    (hray : ∀ p, PortAvailable δ p →
      δ.rayTermOn R' p = Term.rename (ν p.vertex).forward (δ.rayTermOn R p))
    (u : ScopedEquation.PrincipalFamilySolution (δ.equationOn R))
    (u' : ScopedEquation.PrincipalFamilySolution (δ.equationOn R'))
    (hu : ∀ v x, u.substitution v x = u'.substitution v ((ν v).forward x)) :
    δ.labelledResidualOn R label u = δ.labelledResidualOn R' label u' := by
  unfold DiagramOver.labelledResidualOn
  congr 1
  funext k
  rw [hray _ (δ.freePortOrder.forward k).property.1, ← ScopedTerm.renameLocal_fromTerm ν,
    ScopedTerm.subst_renameLocal_forward]
  have hfun : (fun v x => u'.substitution v ((ν v).forward x)) = u.substitution := by
    funext v x
    exact (hu v x).symm
  rw [hfun]

end Rays

/-! ## Principal solutions of equal and renamed families -/

namespace ScopedEquation.PrincipalFamilySolution

variable {ι κ : Type}

/-- **A principal solution of a family is one of an equal family**, with the same
substitution. -/
def ofEq {P Q : κ → ScopedEquation σ ι} (h : ∀ e, P e = Q e)
    (u : ScopedEquation.PrincipalFamilySolution P) : ScopedEquation.PrincipalFamilySolution Q where
  substitution := u.substitution
  solves e := by rw [← h e]; exact u.solves e
  principal η hη := u.principal η fun e => by rw [h e]; exact hη e

/-- **A principal solution of a locally renamed family, read through the renamings, is one of
the family**: each scope's variables are renamed back. -/
def unrenameLocal (ν : ι → VariablePermutation) {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution fun e => ScopedEquation.renameLocal ν (P e)) :
    ScopedEquation.PrincipalFamilySolution P where
  substitution v x := u.substitution v ((ν v).forward x)
  solves e := by
    have h := u.solves e
    unfold ScopedEquation.Satisfied ScopedEquation.renameLocal at h
    unfold ScopedEquation.Satisfied
    rw [ScopedTerm.subst_renameLocal_forward, ScopedTerm.subst_renameLocal_forward] at h
    exact h
  principal η hη := by
    have hη' : ∀ e, ScopedEquation.Satisfied (fun v x => η v ((ν v).backward x))
        (ScopedEquation.renameLocal ν (P e)) := by
      intro e
      unfold ScopedEquation.Satisfied ScopedEquation.renameLocal
      rw [ScopedTerm.subst_renameLocal, ScopedTerm.subst_renameLocal]
      exact hη e
    obtain ⟨μ, hμ⟩ := u.principal _ hη'
    refine ⟨μ, fun v x => ?_⟩
    have h := hμ v ((ν v).forward x)
    rwa [(ν v).leftInv] at h

/-- **A principal solution of a family, read through local renamings, is one of the renamed
family**: each scope's variables are renamed. -/
def renameLocal (ν : ι → VariablePermutation) {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P) :
    ScopedEquation.PrincipalFamilySolution fun e => ScopedEquation.renameLocal ν (P e) where
  substitution v x := u.substitution v ((ν v).backward x)
  solves e := by
    unfold ScopedEquation.Satisfied ScopedEquation.renameLocal
    rw [ScopedTerm.subst_renameLocal, ScopedTerm.subst_renameLocal]
    exact u.solves e
  principal η hη := by
    have hη₀ : ∀ e, ScopedEquation.Satisfied (fun v x => η v ((ν v).forward x)) (P e) := by
      intro e
      have h := hη e
      unfold ScopedEquation.Satisfied ScopedEquation.renameLocal at h
      rw [ScopedTerm.subst_renameLocal_forward, ScopedTerm.subst_renameLocal_forward] at h
      exact h
    obtain ⟨μ, hμ⟩ := u.principal _ hη₀
    refine ⟨μ, fun v x => ?_⟩
    have h := hμ v ((ν v).backward x)
    rwa [(ν v).rightInv] at h

end ScopedEquation.PrincipalFamilySolution

/-! ## Port maps from duality at the same positions -/

section PortMaps

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **A port map from duality at the same positions.** For constellations with one shape, a
diagram over `R` moves to `R'`, with the same vertex labels and the same ports, when the rays of
`R'` at the positions of each edge's two rays are dual for `S'`. `PresentedDiagram.acrossMap` is
the case where a link correspondence gives every such duality. -/
def PresentedDiagram.portMapOfDual (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst)
    (δ : PresentedDiagram R S)
    (hdual : ∀ e, Dual S' ((δ.presentation.map.edge e).left.across h).value
      ((δ.presentation.map.edge e).right.across h).value) :
    δ.PortMap R' S' where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := fun v =>
        RawConstellation.occurs_of_shape h (δ.presentation.map.vertexDefined v)
      edge := fun e =>
        { source := (δ.presentation.map.edge e).source
          target := (δ.presentation.map.edge e).target
          left := (δ.presentation.map.edge e).left.across h
          right := (δ.presentation.map.edge e).right.across h
          dual := hdual e }
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  shape _ := h _
  left_index _ := rfl
  right_index _ := rfl

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **A port map that keeps the vertex labels is a correspondence**, by the identity on vertices
and edges. -/
def PresentedDiagram.PortMap.correspondence (δ : DiagramOver Ψ A)
    (m : δ.diagram.PortMap R' S') (hv : ∀ v, δ.diagram.presentation.map.vertex v = m.map.vertex v) :
    DiagramOverCorrespondence δ (presentedDiagramOver m.diagram) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel := hv
  rayLink e := Or.inl ⟨(m.leftPort e).symm, (m.rightPort e).symm⟩

/-- **A port map that keeps the vertex labels keeps the equations read on any `R`.** -/
theorem PresentedDiagram.PortMap.equationOn_eq (δ : DiagramOver Ψ A)
    (m : δ.diagram.PortMap R' S') (hv : ∀ v, m.map.vertex v = δ.diagram.presentation.map.vertex v)
    (R : RawConstellation σ) (e : Fin δ.graph.edgeCount) :
    (presentedDiagramOver m.diagram).equationOn R e = δ.equationOn R e := by
  have hport : ∀ p : RayPort δ.graph,
      (presentedDiagramOver m.diagram).rayTermOn R p = δ.rayTermOn R p := by
    intro p
    change R.rayTermAt (m.map.vertex p.vertex) p.position = _
    rw [hv]
    rfl
  have hl : (presentedDiagramOver m.diagram).diagram.presentation.leftPort e =
      δ.diagram.presentation.leftPort e := m.leftPort e
  have hr : (presentedDiagramOver m.diagram).diagram.presentation.rightPort e =
      δ.diagram.presentation.rightPort e := m.rightPort e
  apply ScopedEquation.ext
  · change ScopedTerm.fromTerm _ (Term.underlying ((presentedDiagramOver m.diagram).rayTermOn R
      ((presentedDiagramOver m.diagram).diagram.presentation.leftPort e))) = _
    rw [hl, hport]
    rfl
  · change ScopedTerm.fromTerm _ (Term.underlying ((presentedDiagramOver m.diagram).rayTermOn R
      ((presentedDiagramOver m.diagram).diagram.presentation.rightPort e))) = _
    rw [hr, hport]
    rfl

/-- **A port map keeps the list of free ports.** -/
theorem PresentedDiagram.PortMap.freePortList_eq (δ : DiagramOver Ψ A)
    (m : δ.diagram.PortMap R' S') :
    (presentedDiagramOver m.diagram).freePortList = δ.freePortList := by
  rcases δ with ⟨raw, rfl, d⟩
  unfold DiagramOver.freePortList
  have hbound : ∀ v, (match quotientOfRaw R' (m.map.vertex v) with
      | some s => s.1 | none => 0) =
      (match quotientOfRaw raw (d.presentation.map.vertex v) with
      | some s => s.1 | none => 0) := by
    intro v
    have h : (raw (d.presentation.map.vertex v)).map Sigma.fst =
        (R' (m.map.vertex v)).map Sigma.fst := m.shape v
    unfold quotientOfRaw
    cases hR : raw (d.presentation.map.vertex v) with
    | none =>
        cases hR' : R' (m.map.vertex v) with
        | none => rfl
        | some b => rw [hR, hR'] at h; cases h
    | some a =>
        cases hR' : R' (m.map.vertex v) with
        | none => rw [hR, hR'] at h; cases h
        | some b =>
            rw [hR, hR'] at h
            exact (Option.some.inj h).symm
  congr 1
  case e_p =>
    funext p
    exact decide_eq_decide.mpr (m.freePort_iff p)
  case e_l =>
    congr 1
    funext v
    congr 2
    exact hbound v

/-- **A port map that keeps the vertex labels keeps the labelled residual read on any `R`**, for
principal solutions with one substitution. -/
theorem PresentedDiagram.PortMap.labelledResidualOn_eq (δ : DiagramOver Ψ A)
    (m : δ.diagram.PortMap R' S') (hv : m.map.vertex = δ.diagram.presentation.map.vertex)
    (R : RawConstellation σ) (label : Nat → Nat → Term σ)
    (u : ScopedEquation.PrincipalFamilySolution ((presentedDiagramOver m.diagram).equationOn R))
    (u' : ScopedEquation.PrincipalFamilySolution (δ.equationOn R))
    (hu : u.substitution = u'.substitution) :
    (presentedDiagramOver m.diagram).labelledResidualOn R label u =
      δ.labelledResidualOn R label u' := by
  have key : ∀ (l l' : List (RayPort δ.graph)) (vertex vertex' : Fin δ.graph.vertexCount → Nat)
      (θ θ' : Fin δ.graph.vertexCount → Nat → ScopedTerm σ (Fin δ.graph.vertexCount)),
      l = l' → vertex = vertex' → θ = θ' →
      (⟨l.length, fun k => (ScopedTerm.subst θ (ScopedTerm.fromTerm l[k].vertex
          (R.rayTermAt (vertex l[k].vertex) l[k].position))).toSource (ScopeCode.forFin _),
        fun k => label (vertex l[k].vertex) l[k].position⟩ : LabelledStar σ) =
        ⟨l'.length, fun k => (ScopedTerm.subst θ' (ScopedTerm.fromTerm l'[k].vertex
          (R.rayTermAt (vertex' l'[k].vertex) l'[k].position))).toSource (ScopeCode.forFin _),
        fun k => label (vertex' l'[k].vertex) l'[k].position⟩ := by
    intro l l' vertex vertex' θ θ' hl hvx hθ
    subst hl hvx hθ
    rfl
  exact key (presentedDiagramOver m.diagram).freePortList δ.freePortList m.map.vertex
    δ.diagram.presentation.map.vertex u.substitution u'.substitution
    (PresentedDiagram.PortMap.freePortList_eq δ m) hv hu

end PortMaps

/-- **The labelled residual is the one read on the diagram's raw presentation.** -/
theorem DiagramOver.labelledResidual_eq_labelledResidualOn {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (label : Nat → Nat → Term σ) (δ : DiagramOver Ψ A)
    (u : δ.PrincipalProblemSolution) :
    δ.labelledResidual label u = δ.labelledResidualOn δ.raw label
      (u.ofEq fun e => (δ.equationOn_raw e).symm) := by
  unfold DiagramOver.labelledResidual DiagramOver.labelledResidualOn
  congr 1
  funext k
  unfold DiagramOver.PrincipalProblemSolution.actualisation
  rw [DiagramOver.freeRayTerm_eq_rayTermOn]
  rfl

/-! ## The paper's diagrams -/

namespace EnrichedObject

variable (X : EnrichedObject σ)

/-- **The label constellation**: at each star index of the values, the star of the labels at
its positions. It has the shape of the values. -/
def labelConstellation : RawConstellation σ :=
  fun i => (X.values i).map fun s => ⟨s.1, fun k => X.label i k.val⟩

/-- **A diagram over `X` for `B`** (Def `enriched-execution`): a diagram over the stars of the
labels, as the library builds diagrams, so its edges join ports whose labels, renamed in their
raw presentation, are dual for `B`. -/
abbrev LabelDiagram (B : Bool → Nat → Prop) :=
  DiagramOver (quotientOfRaw X.labelConstellation) B

/-- **The label at a port** of a diagram whose vertices are at star indices of `X`. -/
def labelAtPort {Ψ : Constellation σ} {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (p : RayPort δ.graph) : Term σ :=
  X.label (δ.diagram.presentation.map.vertex p.vertex) p.position

/-- **Correctness of a diagram over `X`** (Def `enriched-execution`): the underlying equations of
the values at the ends of its edges, at the same star indices and positions, have a solution,
each vertex in a scope of its own. -/
def LabelCorrectAt {B : Bool → Nat → Prop} (δ : X.LabelDiagram B) : Prop :=
  ScopedEquation.FamilySolvable (δ.equationOn X.values)

/-- Correctness is carried by an isomorphism. -/
theorem labelCorrectAt_of_iso {B : Bool → Nat → Prop} {δ ε : X.LabelDiagram B}
    (h : DiagramOverIsomorphism δ ε) (hδ : X.LabelCorrectAt δ) : X.LabelCorrectAt ε :=
  ((DiagramOverCorrespondence.ofIso h).familySolvable_equationOn_iff X.values).mp hδ

/-- **Saturation relative to the obligations**, on any diagram whose vertices are at star
indices of `X`: no free port has a label dual for `B` to an obligation. For a diagram over the
values it is `EnrichedObject.SaturatedAt`. -/
def SaturatedOn (B : Bool → Nat → Prop) {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) : Prop :=
  ∀ p, FreePort δ p → ∀ t, X.Obligation t → ¬ Dual B (X.labelAtPort δ p) t

/-- Saturation is carried by an isomorphism: free ports correspond (`freePort_iso_iff`), with
the same star index and position, hence the same label. -/
theorem saturatedOn_of_iso (B : Bool → Nat → Prop) {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε) (hδ : X.SaturatedOn B δ) :
    X.SaturatedOn B ε := by
  intro p hp t ht
  have hlabel : X.labelAtPort δ (mapRayPort h.vertex.symm p) = X.labelAtPort ε p := by
    change X.label (δ.diagram.presentation.map.vertex (h.vertex.backward p.vertex)) p.position =
      X.label (ε.diagram.presentation.map.vertex p.vertex) p.position
    rw [h.symm.starLabel p.vertex]
    rfl
  rw [← hlabel]
  exact hδ _ ((freePort_iso_iff h.symm p).mp hp) t ht

/-- **Saturation of a diagram over `X`** (Def `enriched-execution`): no free port has a label dual
for `B` to an element of `O(X)`. -/
def LabelSaturatedAt (B : Bool → Nat → Prop) (δ : X.LabelDiagram B) : Prop :=
  X.SaturatedOn B δ

/-- **Correctness of a class**: of any, hence every, presentation. -/
def LabelCorrect (B : Bool → Nat → Prop)
    (d : SourceDiagram (quotientOfRaw X.labelConstellation) B) : Prop :=
  Quotient.liftOn d X.LabelCorrectAt fun _ _ ⟨h⟩ =>
    propext ⟨X.labelCorrectAt_of_iso h, X.labelCorrectAt_of_iso h.symm⟩

/-- **Saturation of a class**: of any, hence every, presentation. -/
def LabelSaturated (B : Bool → Nat → Prop)
    (d : SourceDiagram (quotientOfRaw X.labelConstellation) B) : Prop :=
  Quotient.liftOn d (X.LabelSaturatedAt B) fun _ _ ⟨h⟩ =>
    propext ⟨X.saturatedOn_of_iso B h, X.saturatedOn_of_iso B h.symm⟩

end EnrichedObject

/-! ## Classes, residuals and entries -/

/-- **The classes** `Cl_B(X)` (Def `enriched-execution`): the ray-injective classes of diagrams
over `X` that are saturated and correct. -/
abbrev LabelClass (X : EnrichedObject σ) (B : Bool → Nat → Prop) :=
  {d : RayInjectiveDiagram (quotientOfRaw X.labelConstellation) B //
    X.LabelSaturated B d.val ∧ X.LabelCorrect B d.val}

/-- A **presentation** of a class: a representative and a principal solution of the equations of
its values. -/
structure LabelClass.Presentation {X : EnrichedObject σ} {B : Bool → Nat → Prop}
    (c : LabelClass X B) where
  /-- The representative. -/
  diagram : X.LabelDiagram B
  /-- It presents the class. -/
  represents : sourceDiagramOf diagram = c.val.val
  /-- A principal solution of the equations of its values. -/
  solution : ScopedEquation.PrincipalFamilySolution (diagram.equationOn X.values)

namespace LabelClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **The residual** of a presentation (Def `enriched-execution`): the labelled star of its free
ports, each value under the principal solution and each label unchanged. -/
noncomputable def Presentation.residual {c : LabelClass X B} (P : c.Presentation) :
    LabelledStar σ :=
  P.diagram.labelledResidualOn X.values X.label P.solution

/-- `s` is **the entry** of the class: the values of a residual, up to renaming and
reordering. -/
def HasEntry (c : LabelClass X B) (s : UnorderedAlphaStar σ) : Prop :=
  ∃ P : c.Presentation, (Quotient.mk _ P.residual.values : UnorderedAlphaStar σ) = s

/-- `s` is **a labelled entry** of the class: a residual, up to a joint renaming of the values,
an independent renaming of each label, and reordering. -/
def HasLabelledEntry (c : LabelClass X B) (s : LabelledStar σ) : Prop :=
  ∃ P : c.Presentation, P.residual.Iso s

end LabelClass

/-- **The entries** of `Ex_B(X)` on the paper's reading, as a set. -/
def EnrichedObject.LabelEntries (X : EnrichedObject σ) (B : Bool → Nat → Prop)
    (s : UnorderedAlphaStar σ) : Prop :=
  ∃ c : LabelClass X B, c.HasEntry s

/-! ## The targets -/

namespace EnrichedObject

variable (X : EnrichedObject σ) (B : Bool → Nat → Prop)

/-- **Target: value-dual rays have label-dual labels.** -/
def EdgeValueLabel : Prop :=
  ∀ {i j : Nat} (r : IndexedRay X.values i) (s : IndexedRay X.values j),
    Dual B r.value s.value → Dual B (X.label i r.index.val) (X.label j s.index.val)

/-- **Target: label-dual labels whose values' underlying equation has a solution, each value in
the scope of a vertex, have dual values.** The two vertices may be one, for a loop. -/
def EdgeLabelValue : Prop :=
  ∀ {ι : Type} (θ : ι → Nat → ScopedTerm σ ι) (a b : ι) {i j : Nat}
    (r : IndexedRay X.values i) (s : IndexedRay X.values j),
    Dual B (X.label i r.index.val) (X.label j s.index.val) →
    ScopedTerm.subst θ (ScopedTerm.fromTerm a (Term.underlying r.value)) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm b (Term.underlying s.value)) →
    Dual B r.value s.value

/-- **Target: the correct diagrams correspond**: each correct diagram over `X` has a correct
diagram over the values with the same ports, and conversely. -/
def CorrectDiagramsCorrespond : Prop :=
  (∀ δ : X.LabelDiagram B, X.LabelCorrectAt δ →
      ∃ ε : DiagramOver (quotientOfRaw X.values) B,
        ε.correct2022 ∧ Nonempty (DiagramOverCorrespondence δ ε)) ∧
    ∀ ε : DiagramOver (quotientOfRaw X.values) B, ε.correct2022 →
      ∃ δ : X.LabelDiagram B, X.LabelCorrectAt δ ∧ Nonempty (DiagramOverCorrespondence δ ε)

/-- **Target: a correspondence keeps what the paper reads**: ray-injectivity, the free ports, the
value and the label at each port, correctness, and saturation relative to the obligations
(`EnrichedObject.SaturatedAt` on the values' side). -/
def CorrespondenceKeeps : Prop :=
  ∀ (δ : X.LabelDiagram B) (ε : DiagramOver (quotientOfRaw X.values) B)
    (f : DiagramOverCorrespondence δ ε),
    (DiagramRayInjective δ ↔ DiagramRayInjective ε) ∧
    (∀ p, FreePort δ p ↔ FreePort ε (mapRayPort f.vertex p)) ∧
    (∀ p, δ.rayTermOn X.values p = ε.rayTermOn X.values (mapRayPort f.vertex p) ∧
      X.labelAtPort δ p = X.portLabel ε (mapRayPort f.vertex p)) ∧
    (X.LabelCorrectAt δ ↔ ε.correct2022) ∧
    (X.LabelSaturatedAt B δ ↔ X.SaturatedAt B ε)

/-- **Target: a correspondence determines each side up to isomorphism, and isomorphisms carry
it**: so it relates classes to classes. -/
def CorrespondenceUnique : Prop :=
  (∀ (δ δ' : X.LabelDiagram B) (ε : DiagramOver (quotientOfRaw X.values) B),
      DiagramOverCorrespondence δ ε → DiagramOverCorrespondence δ' ε →
        Nonempty (DiagramOverIsomorphism δ δ')) ∧
    (∀ (δ : X.LabelDiagram B) (ε ε' : DiagramOver (quotientOfRaw X.values) B),
      DiagramOverCorrespondence δ ε → DiagramOverCorrespondence δ ε' →
        Nonempty (DiagramOverIsomorphism ε ε')) ∧
    (∀ (δ δ' : X.LabelDiagram B) (ε ε' : DiagramOver (quotientOfRaw X.values) B),
      DiagramOverIsomorphism δ δ' → DiagramOverIsomorphism ε ε' →
        DiagramOverCorrespondence δ ε → Nonempty (DiagramOverCorrespondence δ' ε'))

/-- **Target: presentations correspond with the same residual**: each principal solution of the
equations of a diagram over `X` gives a diagram over the values with the same ports and a
principal solution with the same labelled residual, and conversely. -/
def PresentationsCorrespond : Prop :=
  (∀ (δ : X.LabelDiagram B) (u : ScopedEquation.PrincipalFamilySolution (δ.equationOn X.values)),
      ∃ (ε : DiagramOver (quotientOfRaw X.values) B) (u' : ε.PrincipalProblemSolution),
        Nonempty (DiagramOverCorrespondence δ ε) ∧
          ε.labelledResidual X.label u' = δ.labelledResidualOn X.values X.label u) ∧
    ∀ (ε : DiagramOver (quotientOfRaw X.values) B) (u : ε.PrincipalProblemSolution),
      ∃ (δ : X.LabelDiagram B)
        (u' : ScopedEquation.PrincipalFamilySolution (δ.equationOn X.values)),
        Nonempty (DiagramOverCorrespondence δ ε) ∧
          δ.labelledResidualOn X.values X.label u' = ε.labelledResidual X.label u

/-- **Target: the classes correspond**: a bijection between the paper's classes `Cl_B(X)` and
`EnrichedClass X B`, keeping entries and labelled entries, under which the presentations of
corresponding classes correspond. -/
def ClassesCorrespond : Prop :=
  ∃ F : IndexBijection (LabelClass X B) (EnrichedClass X B), ∀ c : LabelClass X B,
    (∀ s, c.HasEntry s ↔ (F.forward c).HasEntry s) ∧
    (∀ s, c.HasLabelledEntry s ↔ (F.forward c).HasLabelledEntry s) ∧
    ∀ (δ : X.LabelDiagram B) (ε : DiagramOver (quotientOfRaw X.values) B),
      sourceDiagramOf δ = c.val.val → sourceDiagramOf ε = (F.forward c).val.val →
        Nonempty (DiagramOverCorrespondence δ ε)

end EnrichedObject

/-! ## The edge lemmas -/

/-- **Forget the scopes** of a scoped term, sending every variable to `0`. It commutes with the
term constructors, so it keeps equalities: equal instances in scopes give equal instances. -/
def ScopedTerm.forgetScopes {ι : Type} : ScopedTerm σ ι → Term σ
  | .var _ _ => .var 0
  | .app head args => .app head (fun i => forgetScopes (args i))

/-- Forgetting the scopes of an instance of a term placed in one scope gives an instance of the
term. -/
theorem ScopedTerm.forgetScopes_subst_fromTerm {ι : Type} (θ : ι → Nat → ScopedTerm σ ι)
    (v : ι) (t : Term σ) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm v t)).forgetScopes =
      Term.subst (fun x => (θ v x).forgetScopes) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))).forgetScopes) =
        Term.app head (fun i => Term.subst (fun x => (θ v x).forgetScopes) (args i))
      exact congrArg (Term.app head) (funext ih)

/-- A term whose head colour is `(p, f)` is that colour applied to arguments. -/
theorem Term.eq_app_of_headColour {t : Term σ} {p : Bool} {f : Nat}
    (h : t.headColour = some (p, f)) :
    ∃ (hf : σ.colourable f) (args : Fin (σ.arity f) → Term σ),
      t = .app (.colour p f hf) args := by
  cases t with
  | var x => cases h
  | app head args =>
      cases head with
      | plain g => cases h
      | colour q g hg =>
          have hq : q = p ∧ g = f := Prod.mk.inj (Option.some.inj h)
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨hg, args, rfl⟩

/-- **An objective ray with a colour of `B` is a colour of `B` applied to plain arguments.** -/
theorem ObjectiveRay.selected_head {B : Bool → Nat → Prop} {r : Term σ} (hr : ObjectiveRay r)
    (h : HasSelectedColour B r) :
    ∃ (p : Bool) (f : Nat) (hf : σ.colourable f) (args : Fin (σ.arity f) → Term σ),
      r = .app (.colour p f hf) args ∧ (∀ i, PlainTerm (args i)) ∧ B p f := by
  rcases hr with hr | ⟨p, f, hf, args, rfl, hargs⟩
  · exact (PlainTerm.not_hasSelectedColour hr h).elim
  refine ⟨p, f, hf, args, rfl, hargs, ?_⟩
  rcases h with h | ⟨i, hi⟩
  · exact h
  · exact (PlainTerm.not_hasSelectedColour (hargs i) hi).elim

/-- **A term with a selected colour has the head of its instances**: it is not a variable. -/
theorem Term.colourHead_of_subst {B : Bool → Nat → Prop} {t : Term σ}
    (ht : HasSelectedColour B t) (μ : Nat → Term σ) {p : Bool} {f : Nat} {hf : σ.colourable f}
    {args : Fin (σ.arity f) → Term σ} (h : Term.subst μ t = .app (.colour p f hf) args) :
    ∃ args' : Fin (σ.arity f) → Term σ, t = .app (.colour p f hf) args' := by
  cases t with
  | var x => exact ht.elim
  | app head args' =>
      have hhead : head = .colour p f hf := by injection h
      subst hhead
      exact ⟨args', rfl⟩

namespace EnrichedObject

variable (X : EnrichedObject σ) (B : Bool → Nat → Prop)

/-- **Value-dual rays have label-dual labels**, for objective values meeting (W1). A label is
more general than its value, so the labels are dual if they have selected colours (F1,
`SourceDualDescent.dual_of_subst`). They do: a value dual for `B` is objective, so it is a colour
of `B` applied to plain arguments (`ObjectiveRay.selected_head`), and (W1) gives its label the
same colour at the head. -/
theorem edgeValueLabel (hobj : X.values.Objective) (hwl : X.WellLabelled) :
    X.EdgeValueLabel B := by
  intro i j r s h
  obtain ⟨hhr, μ, hμ⟩ := hwl r
  obtain ⟨hhs, ν, hν⟩ := hwl s
  have hsel : ∀ {k : Nat} (t : IndexedRay X.values k) (ℓ : Term σ),
      t.value.headColour = ℓ.headColour → HasSelectedColour B t.value →
        HasSelectedColour B ℓ := by
    intro k t ℓ hh ht
    obtain ⟨p, f, hf, args, heq, -, hp⟩ := (hobj t).selected_head ht
    rw [heq] at hh
    obtain ⟨hf', args', rfl⟩ := Term.eq_app_of_headColour hh.symm
    exact Or.inl hp
  refine SourceDualDescent.dual_of_subst B μ ν _ _ (hsel r _ hhr h.1) (hsel s _ hhs h.2.1) ?_
  rw [hμ, hν]
  exact h

/-- **Label-dual labels whose values' underlying equation has a solution, each value in the scope
of a vertex, have dual values**, for objective values that are instances of their labels. The
labels' duality selects their head colours, which the values share, so each value is a colour of
`B` applied to plain arguments (`ObjectiveRay.selected_head`), and the two colours are opposite.
Forgetting the scopes of the solution (`ScopedTerm.forgetScopes`) gives one instance of each
value's underlying term, and two such instances that agree give the duality
(`dual_prefix_of_erased_instances`). For a loop the two scopes are one: its two values are solved
in one scope, hence also renamed apart. Only the instance part of (W1) is used. -/
theorem edgeLabelValue (hobj : X.values.Objective) (hwl : X.WellLabelled) :
    X.EdgeLabelValue B := by
  intro ι θ a b i j r s hd hsol
  obtain ⟨-, μ, hμ⟩ := hwl r
  obtain ⟨-, ν, hν⟩ := hwl s
  have hr : HasSelectedColour B r.value := by
    rw [← hμ]
    exact hd.1.subst μ
  have hs : HasSelectedColour B s.value := by
    rw [← hν]
    exact hd.2.1.subst ν
  obtain ⟨p, f, hf, u, hu, hpu, hp⟩ := (hobj r).selected_head hr
  obtain ⟨q, g, hg, v, hv, hpv, hq⟩ := (hobj s).selected_head hs
  obtain ⟨u', hu'⟩ := Term.colourHead_of_subst hd.1 μ (hμ.trans hu)
  obtain ⟨v', hv'⟩ := Term.colourHead_of_subst hd.2.1 ν (hν.trans hv)
  have hpq : p = !q ∧ f = g := by
    obtain ⟨-, -, θ', heq⟩ := hd
    rw [hu', hv'] at heq
    injection heq with hhead
    injection hhead with h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hpq, hfg⟩ := hpq
  subst hfg
  have hqp : q = !p := by rw [hpq, Bool.not_not]
  subst hqp
  have h := congrArg ScopedTerm.forgetScopes hsol
  rw [ScopedTerm.forgetScopes_subst_fromTerm, ScopedTerm.forgetScopes_subst_fromTerm, hu, hv] at h
  rw [hu, hv]
  exact dual_prefix_of_erased_instances B p f hf u v hpu hpv hp hq _ _ h

end EnrichedObject

/-! ## The diagram maps -/

namespace EnrichedObject

variable (X : EnrichedObject σ)

/-- The label constellation has the shape of the values. -/
theorem labelConstellation_shape (i : Nat) :
    (X.labelConstellation i).map Sigma.fst = (X.values i).map Sigma.fst := by
  unfold labelConstellation
  cases X.values i <;> rfl

/-- **A ray of the label constellation is the label** at its star index and position. -/
theorem labelConstellation_value {i : Nat} (r : IndexedRay X.labelConstellation i) :
    r.value = X.label i r.index.val := by
  obtain ⟨count, star, found, index⟩ := r
  unfold labelConstellation at found
  cases hv : X.values i with
  | none => rw [hv] at found; cases found
  | some s =>
      rw [hv] at found
      change some (⟨s.1, fun k => X.label i k.val⟩ : RawStar σ) = some ⟨count, star⟩ at found
      injection found with h
      cases h
      rfl

variable {B : Bool → Nat → Prop}

/-- The raw presentation of a diagram over `X` has the shape of the values. -/
theorem labelDiagram_raw_shape (δ : X.LabelDiagram B) (i : Nat) :
    (δ.raw i).map Sigma.fst = (X.values i).map Sigma.fst :=
  (shape_of_quotientOfRaw_eq δ.identifies i).trans (X.labelConstellation_shape i)

/-- The raw presentation of a diagram over the values has the shape of the labels. -/
theorem valueDiagram_raw_shape (ε : DiagramOver (quotientOfRaw X.values) B) (i : Nat) :
    (ε.raw i).map Sigma.fst = (X.labelConstellation i).map Sigma.fst :=
  (shape_of_quotientOfRaw_eq ε.identifies i).trans (X.labelConstellation_shape i).symm

/-- **The rays of a diagram over `X` are its labels, renamed** by one permutation at each star
index. -/
theorem labelDiagram_ray (δ : X.LabelDiagram B) (i : Nat) :
    ∃ ρ : VariablePermutation, ∀ r : IndexedRay δ.raw i,
      r.value = Term.rename ρ.forward (X.label i r.index.val) := by
  obtain ⟨ρ, hρ⟩ := quotientOfRaw_eq_rename_at δ.identifies.symm i
  refine ⟨ρ, fun r => ?_⟩
  rw [IndexedRay.value_eq_rename hρ r]
  have hL : X.labelConstellation.rayTermAt i r.index.val =
      (r.across (shape_of_quotientOfRaw_eq δ.identifies)).value :=
    RawConstellation.rayTermAt_eq (r.across (shape_of_quotientOfRaw_eq δ.identifies))
  rw [hL, X.labelConstellation_value]
  rfl

/-- **The rays of a diagram over the values are the values, renamed** by one permutation at each
star index. -/
theorem valueDiagram_ray (ε : DiagramOver (quotientOfRaw X.values) B) (i : Nat) :
    ∃ ρ : VariablePermutation, ∀ r : IndexedRay ε.raw i,
      r.value = Term.rename ρ.forward (X.values.rayTermAt i r.index.val) := by
  obtain ⟨ρ, hρ⟩ := quotientOfRaw_eq_rename_at ε.identifies.symm i
  exact ⟨ρ, fun r => IndexedRay.value_eq_rename hρ r⟩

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

/-- **The values at the positions of a correct diagram's edges are dual**, for objective values
meeting (W1): its labels there are dual, as the rays of its raw presentation are
(`dual_rename_iff`), and a solution of its equations solves each edge's (`edgeLabelValue`). -/
theorem valueDual (hobj : X.values.Objective) (hwl : X.WellLabelled) (δ : X.LabelDiagram B)
    (hc : X.LabelCorrectAt δ) (e : Fin δ.graph.edgeCount) :
    Dual B ((δ.diagram.presentation.map.edge e).left.across (X.labelDiagram_raw_shape δ)).value
      ((δ.diagram.presentation.map.edge e).right.across (X.labelDiagram_raw_shape δ)).value := by
  obtain ⟨θ, hθ⟩ := hc
  obtain ⟨ρ₁, h₁⟩ := X.labelDiagram_ray δ (δ.diagram.presentation.map.edge e).source
  obtain ⟨ρ₂, h₂⟩ := X.labelDiagram_ray δ (δ.diagram.presentation.map.edge e).target
  have hlab : Dual B
      (X.label (δ.diagram.presentation.map.edge e).source
        (δ.diagram.presentation.map.edge e).left.index.val)
      (X.label (δ.diagram.presentation.map.edge e).target
        (δ.diagram.presentation.map.edge e).right.index.val) := by
    have hd := (δ.diagram.presentation.map.edge e).dual
    rw [h₁, h₂] at hd
    exact (dual_rename_iff B _ _ ρ₁ ρ₂).mp hd
  refine X.edgeLabelValue B hobj hwl θ (δ.graph.source e) (δ.graph.target e) _ _ hlab ?_
  have h := hθ e
  unfold ScopedEquation.Satisfied at h
  change ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.source e)
      (Term.underlying (δ.rayTermOn X.values (δ.diagram.presentation.leftPort e)))) =
    ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.target e)
      (Term.underlying (δ.rayTermOn X.values (δ.diagram.presentation.rightPort e)))) at h
  rw [DiagramOver.rayTermOn_leftPort, DiagramOver.rayTermOn_rightPort] at h
  rw [← RawConstellation.rayTermAt_eq ((δ.diagram.presentation.map.edge e).left.across
      (X.labelDiagram_raw_shape δ)),
    ← RawConstellation.rayTermAt_eq ((δ.diagram.presentation.map.edge e).right.across
      (X.labelDiagram_raw_shape δ))]
  exact h

/-- **The labels at the positions of a diagram's edges over the values are dual**, for objective
values meeting (W1): its values there are dual, as the rays of its raw presentation are
(`dual_rename_iff`), so their labels are (`edgeValueLabel`). -/
theorem labelDual (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (ε : DiagramOver (quotientOfRaw X.values) B) (e : Fin ε.graph.edgeCount) :
    Dual B ((ε.diagram.presentation.map.edge e).left.across (X.valueDiagram_raw_shape ε)).value
      ((ε.diagram.presentation.map.edge e).right.across (X.valueDiagram_raw_shape ε)).value := by
  obtain ⟨ρ₁, h₁⟩ := X.valueDiagram_ray ε (ε.diagram.presentation.map.edge e).source
  obtain ⟨ρ₂, h₂⟩ := X.valueDiagram_ray ε (ε.diagram.presentation.map.edge e).target
  have hs := shape_of_quotientOfRaw_eq ε.identifies
  have hv : Dual B ((ε.diagram.presentation.map.edge e).left.across hs).value
      ((ε.diagram.presentation.map.edge e).right.across hs).value := by
    have hd := (ε.diagram.presentation.map.edge e).dual
    rw [h₁, h₂] at hd
    rw [← RawConstellation.rayTermAt_eq ((ε.diagram.presentation.map.edge e).left.across hs),
      ← RawConstellation.rayTermAt_eq ((ε.diagram.presentation.map.edge e).right.across hs)]
    exact (dual_rename_iff B _ _ ρ₁ ρ₂).mp hd
  rw [X.labelConstellation_value, X.labelConstellation_value]
  exact X.edgeValueLabel B hobj hwl _ _ hv

/-- **The port map of a correct diagram over `X` to the values**: the same vertex labels and
ports, each edge between the values at the positions of its labels (`valueDual`). -/
def valuePortMap (hobj : X.values.Objective) (hwl : X.WellLabelled) (δ : X.LabelDiagram B)
    (hc : X.LabelCorrectAt δ) : δ.diagram.PortMap X.values B :=
  δ.diagram.portMapOfDual (X.labelDiagram_raw_shape δ) (X.valueDual hobj hwl δ hc)

/-- **The diagram over the values of a correct diagram over `X`.** -/
def valueDiagramOf (hobj : X.values.Objective) (hwl : X.WellLabelled) (δ : X.LabelDiagram B)
    (hc : X.LabelCorrectAt δ) : DiagramOver (quotientOfRaw X.values) B :=
  presentedDiagramOver (X.valuePortMap hobj hwl δ hc).diagram

/-- It corresponds to the diagram, by the identity on vertices and edges. -/
def valueCorrespondence (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (δ : X.LabelDiagram B) (hc : X.LabelCorrectAt δ) :
    DiagramOverCorrespondence δ (X.valueDiagramOf hobj hwl δ hc) :=
  (X.valuePortMap hobj hwl δ hc).correspondence δ fun _ => rfl

/-- **The port map of a diagram over the values to the labels**: the same vertex labels and
ports, each edge between the labels at the positions of its values (`labelDual`). -/
def labelPortMap (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (ε : DiagramOver (quotientOfRaw X.values) B) : ε.diagram.PortMap X.labelConstellation B :=
  ε.diagram.portMapOfDual (X.valueDiagram_raw_shape ε) (X.labelDual hobj hwl ε)

/-- **The diagram over `X` of a diagram over the values.** -/
def labelDiagramOf (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (ε : DiagramOver (quotientOfRaw X.values) B) : X.LabelDiagram B :=
  presentedDiagramOver (X.labelPortMap hobj hwl ε).diagram

/-- It corresponds to the diagram, by the identity on vertices and edges. -/
def labelCorrespondence (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (ε : DiagramOver (quotientOfRaw X.values) B) :
    DiagramOverCorrespondence (X.labelDiagramOf hobj hwl ε) ε :=
  ((X.labelPortMap hobj hwl ε).correspondence ε fun _ => rfl).symm

/-- **Saturation is carried by a correspondence between constellations of one shape**: free
ports correspond, at the same star index and position, hence with the same label. -/
theorem saturatedOn_of_correspondence (B : Bool → Nat → Prop) {Ψ Ψ' : Constellation σ}
    {A A' : Bool → Nat → Prop} {δ : DiagramOver Ψ A} {ε : DiagramOver Ψ' A'}
    (f : DiagramOverCorrespondence δ ε) (hshape : ∀ i, (Ψ i).map Sigma.fst = (Ψ' i).map Sigma.fst)
    (hδ : X.SaturatedOn B δ) : X.SaturatedOn B ε := by
  intro p hp t ht
  have hlabel : X.labelAtPort δ (mapRayPort f.vertex.symm p) = X.labelAtPort ε p := by
    change X.label (δ.diagram.presentation.map.vertex (f.vertex.backward p.vertex)) p.position =
      X.label (ε.diagram.presentation.map.vertex p.vertex) p.position
    rw [f.symm.starLabel p.vertex]
    rfl
  rw [← hlabel]
  exact hδ _ ((f.symm.freePort_iff (fun i => (hshape i).symm) p).mp hp) t ht

/-- The constellations of the labels and of the values have one shape. -/
theorem quotient_shape (i : Nat) :
    (quotientOfRaw X.labelConstellation i).map Sigma.fst =
      (quotientOfRaw X.values i).map Sigma.fst := by
  rw [quotientOfRaw_map_fst, quotientOfRaw_map_fst, X.labelConstellation_shape]

variable (B)

/-- **A correspondence keeps what the paper reads** (`CorrespondenceKeeps`), with no hypothesis
on `X`. Ray-injectivity and the free ports are read on the ports; the rays and labels on the
star indices and positions; correctness, read on the values on both sides, up to the renaming of
the value side's raw presentation at each vertex (`DiagramOver.equationOn_renameLocal`). -/
theorem correspondenceKeeps : X.CorrespondenceKeeps B := by
  intro δ ε f
  refine ⟨f.rayInjective_iff, f.freePort_iff X.quotient_shape,
    fun p => ⟨f.rayTermOn_map X.values p, ?_⟩, ?_,
    ⟨X.saturatedOn_of_correspondence B f X.quotient_shape,
      X.saturatedOn_of_correspondence B f.symm fun i => (X.quotient_shape i).symm⟩⟩
  · change X.label (δ.diagram.presentation.map.vertex p.vertex) p.position =
      X.label (ε.diagram.presentation.map.vertex (f.vertex.forward p.vertex)) p.position
    rw [f.starLabel p.vertex]
  · refine (f.familySolvable_equationOn_iff X.values).trans ?_
    obtain ⟨ν, -, hν⟩ := ε.equationOn_renameLocal (R := X.values) (R' := ε.raw) rfl ε.identifies
    have h : ε.underlyingEquation =
        fun e => ScopedEquation.renameLocal ν (ε.equationOn X.values e) :=
      funext fun e => (ε.equationOn_raw e).symm.trans (hν e)
    change _ ↔ ScopedEquation.FamilySolvable ε.underlyingEquation
    rw [h, ScopedEquation.familySolvable_renameLocal_iff]

/-- **A correspondence determines each side up to isomorphism, and isomorphisms carry it**
(`CorrespondenceUnique`), with no hypothesis on `X`: correspondences compose and invert, and over
one constellation they are isomorphisms. -/
theorem correspondenceUnique : X.CorrespondenceUnique B :=
  ⟨fun _ _ _ f g => ⟨(f.trans g.symm).toIso⟩, fun _ _ _ f g => ⟨(f.symm.trans g).toIso⟩,
    fun _ _ _ _ h k f =>
      ⟨((DiagramOverCorrespondence.ofIso h.symm).trans f).trans
        (DiagramOverCorrespondence.ofIso k)⟩⟩

/-- **The correct diagrams correspond** (`CorrectDiagramsCorrespond`), for objective values
meeting (W1): a correct diagram over `X` moves to the values, and a diagram over the values to the
labels, keeping the graph, the star indices and the positions (`valueDiagramOf`,
`labelDiagramOf`); correctness is kept (`correspondenceKeeps`). -/
theorem correctDiagramsCorrespond (hobj : X.values.Objective) (hwl : X.WellLabelled) :
    X.CorrectDiagramsCorrespond B :=
  ⟨fun δ hc => ⟨X.valueDiagramOf hobj hwl δ hc,
      (X.correspondenceKeeps B δ _ (X.valueCorrespondence hobj hwl δ hc)).2.2.2.1.mp hc,
      ⟨X.valueCorrespondence hobj hwl δ hc⟩⟩,
    fun ε hε => ⟨X.labelDiagramOf hobj hwl ε,
      (X.correspondenceKeeps B _ ε (X.labelCorrespondence hobj hwl ε)).2.2.2.1.mpr hε,
      ⟨X.labelCorrespondence hobj hwl ε⟩⟩⟩

/-- The diagram over `X` of a correct diagram over the values is correct. -/
theorem labelCorrectAt_labelDiagramOf (hobj : X.values.Objective) (hwl : X.WellLabelled)
    {ε : DiagramOver (quotientOfRaw X.values) B} (hε : ε.correct2022) :
    X.LabelCorrectAt (X.labelDiagramOf hobj hwl ε) :=
  (X.correspondenceKeeps B _ ε (X.labelCorrespondence hobj hwl ε)).2.2.2.1.mpr hε

/-- **The two maps are inverse to each other, up to isomorphism**: a correct diagram over `X`,
moved to the values and back, is isomorphic to it, by the identity on vertices and edges. -/
theorem labelDiagramOf_valueDiagramOf (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (δ : X.LabelDiagram B) (hc : X.LabelCorrectAt δ) :
    Nonempty (DiagramOverIsomorphism
      (X.labelDiagramOf hobj hwl (X.valueDiagramOf hobj hwl δ hc)) δ) :=
  ⟨((X.labelCorrespondence hobj hwl _).trans (X.valueCorrespondence hobj hwl δ hc).symm).toIso⟩

/-- And a diagram over the values, moved to the labels and back, is isomorphic to it. -/
theorem valueDiagramOf_labelDiagramOf (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (ε : DiagramOver (quotientOfRaw X.values) B)
    (hc : X.LabelCorrectAt (X.labelDiagramOf hobj hwl ε)) :
    Nonempty (DiagramOverIsomorphism
      (X.valueDiagramOf hobj hwl (X.labelDiagramOf hobj hwl ε) hc) ε) :=
  ⟨((X.valueCorrespondence hobj hwl _ hc).symm.trans (X.labelCorrespondence hobj hwl ε)).toIso⟩

/-- **Presentations correspond with the same residual** (`PresentationsCorrespond`), for
objective values meeting (W1). A principal solution of a diagram over `X` is one of its diagram
over the values, whose equations are the same; one of a diagram over the values, read through the
renaming of its raw presentation at each vertex, is one of its diagram over `X`
(`ScopedEquation.PrincipalFamilySolution.unrenameLocal`). The residuals are equal: the same free
ports in the same order, the same values, and the same labels. -/
theorem presentationsCorrespond (hobj : X.values.Objective) (hwl : X.WellLabelled) :
    X.PresentationsCorrespond B := by
  refine ⟨fun δ u => ?_, fun ε u => ?_⟩
  · have hc : X.LabelCorrectAt δ := ⟨u.substitution, u.solves⟩
    let m := X.valuePortMap hobj hwl δ hc
    have heq : ∀ e,
        δ.equationOn X.values e = (X.valueDiagramOf hobj hwl δ hc).underlyingEquation e :=
      fun e => (m.equationOn_eq δ (fun _ => rfl) X.values e).symm.trans
        ((X.valueDiagramOf hobj hwl δ hc).equationOn_raw e)
    refine ⟨X.valueDiagramOf hobj hwl δ hc, u.ofEq heq, ⟨X.valueCorrespondence hobj hwl δ hc⟩, ?_⟩
    rw [DiagramOver.labelledResidual_eq_labelledResidualOn]
    exact m.labelledResidualOn_eq δ rfl X.values X.label _ u rfl
  · let m := X.labelPortMap hobj hwl ε
    obtain ⟨ν, hray, hν⟩ := ε.equationOn_renameLocal (R := X.values) (R' := ε.raw) rfl ε.identifies
    let u₁ : ScopedEquation.PrincipalFamilySolution
        fun e => ScopedEquation.renameLocal ν (ε.equationOn X.values e) :=
      u.ofEq fun e => (ε.equationOn_raw e).symm.trans (hν e)
    let u₂ := u₁.unrenameLocal ν
    refine ⟨X.labelDiagramOf hobj hwl ε,
      u₂.ofEq fun e => (m.equationOn_eq ε (fun _ => rfl) X.values e).symm,
      ⟨X.labelCorrespondence hobj hwl ε⟩, ?_⟩
    rw [DiagramOver.labelledResidual_eq_labelledResidualOn]
    refine (m.labelledResidualOn_eq ε rfl X.values X.label _ u₂ rfl).trans ?_
    exact ε.labelledResidualOn_rename X.label ν hray u₂ _ fun _ _ => rfl

end EnrichedObject

/-! ## The class bijection -/

namespace LabelClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- A class of `Cl_B(X)` and a class of `EnrichedClass X B` **correspond** when some
presentations of them do. -/
def Corresponds (c : LabelClass X B) (κ : EnrichedClass X B) : Prop :=
  ∃ (δ : X.LabelDiagram B) (ε : DiagramOver (quotientOfRaw X.values) B),
    sourceDiagramOf δ = c.val.val ∧ sourceDiagramOf ε = κ.val.val ∧
      Nonempty (DiagramOverCorrespondence δ ε)

/-- **Corresponding classes: all their presentations correspond**, as isomorphisms carry
correspondences. -/
theorem Corresponds.correspondence {c : LabelClass X B} {κ : EnrichedClass X B}
    (h : c.Corresponds κ) (δ : X.LabelDiagram B) (ε : DiagramOver (quotientOfRaw X.values) B)
    (hδ : sourceDiagramOf δ = c.val.val) (hε : sourceDiagramOf ε = κ.val.val) :
    Nonempty (DiagramOverCorrespondence δ ε) := by
  obtain ⟨δ₀, ε₀, hδ₀, hε₀, ⟨f⟩⟩ := h
  obtain ⟨i⟩ : Nonempty (DiagramOverIsomorphism δ δ₀) := Quotient.exact (hδ.trans hδ₀.symm)
  obtain ⟨k⟩ : Nonempty (DiagramOverIsomorphism ε₀ ε) := Quotient.exact (hε₀.trans hε.symm)
  exact ⟨((DiagramOverCorrespondence.ofIso i).trans f).trans (DiagramOverCorrespondence.ofIso k)⟩

/-- A diagram over the values that corresponds to a presentation of `c` presents the class that
`c` corresponds to. -/
theorem Corresponds.represents_right {c : LabelClass X B} {κ : EnrichedClass X B}
    (h : c.Corresponds κ) {δ : X.LabelDiagram B} {ε : DiagramOver (quotientOfRaw X.values) B}
    (hδ : sourceDiagramOf δ = c.val.val) (f : DiagramOverCorrespondence δ ε) :
    sourceDiagramOf ε = κ.val.val := by
  obtain ⟨ε₀, hε₀⟩ := Quotient.exists_rep κ.val.val
  obtain ⟨g⟩ := h.correspondence δ ε₀ hδ hε₀
  exact (sourceDiagram_eq_of_iso (f.symm.trans g).toIso).trans hε₀

/-- A diagram over `X` that corresponds to a presentation of `κ` presents the class that
corresponds to `κ`. -/
theorem Corresponds.represents_left {c : LabelClass X B} {κ : EnrichedClass X B}
    (h : c.Corresponds κ) {δ : X.LabelDiagram B} {ε : DiagramOver (quotientOfRaw X.values) B}
    (hε : sourceDiagramOf ε = κ.val.val) (f : DiagramOverCorrespondence δ ε) :
    sourceDiagramOf δ = c.val.val := by
  obtain ⟨δ₀, hδ₀⟩ := Quotient.exists_rep c.val.val
  obtain ⟨g⟩ := h.correspondence δ₀ ε hδ₀ hε
  exact (sourceDiagram_eq_of_iso (f.trans g.symm).toIso).trans hδ₀

/-- **A class corresponds to at most one class.** -/
theorem Corresponds.unique_right {c : LabelClass X B} {κ κ' : EnrichedClass X B}
    (h : c.Corresponds κ) (h' : c.Corresponds κ') : κ = κ' := by
  obtain ⟨δ, ε, hδ, hε, ⟨f⟩⟩ := h
  exact Subtype.ext (Subtype.ext (hε.symm.trans (h'.represents_right hδ f)))

/-- **A class is corresponded to by at most one class.** -/
theorem Corresponds.unique_left {c c' : LabelClass X B} {κ : EnrichedClass X B}
    (h : c.Corresponds κ) (h' : c'.Corresponds κ) : c = c' := by
  obtain ⟨δ, ε, hδ, hε, ⟨f⟩⟩ := h
  exact Subtype.ext (Subtype.ext (hδ.symm.trans (h'.represents_left hε f)))

end LabelClass

namespace EnrichedObject

variable (X : EnrichedObject σ) (B : Bool → Nat → Prop)

/-- **Every class of `Cl_B(X)` corresponds to a class**, for objective values meeting (W1): a
presentation moves to the values (`valueDiagramOf`), keeping ray-injectivity, saturation and
correctness (`correspondenceKeeps`). -/
theorem exists_corresponds (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (c : LabelClass X B) : ∃ κ : EnrichedClass X B, c.Corresponds κ := by
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep c.val.val
  have hri : DiagramRayInjective δ := by
    have h := c.val.property
    rw [← hδ] at h
    exact h
  have hsat : X.LabelSaturatedAt B δ := by
    have h := c.property.1
    rw [← hδ] at h
    exact h
  have hc : X.LabelCorrectAt δ := by
    have h := c.property.2
    rw [← hδ] at h
    exact h
  have keeps := X.correspondenceKeeps B δ _ (X.valueCorrespondence hobj hwl δ hc)
  exact ⟨⟨⟨sourceDiagramOf (X.valueDiagramOf hobj hwl δ hc), keeps.1.mp hri⟩,
      keeps.2.2.2.2.mp hsat, keeps.2.2.2.1.mp hc⟩,
    δ, _, hδ, rfl, ⟨X.valueCorrespondence hobj hwl δ hc⟩⟩

/-- **Every class corresponds to a class of `Cl_B(X)`**, for objective values meeting (W1): a
presentation moves to the labels (`labelDiagramOf`). -/
theorem exists_corresponded (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (κ : EnrichedClass X B) : ∃ c : LabelClass X B, c.Corresponds κ := by
  obtain ⟨ε, hε⟩ := Quotient.exists_rep κ.val.val
  have hri : DiagramRayInjective ε := by
    have h := κ.val.property
    rw [← hε] at h
    exact h
  have hsat : X.SaturatedAt B ε := by
    have h := κ.property.1
    rw [← hε] at h
    exact h
  have hc : ε.correct2022 := by
    have h := κ.property.2
    rw [← hε] at h
    exact h
  have keeps := X.correspondenceKeeps B _ ε (X.labelCorrespondence hobj hwl ε)
  exact ⟨⟨⟨sourceDiagramOf (X.labelDiagramOf hobj hwl ε), keeps.1.mpr hri⟩,
      keeps.2.2.2.2.mpr hsat, keeps.2.2.2.1.mpr hc⟩,
    _, ε, rfl, hε, ⟨X.labelCorrespondence hobj hwl ε⟩⟩

/-- **The classes correspond** (`ClassesCorrespond`), for objective values meeting (W1): the
correspondence of classes is a bijection (`exists_corresponds`, `exists_corresponded`,
`LabelClass.Corresponds.unique_right`, `LabelClass.Corresponds.unique_left`), and corresponding
classes have presentations with equal residuals (`presentationsCorrespond`), hence the same
entries and labelled entries. The bijection is chosen (`Classical.choose`). -/
theorem classesCorrespond (hobj : X.values.Objective) (hwl : X.WellLabelled) :
    X.ClassesCorrespond B := by
  have hex := X.exists_corresponds B hobj hwl
  have hsurj := X.exists_corresponded B hobj hwl
  let F : IndexBijection (LabelClass X B) (EnrichedClass X B) :=
    { forward := fun c => Classical.choose (hex c)
      backward := fun κ => Classical.choose (hsurj κ)
      leftInv := fun c =>
        (Classical.choose_spec (hsurj _)).unique_left (Classical.choose_spec (hex c))
      rightInv := fun κ =>
        (Classical.choose_spec (hex _)).unique_right (Classical.choose_spec (hsurj κ)) }
  refine ⟨F, fun c => ?_⟩
  have hF : c.Corresponds (F.forward c) := Classical.choose_spec (hex c)
  have hto : ∀ P : c.Presentation,
      ∃ P' : (F.forward c).Presentation, P'.residual = P.residual := by
    intro P
    obtain ⟨ε, u', ⟨f⟩, hres⟩ := (X.presentationsCorrespond B hobj hwl).1 P.diagram P.solution
    exact ⟨⟨ε, hF.represents_right P.represents f, u'⟩, hres⟩
  have hfrom : ∀ P : (F.forward c).Presentation,
      ∃ P' : c.Presentation, P'.residual = P.residual := by
    intro P
    obtain ⟨δ, u', ⟨f⟩, hres⟩ := (X.presentationsCorrespond B hobj hwl).2 P.diagram P.solution
    exact ⟨⟨δ, hF.represents_left P.represents f, u'⟩, hres⟩
  refine ⟨fun s => ⟨fun ⟨P, hP⟩ => ?_, fun ⟨P, hP⟩ => ?_⟩,
    fun s => ⟨fun ⟨P, hP⟩ => ?_, fun ⟨P, hP⟩ => ?_⟩, hF.correspondence⟩
  · obtain ⟨P', hP'⟩ := hto P
    exact ⟨P', by rw [hP']; exact hP⟩
  · obtain ⟨P', hP'⟩ := hfrom P
    exact ⟨P', by rw [hP']; exact hP⟩
  · obtain ⟨P', hP'⟩ := hto P
    exact ⟨P', by rw [hP']; exact hP⟩
  · obtain ⟨P', hP'⟩ := hfrom P
    exact ⟨P', by rw [hP']; exact hP⟩

end EnrichedObject

end TranscendentalSyntax.SourceStellar
