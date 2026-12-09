import TranscendentalSyntax.EnrichedExecution
import TranscendentalSyntax.PartialExecutionContraction

/-!
# Enriched execution: the paper's diagrams, read on labels

`EnrichedExecution` reads a diagram's edges on **values**, as the library's diagrams read rays
(HAP's representation R2). The paper's Def `enriched-execution` reads them on **labels**: a
diagram over `X` for `B` is a diagram over the stars of `L` whose edges join ports with labels
dual for `B`; it is correct when the equations between the values at the ends of its edges
have a solution, the values of each vertex renamed apart from those of the others; and
saturated when no free port has a label dual for `B` to an obligation. The review made the
correspondence between the two readings M1's acceptance criterion (#58 record 7540076431).
This module states the paper's reading without value duality, and states the correspondence.

- **Diagrams over two constellations with the same ports.** A `DiagramOverCorrespondence`
  between diagrams over two constellations is a bijection of vertices keeping star indices and
  one of edges keeping each link's two ports, the fields of `DiagramOverIsomorphism` across
  constellations. Equations and residuals are read on any raw constellation at the star indices
  and positions of a diagram's ports (`DiagramOver.rayTermOn`, `DiagramOver.equationOn`,
  `DiagramOver.labelledResidualOn`); solvability of these equations is carried by every
  correspondence (`DiagramOverCorrespondence.familySolvable_equationOn_iff`).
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
- **The targets** (M1's gate). The edge lemmas: value-dual rays have label-dual labels
  (`EnrichedObject.EdgeValueLabel`), and label-dual labels whose values' underlying equation is
  solved in per-vertex scopes have dual values (`EnrichedObject.EdgeLabelValue`). Correct
  diagrams on the two readings correspond (`EnrichedObject.CorrectDiagramsCorrespond`), and every
  correspondence keeps ray-injectivity, free ports, values, labels, correctness and saturation
  (`EnrichedObject.CorrespondenceKeeps`), determines each side up to isomorphism and is carried
  by isomorphisms (`EnrichedObject.CorrespondenceUnique`). Presentations correspond with the
  same residual (`EnrichedObject.PresentationsCorrespond`), and the classes biject, keeping
  entries and labelled entries (`EnrichedObject.ClassesCorrespond`).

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

**Not claimed.** The targets are statements here.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the definitions and targets are original
(#58 records 7527128604 and 7540076431).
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
    ScopedEquation.mapScope f.vertex.forward (δ.equationOn R e) = ε.equationOn R (f.edge.forward e) ∨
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
def LabelCorrect (B : Bool → Nat → Prop) (d : SourceDiagram (quotientOfRaw X.labelConstellation) B) :
    Prop :=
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
      ∃ (δ : X.LabelDiagram B) (u' : ScopedEquation.PrincipalFamilySolution (δ.equationOn X.values)),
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


end TranscendentalSyntax.SourceStellar
