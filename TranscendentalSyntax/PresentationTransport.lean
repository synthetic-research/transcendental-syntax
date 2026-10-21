import TranscendentalSyntax.ConstellationIdentity
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.EquationInvariance
import TranscendentalSyntax.RayDuality

/-!
# Transporting diagrams across equivalent presentations

#135, gate 2 (structural part, free ports and correctness). An equivalence of
presentations (`RawConstellation.PresentationEquiv`) changes three things: the
indices of the star occurrences, the order of each star's rays, and each star's
variables. A diagram over one presentation is transported to the other:
- a ray moves to the corresponding occurrence and position, and its value is
  renamed by its star's permutation (`PresentationEquiv.ray_value`);
- a dependency edge is transported with a duality certificate for its renamed
  rays, because duality is invariant under renaming each side (`dual_rename`);
- a graph homomorphism keeps its graph, with each vertex label moved by the
  occurrence bijection;
- a port moves by its star's ray bijection, injectively on ray positions
  (`PresentationEquiv.port_injective`). So the simple ray-link condition
  (`PresentationEquiv.simpleRayLinks_presentation`) and ray-injectivity
  (`DiagramOver.transport_rayInjective`) are transported;
- a transported diagram's equations are the original ones, with each vertex's
  variables renamed by its star's permutation
  (`DiagramOver.transport_underlyingEquation`), so correctness is transported
  both ways (`DiagramOver.transport_correct2022_iff`);
- a port is available exactly when its position is below its star's number of
  rays (`DiagramOver.portAvailable_iff`), and the free ports of a diagram and of
  its transport correspond one to one (`DiagramOver.transportFreePortBijection`).

Actualisation is transported in `PresentationActualisation`, and classes of
diagrams, extension and saturation, with identity, inverse and composition laws
on classes, in `PresentationSaturation`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Rays as occurrences and positions -/

section Rays

variable {σ : Signature} {Φ : RawConstellation σ}

/-- The occurrence a ray lies in. -/
def IndexedRay.occurrence {i : Nat} (r : IndexedRay Φ i) : Φ.Occurrence :=
  ⟨i, by rw [r.found]; rfl⟩

theorem IndexedRay.starAt_occurrence {i : Nat} (r : IndexedRay Φ i) :
    Φ.starAt r.occurrence = ⟨r.count, r.star⟩ :=
  Option.get_of_eq_some _ r.found

/-- The position of a ray in its occurrence's star. -/
def IndexedRay.position {i : Nat} (r : IndexedRay Φ i) : Fin (Φ.starAt r.occurrence).1 :=
  Fin.cast (congrArg Sigma.fst r.starAt_occurrence).symm r.index

private theorem star_cast {n : Nat} {f : Star σ n} {s : RawStar σ} (h : s = ⟨n, f⟩)
    (k : Fin n) : s.2 (Fin.cast (congrArg Sigma.fst h).symm k) = f k := by
  subst h
  rfl

theorem IndexedRay.value_eq {i : Nat} (r : IndexedRay Φ i) :
    r.value = (Φ.starAt r.occurrence).2 r.position :=
  (star_cast r.starAt_occurrence r.index).symm

/-- The ray at a position of an occurrence. -/
def RawConstellation.rayAt (Φ : RawConstellation σ) (o : Φ.Occurrence)
    (k : Fin (Φ.starAt o).1) : IndexedRay Φ o.val where
  count := (Φ.starAt o).1
  star := (Φ.starAt o).2
  found := (Option.some_get o.property).symm
  index := k

end Rays

/-! ## Transport along an equivalence of presentations -/

namespace RawConstellation.PresentationEquiv

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {A : Bool → Nat → Prop}
  (e : PresentationEquiv Φ Φ')

/-- A **ray, transported**: its occurrence by the occurrence bijection, and its
position by the ray bijection of its star. -/
def ray {i : Nat} (r : IndexedRay Φ i) : IndexedRay Φ' (e.occurrence.forward r.occurrence).val :=
  Φ'.rayAt _ ((e.star r.occurrence).rays.forward r.position)

/-- A transported ray is the ray renamed by its star's permutation. -/
theorem ray_value {i : Nat} (r : IndexedRay Φ i) :
    (e.ray r).value = Term.rename (e.star r.occurrence).permutation.forward r.value := by
  rw [r.value_eq]
  exact ((e.star r.occurrence).maps r.position).symm

/-- A **dependency edge, transported**, with a duality certificate for the
renamed rays: both rays are renamed by their own stars' permutations
(`dual_rename`). -/
def edge (d : DependencyEdge Φ A) : DependencyEdge Φ' A where
  source := (e.occurrence.forward d.left.occurrence).val
  target := (e.occurrence.forward d.right.occurrence).val
  left := e.ray d.left
  right := e.ray d.right
  dual := by
    rw [e.ray_value, e.ray_value]
    exact dual_rename A _ _ _ _ d.dual

/-- A **graph homomorphism, transported**: the same graph, with each vertex label
moved by the occurrence bijection and each edge transported. -/
def homomorphism {g : FiniteMultigraph} (m : GraphHomomorphism Φ A g) :
    GraphHomomorphism Φ' A g where
  vertex v := (e.occurrence.forward ⟨m.vertex v, m.vertexDefined v⟩).val
  vertexDefined v := (e.occurrence.forward ⟨m.vertex v, m.vertexDefined v⟩).property
  edge f := e.edge (m.edge f)
  preservesSource f := by
    change (e.occurrence.forward (m.edge f).left.occurrence).val =
      (e.occurrence.forward ⟨m.vertex (g.source f), m.vertexDefined _⟩).val
    rw [show (m.edge f).left.occurrence = ⟨m.vertex (g.source f), m.vertexDefined _⟩ from
      Subtype.ext (m.preservesSource f)]
  preservesTarget f := by
    change (e.occurrence.forward (m.edge f).right.occurrence).val =
      (e.occurrence.forward ⟨m.vertex (g.target f), m.vertexDefined _⟩).val
    rw [show (m.edge f).right.occurrence = ⟨m.vertex (g.target f), m.vertexDefined _⟩ from
      Subtype.ext (m.preservesTarget f)]

/-- A diagram presentation, transported: the same graph. -/
def presentation (δ : DiagramPresentation Φ A) : DiagramPresentation Φ' A :=
  ⟨δ.graph, e.homomorphism δ.map⟩

/-- The occurrence labelling a vertex. -/
def vertexOccurrence {g : FiniteMultigraph} (m : GraphHomomorphism Φ A g)
    (v : Fin g.vertexCount) : Φ.Occurrence :=
  ⟨m.vertex v, m.vertexDefined v⟩

/-- A **port, transported**: a ray position of the vertex's star moves by that
star's ray bijection; other positions stay. -/
def port (δ : DiagramPresentation Φ A) (p : RayPort δ.graph) : RayPort δ.graph :=
  if h : p.position < (Φ.starAt (vertexOccurrence δ.map p.vertex)).1 then
    ⟨p.vertex, ((e.star (vertexOccurrence δ.map p.vertex)).rays.forward ⟨p.position, h⟩).val⟩
  else p

/-- Ray bijections at propositionally equal occurrences agree. -/
private theorem rays_forward_val {o o' : Φ.Occurrence} (h : o = o')
    (k : Fin (Φ.starAt o).1) (k' : Fin (Φ.starAt o').1) (hk : k.val = k'.val) :
    ((e.star o).rays.forward k).val = ((e.star o').rays.forward k').val := by
  subst h
  rw [Fin.ext hk]

/-- An edge end's position is a ray position of its vertex's star. -/
private theorem leftPort_lt (δ : DiagramPresentation Φ A) (f : Fin δ.graph.edgeCount) :
    (δ.leftPort f).position < (Φ.starAt (vertexOccurrence δ.map (δ.leftPort f).vertex)).1 := by
  have ho : (δ.map.edge f).left.occurrence = vertexOccurrence δ.map (δ.graph.source f) :=
    Subtype.ext (δ.map.preservesSource f)
  have hlt := (δ.map.edge f).left.position.isLt
  change (δ.map.edge f).left.index.val < _
  change (δ.map.edge f).left.index.val < (Φ.starAt (δ.map.edge f).left.occurrence).1 at hlt
  rwa [ho] at hlt

private theorem rightPort_lt (δ : DiagramPresentation Φ A) (f : Fin δ.graph.edgeCount) :
    (δ.rightPort f).position < (Φ.starAt (vertexOccurrence δ.map (δ.rightPort f).vertex)).1 := by
  have ho : (δ.map.edge f).right.occurrence = vertexOccurrence δ.map (δ.graph.target f) :=
    Subtype.ext (δ.map.preservesTarget f)
  have hlt := (δ.map.edge f).right.position.isLt
  change (δ.map.edge f).right.index.val < _
  change (δ.map.edge f).right.index.val < (Φ.starAt (δ.map.edge f).right.occurrence).1 at hlt
  rwa [ho] at hlt

/-- The transported presentation's edge ends are the transported ports. -/
theorem leftPort_presentation (δ : DiagramPresentation Φ A) (f : Fin δ.graph.edgeCount) :
    (e.presentation δ).leftPort f = e.port δ (δ.leftPort f) := by
  unfold port
  rw [dite_eq_left (leftPort_lt δ f)]
  have ho : (δ.map.edge f).left.occurrence = vertexOccurrence δ.map (δ.graph.source f) :=
    Subtype.ext (δ.map.preservesSource f)
  change (⟨δ.graph.source f, ((e.star (δ.map.edge f).left.occurrence).rays.forward
      (δ.map.edge f).left.position).val⟩ : RayPort δ.graph) = _
  exact congrArg (RayPort.mk _) (rays_forward_val e ho _ _ rfl)

theorem rightPort_presentation (δ : DiagramPresentation Φ A) (f : Fin δ.graph.edgeCount) :
    (e.presentation δ).rightPort f = e.port δ (δ.rightPort f) := by
  unfold port
  rw [dite_eq_left (rightPort_lt δ f)]
  have ho : (δ.map.edge f).right.occurrence = vertexOccurrence δ.map (δ.graph.target f) :=
    Subtype.ext (δ.map.preservesTarget f)
  change (⟨δ.graph.target f, ((e.star (δ.map.edge f).right.occurrence).rays.forward
      (δ.map.edge f).right.position).val⟩ : RayPort δ.graph) = _
  exact congrArg (RayPort.mk _) (rays_forward_val e ho _ _ rfl)

/-- Transporting is injective on ray positions. -/
theorem port_injective (δ : DiagramPresentation Φ A) {p q : RayPort δ.graph}
    (hp : p.position < (Φ.starAt (vertexOccurrence δ.map p.vertex)).1)
    (hq : q.position < (Φ.starAt (vertexOccurrence δ.map q.vertex)).1)
    (h : e.port δ p = e.port δ q) : p = q := by
  unfold port at h
  rw [dite_eq_left hp, dite_eq_left hq] at h
  obtain ⟨pv, pp⟩ := p
  obtain ⟨qv, qp⟩ := q
  injection h with hv hpos
  subst hv
  have hk := (e.star (vertexOccurrence δ.map pv)).rays.leftInv ⟨pp, hp⟩
  rw [show (e.star (vertexOccurrence δ.map pv)).rays.forward ⟨pp, hp⟩ =
    (e.star (vertexOccurrence δ.map pv)).rays.forward ⟨qp, hq⟩ from Fin.ext hpos,
    (e.star (vertexOccurrence δ.map pv)).rays.leftInv] at hk
  exact congrArg (RayPort.mk pv) (congrArg Fin.val hk).symm

/-- **The simple ray-link condition is transported**: positions move injectively. -/
theorem simpleRayLinks_presentation {δ : DiagramPresentation Φ A} (h : SimpleRayLinks δ) :
    SimpleRayLinks (e.presentation δ) := by
  have hl := leftPort_lt δ
  have hr := rightPort_lt δ
  have pl : ∀ f : Fin δ.graph.edgeCount,
      (e.presentation δ).leftPort f = e.port δ (δ.leftPort f) := e.leftPort_presentation δ
  have pr : ∀ f : Fin δ.graph.edgeCount,
      (e.presentation δ).rightPort f = e.port δ (δ.rightPort f) := e.rightPort_presentation δ
  refine ⟨fun f hf => h.1 f ?_, fun f f' hne hlink => h.2 f f' hne ?_⟩
  · exact e.port_injective δ (hl f) (hr f) ((pl f).symm.trans (hf.trans (pr f)))
  · rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e.port_injective δ (hl f) (hl f') ((pl f).symm.trans (h1.trans (pl f'))),
        e.port_injective δ (hr f) (hr f') ((pr f).symm.trans (h2.trans (pr f')))⟩
    · exact Or.inr ⟨e.port_injective δ (hl f) (hr f') ((pl f).symm.trans (h1.trans (pr f'))),
        e.port_injective δ (hr f) (hl f') ((pr f).symm.trans (h2.trans (pl f')))⟩

/-- A **presented diagram, transported**: the same connected graph. -/
def presentedDiagram (δ : PresentedDiagram Φ A) : PresentedDiagram Φ' A where
  presentation := e.presentation δ.presentation
  connected := δ.connected
  rayLinksSimple := e.simpleRayLinks_presentation δ.rayLinksSimple

end RawConstellation.PresentationEquiv

/-- A **diagram, transported** along an equivalence of its raw presentation:
a diagram over the other constellation. -/
def DiagramOver.transport {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) {Φ' : RawConstellation σ} (e : δ.raw.PresentationEquiv Φ') :
    DiagramOver (quotientOfRaw Φ') A :=
  presentedDiagramOver (e.presentedDiagram δ.diagram)

/-- **Ray-injectivity is transported**: two edges that use one transported port
use one original port. -/
theorem DiagramOver.transport_rayInjective {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) {Φ' : RawConstellation σ}
    (e : δ.raw.PresentationEquiv Φ') (h : DiagramRayInjective δ) :
    DiagramRayInjective (δ.transport e) := by
  have pl : ∀ f : Fin δ.diagram.presentation.graph.edgeCount,
      (e.presentation δ.diagram.presentation).leftPort f =
        e.port δ.diagram.presentation (δ.diagram.presentation.leftPort f) :=
    e.leftPort_presentation δ.diagram.presentation
  have pr : ∀ f : Fin δ.diagram.presentation.graph.edgeCount,
      (e.presentation δ.diagram.presentation).rightPort f =
        e.port δ.diagram.presentation (δ.diagram.presentation.rightPort f) :=
    e.rightPort_presentation δ.diagram.presentation
  have hl := RawConstellation.PresentationEquiv.leftPort_lt δ.diagram.presentation
  have hr := RawConstellation.PresentationEquiv.rightPort_lt δ.diagram.presentation
  intro p f g hf hg
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact h _ f g (Or.inl rfl) (Or.inl (e.port_injective _ (hl g) (hl f)
      ((pl g).symm.trans (hg.trans (hf.symm.trans (pl f))))))
  · exact h _ f g (Or.inl rfl) (Or.inr (e.port_injective _ (hr g) (hl f)
      ((pr g).symm.trans (hg.trans (hf.symm.trans (pl f))))))
  · exact h _ f g (Or.inr rfl) (Or.inl (e.port_injective _ (hl g) (hr f)
      ((pl g).symm.trans (hg.trans (hf.symm.trans (pr f))))))
  · exact h _ f g (Or.inr rfl) (Or.inr (e.port_injective _ (hr g) (hr f)
      ((pr g).symm.trans (hg.trans (hf.symm.trans (pr f))))))

/-! ## Equations and correctness -/

namespace RawConstellation.PresentationEquiv

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {A : Bool → Nat → Prop}
  (e : PresentationEquiv Φ Φ')

/-- The permutation of the star at each vertex. -/
def vertexPermutation {g : FiniteMultigraph} (m : GraphHomomorphism Φ A g)
    (v : Fin g.vertexCount) : VariablePermutation :=
  (e.star (vertexOccurrence m v)).permutation

private theorem permutation_congr {o o' : Φ.Occurrence} (h : o = o') :
    (e.star o).permutation = (e.star o').permutation := by
  subst h
  rfl

end RawConstellation.PresentationEquiv

section Diagrams

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
  (δ : DiagramOver Ψ A) {Φ' : RawConstellation σ} (e : δ.raw.PresentationEquiv Φ')

/-- **A transported diagram's equations are the original ones, renamed at each
vertex by its star's permutation.** -/
theorem DiagramOver.transport_underlyingEquation
    (f : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.transport e).underlyingEquation f =
      ScopedEquation.renameLocal (e.vertexPermutation δ.diagram.presentation.map)
        (δ.underlyingEquation f) := by
  have hs : (δ.diagram.presentation.map.edge f).left.occurrence =
      RawConstellation.PresentationEquiv.vertexOccurrence δ.diagram.presentation.map
        (δ.diagram.presentation.graph.source f) :=
    Subtype.ext (δ.diagram.presentation.map.preservesSource f)
  have ht : (δ.diagram.presentation.map.edge f).right.occurrence =
      RawConstellation.PresentationEquiv.vertexOccurrence δ.diagram.presentation.map
        (δ.diagram.presentation.graph.target f) :=
    Subtype.ext (δ.diagram.presentation.map.preservesTarget f)
  change (⟨ScopedTerm.fromTerm (δ.diagram.presentation.graph.source f)
        (Term.underlying (e.ray (δ.diagram.presentation.map.edge f).left).value),
      ScopedTerm.fromTerm (δ.diagram.presentation.graph.target f)
        (Term.underlying (e.ray (δ.diagram.presentation.map.edge f).right).value)⟩ :
        ScopedEquation σ _) =
    ⟨ScopedTerm.renameLocal _ (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source f)
        (Term.underlying (δ.diagram.presentation.map.edge f).left.value)),
      ScopedTerm.renameLocal _ (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target f)
        (Term.underlying (δ.diagram.presentation.map.edge f).right.value))⟩
  rw [e.ray_value, e.ray_value, Term.underlying_rename, Term.underlying_rename,
    ScopedTerm.renameLocal_fromTerm, ScopedTerm.renameLocal_fromTerm]
  unfold RawConstellation.PresentationEquiv.vertexPermutation
  rw [← e.permutation_congr hs, ← e.permutation_congr ht]

/-- **Correctness is transported** (ES2022 Def 2.23): renaming each vertex's
variables neither creates nor destroys a solution
(`ScopedEquation.familySolvable_renameLocal_iff`). -/
theorem DiagramOver.transport_correct2022_iff :
    (δ.transport e).correct2022 ↔ δ.correct2022 := by
  change ScopedEquation.FamilySolvable (δ.transport e).underlyingEquation ↔
    ScopedEquation.FamilySolvable δ.underlyingEquation
  rw [show (δ.transport e).underlyingEquation =
      fun f => ScopedEquation.renameLocal (e.vertexPermutation δ.diagram.presentation.map)
        (δ.underlyingEquation f) from funext (δ.transport_underlyingEquation e)]
  exact ScopedEquation.familySolvable_renameLocal_iff _ _

end Diagrams

/-! ## Free ports -/

section FreePorts

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
  (δ : DiagramOver Ψ A) {Φ' : RawConstellation σ} (e : δ.raw.PresentationEquiv Φ')

/-- A port is available exactly when its position is below the number of rays
of its vertex's star. -/
theorem DiagramOver.portAvailable_iff (p : RayPort δ.diagram.presentation.graph) :
    PortAvailable δ p ↔ p.position <
      (δ.raw.starAt (RawConstellation.PresentationEquiv.vertexOccurrence
        δ.diagram.presentation.map p.vertex)).1 := by
  have hΨ : Ψ (δ.diagram.presentation.map.vertex p.vertex) =
      quotientOfRaw δ.raw (δ.diagram.presentation.map.vertex p.vertex) :=
    congrFun δ.identifies.symm _
  constructor
  · rintro ⟨s, hs, hlt⟩
    rw [hΨ] at hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hget : δ.raw.starAt (RawConstellation.PresentationEquiv.vertexOccurrence
        δ.diagram.presentation.map p.vertex) = x := Option.get_of_eq_some _ hx
    rw [hget]
    exact hlt
  · intro h
    exact ⟨_, hΨ.trans (Option.map_eq_some_iff.mpr
      ⟨_, Option.eq_some_of_isSome (δ.diagram.presentation.map.vertexDefined p.vertex), rfl⟩), h⟩

private theorem port_available {p : RayPort δ.diagram.presentation.graph}
    (hp : PortAvailable δ p) :
    PortAvailable (δ.transport e) (e.port δ.diagram.presentation p) := by
  refine ((δ.transport e).portAvailable_iff _).mpr ?_
  unfold RawConstellation.PresentationEquiv.port
  rw [dite_eq_left ((δ.portAvailable_iff p).mp hp)]
  exact Fin.isLt _

/-- A port of the transported diagram, moved back. -/
private def unport (q : RayPort (δ.transport e).diagram.presentation.graph)
    (hq : PortAvailable (δ.transport e) q) : RayPort δ.diagram.presentation.graph :=
  ⟨q.vertex, ((e.star (RawConstellation.PresentationEquiv.vertexOccurrence
    δ.diagram.presentation.map q.vertex)).rays.backward
      ⟨q.position, ((δ.transport e).portAvailable_iff q).mp hq⟩).val⟩

private theorem port_unport (q : RayPort (δ.transport e).diagram.presentation.graph)
    (hq : PortAvailable (δ.transport e) q) :
    e.port δ.diagram.presentation (unport δ e q hq) = q := by
  obtain ⟨v, k⟩ := q
  unfold RawConstellation.PresentationEquiv.port unport
  dsimp only
  rw [dite_eq_left (Fin.isLt _), (e.star _).rays.rightInv]
  rfl

private theorem unport_port (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable δ p) : unport δ e (e.port _ p) (port_available δ e hp) = p :=
  e.port_injective δ.diagram.presentation (Fin.isLt _) ((δ.portAvailable_iff p).mp hp)
    (port_unport δ e _ _)

/-- **The free ports correspond** across the transport (ES2022 Notation 2.18): a
free port moves to a free port, and back. -/
def DiagramOver.transportFreePortBijection :
    IndexBijection {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort (δ.transport e).diagram.presentation.graph // FreePort (δ.transport e) q} where
  forward p := ⟨e.port δ.diagram.presentation p.val, by
    have hlt := (δ.portAvailable_iff p.val).mp p.property.1
    refine ⟨port_available δ e p.property.1, ?_⟩
    rintro ⟨f, hf | hf⟩
    · exact p.property.2 ⟨f, Or.inl (e.port_injective δ.diagram.presentation
        (RawConstellation.PresentationEquiv.leftPort_lt δ.diagram.presentation f) hlt
        ((e.leftPort_presentation δ.diagram.presentation f).symm.trans hf))⟩
    · exact p.property.2 ⟨f, Or.inr (e.port_injective δ.diagram.presentation
        (RawConstellation.PresentationEquiv.rightPort_lt δ.diagram.presentation f) hlt
        ((e.rightPort_presentation δ.diagram.presentation f).symm.trans hf))⟩⟩
  backward q := ⟨unport δ e q.val q.property.1, by
    refine ⟨(δ.portAvailable_iff _).mpr (Fin.isLt _), ?_⟩
    rintro ⟨f, hf | hf⟩
    · exact q.property.2 ⟨f, Or.inl ((e.leftPort_presentation _ f).trans
        ((congrArg (e.port _) hf).trans (port_unport δ e _ _)))⟩
    · exact q.property.2 ⟨f, Or.inr ((e.rightPort_presentation _ f).trans
        ((congrArg (e.port _) hf).trans (port_unport δ e _ _)))⟩⟩
  leftInv p := Subtype.ext (unport_port δ e p.val p.property.1)
  rightInv q := Subtype.ext (port_unport δ e q.val q.property.1)

end FreePorts

end TranscendentalSyntax.SourceStellar
