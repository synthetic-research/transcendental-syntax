import TranscendentalSyntax.ExecutionSplitting
import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.StagedExecution

/-!
# Expanding a staged diagram

A diagram over the staged constellation `Ψ′ ⊎ Ex(Ψ)` (`StagedExecution`) expands into one over
the union `Ψ′ ⊎ Ψ`: each star of `Ex(Ψ)` is replaced by the representative of its class, and each
edge is attached at the corresponding free port (agent CMP's note on #58, record 7523996610,
§1.2, as corrected by records 7524947836 and 7525354140).
- **Expanding along blocks** (`BlockExpansion`). A block for a star (`StarBlock`) is a
  ray-injective diagram with a principal solution and a bijection of the star's positions with
  its free ports along which the renamed star is its output. A ray-injective diagram `Δ` with a
  block for each star of its constellation glues into a diagram with the blocks at `Δ`'s
  vertices and a link at each of `Δ`'s edges (`BlockExpansion.gluing`,
  `BlockExpansion.expanded`). The links are dual (`BlockExpansion.endSource_dual`, by
  `SourceDualDescent.dual_of_subst`); the expansion is ray-injective
  (`BlockExpansion.expanded_rayInjective`), correct when `Δ` is
  (`BlockExpansion.expanded_correct`), and saturated when `Δ` is and a free port of a block
  linkable in the new constellation comes from a linkable ray of its star
  (`BlockExpansion.expanded_saturated`).
- **The staged blocks** (`stagedBlock`): a star of `Ψ′` keeps the one-vertex diagram on it
  (`evenBlock`); a star of `Ex(Ψ)` gets the aligned representative of its class, moved into the
  union (`oddBlock`, `classMap`), attached through `execPort` and renamed by `execVariant`. The
  saturation condition holds under (L1) and (L2) (`stagedBlock_linkable`).
- **The staged expansion** (`stagedExpansion`) is ray-injective and correct with no hypothesis,
  and saturated under (L1) and (L2) (`stagedExpansion_saturated`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Helpers -/

/-- **The positions of two stars with as many rays**, matched by `Fin.cast`. -/
def IndexBijection.finCast {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- **Equal stars have equal rays at matched positions.** -/
theorem RawStar.ray_cast {s t : RawStar σ} (h : s = t) (k : Fin s.1) :
    t.2 (Fin.cast (congrArg Sigma.fst h) k) = s.2 k := by
  subst h
  rfl

/-- **A relabelled diagram has the same ray at each free port**
(`PresentedDiagram.relabel`): relabelling keeps the stars, the rays and their
positions. -/
theorem PresentedDiagram.relabelMap_freeRayTerm {R R' : RawConstellation σ}
    {S : Bool → Nat → Prop} (δ : PresentedDiagram R S) (g : Nat → Nat)
    (hg : ∀ v, R' (g (δ.presentation.map.vertex v)) = R (δ.presentation.map.vertex v))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (hp' : FreePort (presentedDiagramOver (δ.relabelMap g hg).diagram) p) :
    (presentedDiagramOver (δ.relabelMap g hg).diagram).freeRayTerm ⟨p, hp'⟩ =
      (presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩ :=
  (δ.relabelMap g hg).freeRayTerm p hp hp' fun r hr => ⟨r.relabel (hg p.vertex), hr, rfl⟩

/-- **The positions of a star are the free ports of the one-vertex diagram on it**
(`PresentedDiagram.single`). -/
def PresentedDiagram.singleFreePorts {R : RawConstellation σ} (S : Bool → Nat → Prop)
    (o : R.Occurrence) :
    IndexBijection (Fin (R.starAt o).1)
      {p // FreePort (presentedDiagramOver (PresentedDiagram.single S o)) p} where
  forward k := ⟨⟨⟨0, Nat.zero_lt_one⟩, k.val⟩,
    ((DiagramOver.single S o).portAvailable_iff _).mpr k.isLt, fun ⟨f, _⟩ => Fin.elim0 f⟩
  backward p := ⟨p.val.position,
    ((DiagramOver.single S o).portAvailable_iff p.val).mp p.property.1⟩
  leftInv _ := rfl
  rightInv p := by
    obtain ⟨⟨v, k⟩, hp⟩ := p
    have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have := v.isLt
      change v.val < 1 at this
      change v.val = 0
      omega)
    subst hv
    rfl

/-! ## Blocks for stars -/

section Blocks

variable {Φ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A block for a star `s`** over `Φ`: a ray-injective diagram over `Φ` for `S`, a
principal solution of its equations, and a bijection of the positions of `s` with the
diagram's free ports along which `s`, renamed by one permutation, is the diagram's
output. A star of an execution has one, its class's aligned diagram (`execPort`,
`execVariant`), and so has any star, the one-vertex diagram on it. -/
structure StarBlock (Φ : RawConstellation σ) (S : Bool → Nat → Prop) (s : RawStar σ) where
  /-- The block's diagram. -/
  diagram : PresentedDiagram Φ S
  /-- It is ray-injective. -/
  rayInjective : DiagramRayInjective (presentedDiagramOver diagram)
  /-- A principal solution of its equations. -/
  solution : (presentedDiagramOver diagram).PrincipalProblemSolution
  /-- The positions of `s` are the block's free ports. -/
  port : IndexBijection (Fin s.1) {p // FreePort (presentedDiagramOver diagram) p}
  /-- The renaming of the variables of `s`. -/
  permutation : VariablePermutation
  /-- Renamed, each ray of `s` is the block's output at the corresponding free port. -/
  value : ∀ k, Term.rename permutation.forward (s.2 k) =
    (solution.actualisation (port.forward k)).toSource (ScopeCode.forFin _)

/-- **An output of a block is its free ray with the principal solution's terms
substituted.** -/
theorem StarBlock.actualisation_toSource {s : RawStar σ} (b : StarBlock Φ S s)
    (q : {p // FreePort (presentedDiagramOver b.diagram) p}) :
    (b.solution.actualisation q).toSource (ScopeCode.forFin _) =
      Term.subst (fun x => (b.solution.substitution q.val.vertex x).toSource
        (ScopeCode.forFin _)) ((presentedDiagramOver b.diagram).freeRay q).value :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

/-- Those terms are plain. -/
theorem StarBlock.substitution_plain {s : RawStar σ} (b : StarBlock Φ S s)
    (v : Fin b.diagram.presentation.graph.vertexCount) (x : Nat) :
    PlainTerm ((b.solution.substitution v x).toSource
      (ScopeCode.forFin b.diagram.presentation.graph.vertexCount)) :=
  PlainScopedTerm.toSource _ (b.solution.plain_substitution v x)

end Blocks

/-! ## Expanding a diagram along blocks -/

namespace BlockExpansion

variable {R Φ : RawConstellation σ} {S : Bool → Nat → Prop}
  (block : ∀ o : R.Occurrence, StarBlock Φ S (R.starAt o)) (δ : PresentedDiagram R S)

/-- The occurrence at a vertex. -/
abbrev occ (v : Fin δ.presentation.graph.vertexCount) : R.Occurrence :=
  RawConstellation.PresentationEquiv.vertexOccurrence δ.presentation.map v

/-- The block at a vertex. -/
abbrev atVertex (v : Fin δ.presentation.graph.vertexCount) :
    StarBlock Φ S (R.starAt (occ δ v)) :=
  block (occ δ v)

/-- The number of vertices of the block at a vertex. -/
abbrev partSize (v : Fin δ.presentation.graph.vertexCount) : Nat :=
  (presentedDiagramOver (atVertex block δ v).diagram).graph.vertexCount

/-- The vertex of an end of an edge: its source end (`true`) or its target end
(`false`). -/
abbrev endVertex (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source g) (δ.presentation.graph.target g)

/-- The ray at an end of an edge, at the end's vertex. -/
def endRay (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → IndexedRay R (δ.presentation.map.vertex (endVertex δ g b))
  | true => (δ.presentation.map.edge g).left.castOcc (δ.presentation.map.preservesSource g)
  | false => (δ.presentation.map.edge g).right.castOcc (δ.presentation.map.preservesTarget g)

/-- The free port of the block at an end of an edge. -/
def endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    {p // FreePort (presentedDiagramOver (atVertex block δ (endVertex δ g b)).diagram) p} :=
  (atVertex block δ (endVertex δ g b)).port.forward (endRay δ g b).position

/-- The ray of the block's diagram at that free port. -/
noncomputable def endSource (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    IndexedRay Φ ((atVertex block δ (endVertex δ g b)).diagram.presentation.map.vertex
      (endPort block δ g b).val.vertex) :=
  (presentedDiagramOver (atVertex block δ (endVertex δ g b)).diagram).freeRay (endPort block δ g b)

/-- An edge's ray at its end, renamed by the block's permutation, is the block's source
ray there with the principal solution's terms substituted. -/
theorem endRay_value (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Term.rename (atVertex block δ (endVertex δ g b)).permutation.forward (endRay δ g b).value =
      Term.subst (fun x => ((atVertex block δ (endVertex δ g b)).solution.substitution
          (endPort block δ g b).val.vertex x).toSource (ScopeCode.forFin _))
        (endSource block δ g b).value := by
  rw [(endRay δ g b).value_eq]
  exact ((atVertex block δ _).value _).trans ((atVertex block δ _).actualisation_toSource _)

/-- **The source rays at the two ends of an edge are dual** (the note's (F1)): the edge's
rays are renamed plain instances of them, and duality descends from instances
(`SourceDualDescent.dual_of_subst`). -/
theorem endSource_dual (g : Fin δ.presentation.graph.edgeCount) :
    Dual S (endSource block δ g true).value (endSource block δ g false).value := by
  have h := dual_rename _ _ _ (atVertex block δ (endVertex δ g true)).permutation
    (atVertex block δ (endVertex δ g false)).permutation (δ.presentation.map.edge g).dual
  change Dual _ (Term.rename _ (endRay δ g true).value)
    (Term.rename _ (endRay δ g false).value) at h
  rw [endRay_value, endRay_value] at h
  exact SourceDualDescent.dual_of_subst _ _ _ _ _
    (HasSelectedColour.of_subst_plain ((atVertex block δ _).substitution_plain _) h.1)
    (HasSelectedColour.of_subst_plain ((atVertex block δ _).substitution_plain _) h.2.1) h

/-- The link at an edge: the two source rays. -/
noncomputable def link (g : Fin δ.presentation.graph.edgeCount) : DependencyEdge Φ S where
  source := _
  target := _
  left := endSource block δ g true
  right := endSource block δ g false
  dual := endSource_dual block δ g

/-- **The expansion's gluing data**: the blocks at `Δ`'s vertices, and a link for each of
`Δ`'s edges. -/
noncomputable def gluingData : GluingData Φ S S where
  mono := fun _ _ h => h
  parts := δ.presentation.graph.vertexCount
  part := fun v => (atVertex block δ v).diagram
  links := δ.presentation.graph.edgeCount
  linkSource := δ.presentation.graph.source
  linkTarget := δ.presentation.graph.target
  sourceVertex := fun g => (endPort block δ g true).val.vertex
  targetVertex := fun g => (endPort block δ g false).val.vertex
  link := link block δ
  link_source := fun _ => rfl
  link_target := fun _ => rfl

theorem endSource_index (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    (endSource block δ g b).index.val = (endPort block δ g b).val.position :=
  DiagramOver.freeRay_index _ _

theorem endRay_index (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (endRay δ g b).index.val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position
  | true => rfl
  | false => rfl

/-- **The ends of the link at an edge are the free ports of the blocks at the edge's
ends.** -/
theorem linkEnd_eq (g : Fin δ.presentation.graph.edgeCount) :
    (b : Bool) → (gluingData block δ).linkEnd g b =
      (⟨endVertex δ g b, (endPort block δ g b).val.vertex⟩, (endPort block δ g b).val.position)
  | true => by
      change (_, (endSource block δ g true).index.val) = _
      rw [endSource_index]
      rfl
  | false => by
      change (_, (endSource block δ g false).index.val) = _
      rw [endSource_index]
      rfl

/-- **No block edge uses an end of a link**: the ends are free ports. -/
theorem ends_free (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ¬ (gluingData block δ).PartPortUsed ((gluingData block δ).linkEnd g b).1.1
      ((gluingData block δ).linkEnd g b).1.2 ((gluingData block δ).linkEnd g b).2 := by
  rw [linkEnd_eq]
  rintro ⟨f, hf⟩
  exact (endPort block δ g b).property.2 ⟨f, hf⟩

open Classical in
/-- The position, in the star at a vertex, of a free port of its block, and `0` at any
other port. -/
noncomputable def portPosition (v : Fin δ.presentation.graph.vertexCount)
    (q : RayPort (atVertex block δ v).diagram.presentation.graph) : Nat :=
  if h : FreePort (presentedDiagramOver (atVertex block δ v).diagram) q then
    ((atVertex block δ v).port.backward ⟨q, h⟩).val
  else 0

theorem portPosition_endPort (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    portPosition block δ (endVertex δ g b) (endPort block δ g b).val =
      (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position := by
  unfold portPosition
  rw [dite_eq_left (endPort block δ g b).property]
  exact (congrArg Fin.val ((atVertex block δ (endVertex δ g b)).port.leftInv _)).trans
    (endRay_index δ g b)

/-- The port of `Δ` an end of a link comes from. -/
noncomputable def endOrigin (e : (gluingData block δ).Vertex × Nat) :
    Fin δ.presentation.graph.vertexCount × Nat :=
  (e.1.1, portPosition block δ e.1.1 ⟨e.1.2, e.2⟩)

theorem endOrigin_linkEnd (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    endOrigin block δ ((gluingData block δ).linkEnd g b) =
      (endVertex δ g b,
        (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) := by
  rw [linkEnd_eq]
  exact Prod.ext rfl (portPosition_endPort block δ g b)

/-- **No two ends of links are at one port**, as `Δ` is ray-injective. -/
theorem ends_distinct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (g' : Fin δ.presentation.graph.edgeCount) (b' : Bool)
    (h : (gluingData block δ).linkEnd g b = (gluingData block δ).linkEnd g' b') :
    g = g' ∧ b = b' := by
  have h' := congrArg (endOrigin block δ) h
  rw [endOrigin_linkEnd, endOrigin_linkEnd] at h'
  have hport : ∀ (e : Fin δ.presentation.graph.edgeCount) (c : Bool),
      cond c (δ.presentation.leftPort e) (δ.presentation.rightPort e) =
        ⟨endVertex δ e c,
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
noncomputable def gluing (hi : DiagramRayInjective (presentedDiagramOver δ)) : Gluing Φ S S where
  toGluingData := gluingData block δ
  skeleton_connected := δ.connected
  ends_free := ends_free block δ
  ends_distinct := ends_distinct block δ hi

/-- **The expanded diagram**, presented on `Φ`. -/
noncomputable def expanded (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    PresentedDiagram Φ S :=
  (gluing block δ hi).glued

/-- **It is ray-injective**, as the blocks are. -/
theorem expanded_rayInjective (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    DiagramRayInjective (presentedDiagramOver (expanded block δ hi)) :=
  (gluing block δ hi).rayInjective rfl fun v => (atVertex block δ v).rayInjective

/-! ### Correctness -/

/-- A substitution on `Δ`'s vertices, read at a block through its permutation, and moved
to another scope by `κ`. -/
noncomputable def partLift {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (v : Fin δ.presentation.graph.vertexCount) :
    Fin (partSize block δ v) → Nat → ScopedTerm σ W :=
  fun b y => ScopedTerm.substAcross κ (τ v
    ((atVertex block δ v).permutation.backward
      ((ScopeCode.forFin (partSize block δ v)).encode b y)))

/-- At an end of an edge, `Δ`'s equation side, moved by `κ`, is the block's output side
with `partLift` substituted. -/
theorem endEquation_side {W : Type}
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ W)
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    ScopedTerm.substAcross κ (ScopedTerm.subst τ (ScopedTerm.fromTerm (endVertex δ g b)
        (Term.underlying (endRay δ g b).value))) =
      ScopedTerm.substAcross (partLift block δ τ κ (endVertex δ g b))
        (ScopedTerm.subst (atVertex block δ (endVertex δ g b)).solution.substitution
          (ScopedTerm.fromTerm (endPort block δ g b).val.vertex
            (Term.underlying (endSource block δ g b).value))) := by
  let P := atVertex block δ (endVertex δ g b)
  let ρ := P.permutation
  let c := ScopeCode.forFin (partSize block δ (endVertex δ g b))
  let a := (endPort block δ g b).val.vertex
  have hray : (endRay δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm a (endSource block δ g b).value)).toSource c) := by
    rw [← Term.rename_backward_forward ρ (endRay δ g b).value, endRay_value,
      SourceDualDescent.toSource_subst_fromTerm]
  have hund : Term.underlying (endRay δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm a (Term.underlying (endSource block δ g b).value))).toSource c) := by
    rw [hray, Term.underlying_rename, ScopedTerm.toSource_underlying,
      ScopedTerm.underlying_subst_plain _ P.solution.plain_substitution,
      ScopedTerm.fromTerm_underlying]
  rw [hund, ScopedTerm.subst_fromTerm_rename_toSource, ScopedTerm.substAcross_substAcross]
  rfl

/-- **The blocks' principal solutions, followed by a substitution `τ` on `Δ`'s vertices**
read through the blocks' permutations and moved to the expansion's scope by `κ`: at a
vertex of a block, the block's principal solution, then `τ`. -/
noncomputable def liftSolution (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount)) :
    Fin (expanded block δ hi).presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount) :=
  fun w x => ScopedTerm.substAcross
    (partLift block δ τ κ ((gluing block δ hi).vertexNumbering.forward w).1)
    ((atVertex block δ ((gluing block δ hi).vertexNumbering.forward w).1).solution.substitution
      ((gluing block δ hi).vertexNumbering.forward w).2 x)

/-- At a vertex of a block, it is the block's principal solution followed by
`partLift`. -/
theorem liftSolution_embed (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount))
    (v : Fin δ.presentation.graph.vertexCount) (a : Fin (partSize block δ v)) (x : Nat) :
    liftSolution block δ hi τ κ ((gluing block δ hi).embed v a) x =
      ScopedTerm.substAcross (partLift block δ τ κ v)
        ((atVertex block δ v).solution.substitution a x) := by
  show ScopedTerm.substAcross
      (partLift block δ τ κ ((gluing block δ hi).vertexNumbering.forward
        ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).1)
      ((atVertex block δ ((gluing block δ hi).vertexNumbering.forward
        ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).1).solution.substitution
        ((gluing block δ hi).vertexNumbering.forward
          ((gluing block δ hi).vertexNumbering.backward ⟨v, a⟩)).2 x) = _
  rw [(gluing block δ hi).vertexNumbering.rightInv]

/-- **It solves the expansion** when `τ` solves `Δ`, whatever `κ` is. -/
theorem liftSolution_solves (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hτ : ∀ g, ScopedEquation.Satisfied τ ((presentedDiagramOver δ).underlyingEquation g))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expanded block δ hi).presentation.graph.vertexCount)) :
    ∀ e, ScopedEquation.Satisfied (liftSolution block δ hi τ κ)
      ((presentedDiagramOver (expanded block δ hi)).underlyingEquation e) := by
  let G := gluing block δ hi
  let θ := fun v : Fin δ.presentation.graph.vertexCount =>
    (atVertex block δ v).solution.substitution
  have hΘ := liftSolution_embed block δ hi τ κ
  refine (G.satisfied_iff rfl _).mpr ⟨fun v f => ?_, fun g => ?_⟩
  · have hfun : (fun a x => liftSolution block δ hi τ κ (G.embed v a) x) =
        fun a x => ScopedTerm.substAcross (partLift block δ τ κ v) (θ v a x) := by
      funext a x
      exact hΘ v a x
    rw [hfun]
    exact (ScopedTerm.substAcross_comp (θ v) (partLift block δ τ κ v) _).symm.trans
      ((congrArg (ScopedTerm.substAcross (partLift block δ τ κ v))
        ((atVertex block δ v).solution.solves f)).trans
        (ScopedTerm.substAcross_comp (θ v) (partLift block δ τ κ v) _))
  · rw [G.underlyingEquation_linkEdge rfl g]
    change ScopedTerm.subst (liftSolution block δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort block δ g true).val.vertex)
          (Term.underlying (endSource block δ g true).value)) =
      ScopedTerm.subst (liftSolution block δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort block δ g false).val.vertex)
          (Term.underlying (endSource block δ g false).value))
    exact (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).trans
      ((endEquation_side block δ τ κ g true).symm.trans
        ((congrArg (ScopedTerm.substAcross κ) (hτ g)).trans
          ((endEquation_side block δ τ κ g false).trans
            (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).symm)))

/-- **If `Δ` is correct, so is its expansion** (the note's (F2)): the blocks' principal
solutions, followed by `Δ`'s solution read through the blocks' permutations, solve the
expansion's equations (`liftSolution_solves`). -/
theorem expanded_correct (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022) :
    (presentedDiagramOver (expanded block δ hi)).correct2022 := by
  obtain ⟨τ, hτ⟩ := hc
  have hN : 0 < (gluing block δ hi).graph.vertexCount :=
    ((gluing block δ hi).graph_connected (gluing block δ hi).skeleton_connected).1
  exact ⟨liftSolution block δ hi τ (fun _ y => .var ⟨0, hN⟩ y),
    liftSolution_solves block δ hi τ hτ _⟩

/-! ### Saturation -/

/-- **The end of a link at a port of `Δ` is the corresponding free port of the block
there.** -/
theorem linkEnd_of_port (v : Fin δ.presentation.graph.vertexCount)
    (k : Fin (R.starAt (occ δ v)).1) (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (h : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) = ⟨v, k.val⟩) :
    (gluingData block δ).linkEnd g b =
      (⟨v, ((atVertex block δ v).port.forward k).val.vertex⟩,
        ((atVertex block δ v).port.forward k).val.position) := by
  rw [linkEnd_eq]
  have hv : endVertex δ g b = v := by
    have := congrArg RayPort.vertex h
    cases b <;> exact this
  have hk : (endRay δ g b).position.val = k.val :=
    (endRay_index δ g b).trans (congrArg RayPort.position h)
  have gen : ∀ (w : Fin δ.presentation.graph.vertexCount) (k' : Fin (R.starAt (occ δ w)).1),
      w = v → k'.val = k.val →
      ((⟨w, ((atVertex block δ w).port.forward k').val.vertex⟩,
          ((atVertex block δ w).port.forward k').val.position) :
        (gluingData block δ).Vertex × Nat) =
        (⟨v, ((atVertex block δ v).port.forward k).val.vertex⟩,
          ((atVertex block δ v).port.forward k).val.position) := by
    rintro w k' rfl hk'
    rw [Fin.ext hk']
  exact gen _ (endRay δ g b).position hv hk

/-- **A free port of a block that no link uses comes from a port of `Δ` that no edge
uses.** -/
theorem port_free_of_noLink (v : Fin δ.presentation.graph.vertexCount)
    (q : {p // FreePort (presentedDiagramOver (atVertex block δ v).diagram) p})
    (hnolink : ∀ g b, (gluingData block δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position)) :
    ¬ PortIncident (presentedDiagramOver δ) ⟨v, ((atVertex block δ v).port.backward q).val⟩ := by
  rintro ⟨g, hg⟩
  have hq : (atVertex block δ v).port.forward ((atVertex block δ v).port.backward q) = q :=
    (atVertex block δ v).port.rightInv q
  rcases hg with hg | hg
  · apply hnolink g true
    rw [linkEnd_of_port block δ v _ g true hg, hq]
  · apply hnolink g false
    rw [linkEnd_of_port block δ v _ g false hg, hq]

/-- **If `Δ` is saturated, so is its expansion**, when a free port of a block that is
linkable in `Φ` comes from a ray of its star that is linkable in `R` (`hlink`): a linkable
free port of the expansion is a free port of its block that no link uses
(`Gluing.freePort_embed_iff`), so it would give a linkable port of `Δ` that no edge uses
(`rayInjectiveSaturated_iff_not_linkable`). -/
theorem expanded_saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (hlink : ∀ (o : R.Occurrence)
      (q : {p // FreePort (presentedDiagramOver (block o).diagram) p}),
      Φ.RayLinkableAt S ((block o).diagram.presentation.map.vertex q.val.vertex) q.val.position →
        R.RayLinkableAt S o.val ((block o).port.backward q).val) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (expanded block δ hi)),
      expanded_rayInjective block δ hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨w, pos⟩ hninc hl
  obtain ⟨v, a, rfl⟩ := (gluing block δ hi).vertex_cases w
  have hfree : FreePort ((gluing block δ hi).diagramOver rfl)
      ⟨(gluing block δ hi).embed v a, pos⟩ := ⟨hl.portAvailable, hninc⟩
  obtain ⟨hpart, hnolink⟩ := ((gluing block δ hi).freePort_embed_iff rfl v a pos).mp hfree
  have hl' : Φ.RayLinkableAt S ((atVertex block δ v).diagram.presentation.map.vertex a) pos := by
    have h := (PresentedDiagram.linkable_iff (expanded block δ hi) _).mp hl
    rwa [show (expanded block δ hi).presentation.map.vertex ((gluing block δ hi).embed v a) =
      (atVertex block δ v).diagram.presentation.map.vertex a from
        (gluing block δ hi).label_embed v a] at h
  exact (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat _
    (port_free_of_noLink block δ v ⟨⟨a, pos⟩, hpart⟩ hnolink)
    ((PresentedDiagram.linkable_iff δ _).mpr (hlink (occ δ v) ⟨⟨a, pos⟩, hpart⟩ hl'))

end BlockExpansion

/-! ## The blocks of the staged constellation -/

section StagedBlocks

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- At an even index, the union `Ψ′ ⊎ Ψ` and the staged constellation `Ψ′ ⊎ Ex(Ψ)` both have
the star of `Ψ′`. -/
theorem union_eq_staged_of_even {k : Nat} (h : k % 2 = 0) :
    Ψ'.disjointUnion Ψ k = Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S) k :=
  (RawConstellation.disjointUnion_of_even Ψ' Ψ h).trans
    (RawConstellation.disjointUnion_of_even Ψ' _ h).symm

/-- The union's occurrence at an even occurrence of the staged constellation: the same
index. -/
def unionOcc (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 0) : (Ψ'.disjointUnion Ψ).Occurrence :=
  ⟨o.val, (congrArg Option.isSome (union_eq_staged_of_even hMGU h)).trans o.property⟩

theorem unionOcc_starAt (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 0) :
    (Ψ'.disjointUnion Ψ).starAt (unionOcc hMGU o h) =
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o :=
  Option.get_of_eq_some _
    ((union_eq_staged_of_even hMGU h).trans (Option.some_get o.property).symm)

/-- The occurrence of `Ex(Ψ)` at an odd occurrence of the staged constellation: half the
index. -/
def execOcc (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 1) : (rayInjectiveExecutionRaw hMGU Ψ S).Occurrence :=
  ⟨o.val / 2,
    (congrArg Option.isSome (RawConstellation.disjointUnion_of_odd Ψ' _ h)).symm.trans o.property⟩

theorem execOcc_starAt (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 1) :
    (rayInjectiveExecutionRaw hMGU Ψ S).starAt (execOcc hMGU o h) =
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o :=
  Option.get_of_eq_some _
    ((RawConstellation.disjointUnion_of_odd Ψ' _ h).symm.trans (Option.some_get o.property).symm)

/-- **The block of a star of `Ψ′`**: the one-vertex diagram on the same star of the union,
with no equation to solve, its positions as free ports, and no renaming. -/
noncomputable def evenBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) where
  diagram := PresentedDiagram.single S (unionOcc hMGU o h)
  rayInjective := DiagramOver.single_rayInjective _
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl
  port := (IndexBijection.finCast (congrArg Sigma.fst (unionOcc_starAt hMGU o h)).symm).trans
    (PresentedDiagram.singleFreePorts S (unionOcc hMGU o h))
  permutation := VariablePermutation.identity
  value k := by
    let D := presentedDiagramOver (PresentedDiagram.single S (unionOcc hMGU o h))
    let q := (PresentedDiagram.singleFreePorts S (unionOcc hMGU o h)).forward
      (Fin.cast (congrArg Sigma.fst (unionOcc_starAt hMGU o h)).symm k)
    have hray : D.freeRayTerm q = ScopedTerm.fromTerm q.val.vertex
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o |>.2 k) :=
      DiagramOver.freeRayTerm_witness (δ := D)
        ⟨q.val, ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt o k).relabel
          (union_eq_staged_of_even hMGU h), rfl, q.property⟩
    show Term.rename id ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o |>.2 k) =
      ScopedTerm.toSource (ScopeCode.forFin _)
        ((DiagramOver.PrincipalProblemSolution.ofNoEdges D rfl).actualisation q)
    refine Eq.trans ?_ (congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation D rfl q).trans hray)).symm
    refine Eq.trans ?_ (ScopedTerm.toSource_fromTerm _ _ _).symm
    exact congrArg (fun f => Term.rename f _) (funext fun x => by
      show x = 1 * x + 0
      omega)

variable (Ψ') in
/-- **The representative of a class of `Ψ`, moved into the union** (M7's interface): the
class's aligned presentation (`RayInjectiveCorrectSaturatedDiagram.alignedDiagram`, one for
each class, chosen once by `RayInjectiveCorrectSaturatedDiagram.chosenPresentation`), with each
label `i` moved to `2i + 1`, where `Ψ′ ⊎ Ψ` has the same star. As a diagram it is
`(d.alignedDiagram hMGU).inr Ψ'` (`classMap_diagram`). -/
noncomputable def classMap (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (d.alignedDiagram hMGU).PortMap (Ψ'.disjointUnion Ψ) S :=
  (d.alignedDiagram hMGU).relabelMap (fun i => 2 * i + 1)
    fun _ => RawConstellation.disjointUnion_odd Ψ' Ψ _

theorem classMap_diagram (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (classMap hMGU Ψ' d).diagram = (d.alignedDiagram hMGU).inr Ψ' :=
  rfl

/-- Moving the representative keeps its equations. -/
theorem classMap_sameSolutions (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (classMap hMGU Ψ' d).SameSolutions :=
  fun _ _ => Iff.rfl

variable (Ψ') in
/-- The principal solution of the moved representative: the representative's. -/
noncomputable def classSolution (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (presentedDiagramOver (classMap hMGU Ψ' d).diagram).PrincipalProblemSolution :=
  (classMap hMGU Ψ' d).principalProblemSolution (classMap_sameSolutions hMGU d)
    (d.aligned hMGU).solution

/-- **The moved representative has the representative's output** at each free port. -/
theorem classSolution_actualisation (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S)
    (q : {p // FreePort (d.aligned hMGU).diagram p}) :
    (classSolution hMGU Ψ' d).actualisation ((classMap hMGU Ψ' d).freePortBijection.symm.forward q) =
      (d.aligned hMGU).output q :=
  congrArg (ScopedTerm.subst (d.aligned hMGU).solution.substitution)
    (PresentedDiagram.relabelMap_freeRayTerm _ _ _ q.val q.property _)

/-- **The block of a star of `Ex(Ψ)`** (M7's interface): the representative of its class,
moved into the union (`classMap`), with its principal solution, attached through the
identification of the star's positions with the representative's free ports (`execPort`), and
renamed by the variant of the star (`execVariant`). -/
noncomputable def oddBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) where
  diagram := (classMap hMGU Ψ' (execClass hMGU (execOcc hMGU o h))).diagram
  rayInjective := (classMap hMGU Ψ' _).rayInjective_iff.mpr
    ((execClass hMGU (execOcc hMGU o h)).aligned_rayInjective hMGU)
  solution := classSolution hMGU Ψ' (execClass hMGU (execOcc hMGU o h))
  port := (IndexBijection.finCast (congrArg Sigma.fst (execOcc_starAt hMGU o h)).symm).trans
    ((execPort hMGU (execOcc hMGU o h)).trans (classMap hMGU Ψ' _).freePortBijection.symm)
  permutation := (execVariant hMGU (execOcc hMGU o h)).permutation
  value k := by
    rw [← RawStar.ray_cast (execOcc_starAt hMGU o h).symm k, execPort_value]
    exact congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      (classSolution_actualisation hMGU _ _).symm

/-- **The block of a star of the staged constellation** (M6's and M7's interface): at an even
occurrence, a star of `Ψ′`, the one-vertex diagram on it (`evenBlock`); at an odd one, a star of
`Ex(Ψ)`, the representative of its class (`oddBlock`). It depends on the occurrence only. -/
noncomputable def stagedBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) :=
  if h : o.val % 2 = 0 then evenBlock hMGU o h else oddBlock hMGU o (by omega)

theorem stagedBlock_even
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0) :
    stagedBlock hMGU o = evenBlock hMGU o h := by
  unfold stagedBlock
  exact dite_eq_left h

theorem stagedBlock_odd
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1) :
    stagedBlock hMGU o = oddBlock hMGU o h := by
  unfold stagedBlock
  exact dite_eq_right (by omega)

/-! ### Linkable rays of the blocks -/

/-- **A ray of `Ψ′` linkable in the union is linkable in the staged constellation**, under
(L2): a partner in `Ψ′` stays; a partner in `Ψ` gives one in `Ex(Ψ)` when the ray has none in
`Ψ′`. -/
theorem rayLinkableAt_staged_of_even (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) {k pos : Nat}
    (hk : k % 2 = 0) (hl : (Ψ'.disjointUnion Ψ).RayLinkableAt S k pos) :
    (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S k pos := by
  obtain ⟨r, hr, k', s, hd⟩ := hl
  let r' : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) k :=
    r.relabel (union_eq_staged_of_even hMGU hk).symm
  rcases Nat.mod_two_eq_zero_or_one k' with hk' | hk'
  · exact ⟨r', hr, k', s.relabel (union_eq_staged_of_even hMGU hk').symm, hd⟩
  · let r0 : IndexedRay Ψ' (k / 2) := r.relabel (RawConstellation.disjointUnion_of_even Ψ' Ψ hk).symm
    by_cases hpart : ∃ (j : Nat) (t : IndexedRay Ψ' j), Dual S r0.value t.value
    · obtain ⟨j, t, ht⟩ := hpart
      exact ⟨r', hr, 2 * j, t.relabel (RawConstellation.disjointUnion_even Ψ' _ j), ht⟩
    · obtain ⟨j, e, he⟩ := hL2 r0 (fun t ht => hpart ⟨_, t, ht⟩)
        ⟨k' / 2, s.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ hk').symm, hd⟩
      exact ⟨r', hr, 2 * j + 1, e.relabel (RawConstellation.disjointUnion_odd Ψ' _ j), he⟩

/-- **The block of a star of `Ψ′` meets the saturation condition** of
`BlockExpansion.expanded_saturated`, under (L2). -/
theorem evenBlock_linkable (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0)
    (q : {p // FreePort (presentedDiagramOver (evenBlock hMGU o h).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((evenBlock hMGU o h).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((evenBlock hMGU o h).port.backward q).val :=
  rayLinkableAt_staged_of_even hMGU hL2 (k := o.val) (pos := q.val.position) h

/-- **The block of a star of `Ex(Ψ)` meets the saturation condition**, under (L1): a partner
in `Ψ` of the ray at a free port of the representative would extend its class, against
saturation; a partner in `Ψ′` gives, by (L1), a partner of the output there, which is the
star's ray, renamed (`execPort_value`, `dual_rename_iff`). -/
theorem oddBlock_linkable (hL1 : Ψ.ExposedLinkable Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1)
    (q : {p // FreePort (presentedDiagramOver (oddBlock hMGU o h).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((oddBlock hMGU o h).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((oddBlock hMGU o h).port.backward q).val := by
  rintro ⟨r, hr, k', s, hd⟩
  let oe := execOcc hMGU o h
  let d := execClass hMGU oe
  let P := d.aligned hMGU
  let q' : {p // FreePort P.diagram p} := (classMap hMGU Ψ' d).freePortBijection.forward q
  let r0 : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex q'.val.vertex) :=
    r.relabel (RawConstellation.disjointUnion_odd Ψ' Ψ _).symm
  rcases Nat.mod_two_eq_zero_or_one k' with hk' | hk'
  · let t : IndexedRay Ψ' (k' / 2) :=
      s.relabel (RawConstellation.disjointUnion_of_even Ψ' Ψ hk').symm
    obtain ⟨j, t', ht'⟩ := hL1 P q' r0 hr ⟨_, t, hd⟩
    let k0 := (execPort hMGU oe).backward q'
    have hout : (P.output q').toSource (ScopeCode.forFin _) =
        Term.rename (execVariant hMGU oe).permutation.forward
          (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0) := by
      rw [execPort_value, (execPort hMGU oe).rightInv]
    rw [hout] at ht'
    have hdual : Dual S (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0) t'.value := by
      have h' := (dual_rename_iff S (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0)
        t'.value (execVariant hMGU oe).permutation VariablePermutation.identity).mp
      rw [show Term.rename VariablePermutation.identity.forward t'.value = t'.value from
        Term.rename_id _] at h'
      exact h' ht'
    refine ⟨(Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt o
      ((oddBlock hMGU o h).port.backward q), rfl, 2 * j,
      t'.relabel (RawConstellation.disjointUnion_even Ψ' _ j), ?_⟩
    show Dual S (((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o).2
      (Fin.cast (congrArg Sigma.fst (execOcc_starAt hMGU o h)) k0)) t'.value
    rw [RawStar.ray_cast (execOcc_starAt hMGU o h) k0]
    exact hdual
  · exact absurd ((PresentedDiagram.linkable_iff (d.alignedDiagram hMGU) q'.val).mpr
      ⟨r0, hr, _, s.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ hk').symm, hd⟩)
      ((rayInjectiveSaturated_iff_freePort_not_linkable P.diagram
        (d.aligned_rayInjective hMGU)).mp (d.aligned_saturated hMGU) q'.val q'.property)

/-- **Every block meets the saturation condition** of `BlockExpansion.expanded_saturated`,
under (L1) and (L2). -/
theorem stagedBlock_linkable (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (q : {p // FreePort (presentedDiagramOver (stagedBlock hMGU o).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((stagedBlock hMGU o).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((stagedBlock hMGU o).port.backward q).val := by
  revert q
  rcases Nat.mod_two_eq_zero_or_one o.val with h | h
  · rw [stagedBlock_even hMGU o h]
    exact evenBlock_linkable hMGU hL2 o h
  · rw [stagedBlock_odd hMGU o h]
    exact oddBlock_linkable hMGU hL1 o h

end StagedBlocks

/-! ## The staged expansion -/

section StagedExpansion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- **The staged expansion** (M6's and M7's interface): a ray-injective diagram `Δ` over
`Ψ′ ⊎ Ex(Ψ)`, with each star of `Ex(Ψ)` replaced by the representative of its class and each
star of `Ψ′` kept (`stagedBlock`), and `Δ`'s edges attached at the corresponding free ports
(`BlockExpansion.gluing`). -/
noncomputable def stagedExpansion : PresentedDiagram (Ψ'.disjointUnion Ψ) S :=
  BlockExpansion.expanded (stagedBlock hMGU) δ hi

/-- **It is ray-injective**, with no hypothesis. -/
theorem stagedExpansion_rayInjective :
    DiagramRayInjective (presentedDiagramOver (stagedExpansion hMGU δ hi)) :=
  BlockExpansion.expanded_rayInjective _ δ hi

/-- **It is correct when `Δ` is**, with no hypothesis (the note's (F2)). -/
theorem stagedExpansion_correct (hc : (presentedDiagramOver δ).correct2022) :
    (presentedDiagramOver (stagedExpansion hMGU δ hi)).correct2022 :=
  BlockExpansion.expanded_correct _ δ hi hc

/-- **It is saturated when `Δ` is**, under (L1) and (L2) only. -/
theorem stagedExpansion_saturated (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)))
        S)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (stagedExpansion hMGU δ hi)),
      stagedExpansion_rayInjective hMGU δ hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :=
  BlockExpansion.expanded_saturated _ δ hi hsat (stagedBlock_linkable hMGU hL1 hL2)

end StagedExpansion

end TranscendentalSyntax.SourceStellar
