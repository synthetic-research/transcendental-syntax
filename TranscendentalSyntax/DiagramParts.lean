import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.PartialExecutionClasses

/-!
# Parts of a diagram: correct parts, and the parts of a gluing

Facts about the parts of a diagram, for any edge predicate and any gluing, that need more of the
library than `DiagramDecomposition` imports:
- **A part is correct** when the diagram is
  (`DiagramOver.PartPredicate.decompositionPart_correct`): a solution, moved to the part's
  vertices, solves the part's equations, which are some of the diagram's. This is
  `contractionPart_correct` for any part predicate.
- **The parts of a gluing, read back from the glued diagram**, through the gluing's numberings: a
  vertex of the glued diagram in part `i` is one of part `i` (`Gluing.localVertexOf`), an edge
  that is one of part `i` too (`Gluing.localEdgeOf`), and an edge that is a link is one of the
  links (`Gluing.linkOf`). The ends of an edge of a part, in the glued diagram, are its ends in
  the part (`Gluing.leftPort_embedEdge`, `Gluing.rightPort_embedEdge`).
- **Isomorphisms of glued diagrams, part by part.** An isomorphism under which two vertices are in
  one part exactly when their images are maps parts onto parts (`Gluing.isoParts`). When it and
  its inverse map edges of parts to edges of parts, it sends those of a part to those of the
  corresponding part (`Gluing.exists_embedEdge_of_parts`) and restricts to an isomorphism of
  corresponding parts (`Gluing.isoPart`); when they map links to links, it matches the links
  (`Gluing.isoLinks`).

These declarations were moved here from the staged-execution stack (PRs 590 to 595) by #58
record 7540818610: `decompositionPart_correct` from `StagedExecutionContraction`, and the
`Gluing` declarations from `StagedExecutionClasses`, whose injectivity under (Rig) applies them to
staged expansions. They use correctness (`DiagramOver.correct2022`, in `DiagramCorrectness`),
`ScopedTerm.subst_fromTerm_of_eq` (`PartialExecutionExpansion`) and `sigmaFin_ext`
(`PartialExecutionClasses`), which `DiagramDecomposition` does not import.

**Not claimed.** That a part is saturated when the diagram is; that an isomorphism of glued
diagrams keeps the partition into parts, which `Gluing.isoParts` assumes.

**`Classical.choice`.** `decompositionPart_correct` depends on it, through the parts
(`FiniteMultigraph.component`); the `Gluing` declarations do not. The module makes no choice of
its own.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Correct parts -/

namespace DiagramOver

variable {σ : Signature} {Ψ : Constellation σ} {S : Bool → Nat → Prop}

namespace PartPredicate

variable {δ : DiagramOver Ψ S} {S₀ : Bool → Nat → Prop} (B : δ.PartPredicate S₀)

/-- **A part is correct** when the diagram is: a solution, moved to the part's vertices,
solves the part's equations, which are some of the diagram's. As
`contractionPart_correct`, for any predicate. -/
theorem decompositionPart_correct (hc : δ.correct2022) (k : Fin B.partCount) :
    (B.decompositionPartOver k).correct2022 := by
  obtain ⟨θ, hθ⟩ := hc
  let κ : Fin δ.graph.vertexCount → Nat → ScopedTerm σ (Fin (B.partVertices k).length) :=
    fun _ y => .var (B.firstLocal k) y
  let θk : Fin (B.partVertices k).length → Nat → ScopedTerm σ (Fin (B.partVertices k).length) :=
    fun a x => ScopedTerm.substAcross κ (θ (B.partVertex k a) x)
  refine ⟨θk, fun f => ?_⟩
  have key : ∀ f' : Fin (B.partEdges k).length,
      ScopedTerm.subst θk (ScopedTerm.fromTerm ((B.partGraph k).source f')
        (Term.underlying (δ.diagram.presentation.map.edge (B.partEdgeAt k f')).left.value)) =
      ScopedTerm.subst θk (ScopedTerm.fromTerm ((B.partGraph k).target f')
        (Term.underlying (δ.diagram.presentation.map.edge (B.partEdgeAt k f')).right.value)) := by
    intro f'
    let e := B.partEdgeAt k f'
    let L := Term.underlying (δ.diagram.presentation.map.edge e).left.value
    let R := Term.underlying (δ.diagram.presentation.map.edge e).right.value
    exact ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        (B.partVertex_source k f'))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) R).trans
          (congrArg
            (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R)))
            (B.partVertex_target k f'))).symm)
  exact key f

end PartPredicate

end DiagramOver

/-! ## The parts of a gluing, read back from the glued diagram -/

namespace Gluing

variable {σ : Signature} {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} (G : Gluing Φ S₀ S)

/-- **The vertex of part `i` at a vertex of the glued diagram in part `i`.** -/
def localVertexOf (x : Fin G.graph.vertexCount) {i : Fin G.parts} (h : G.vertexPart x = i) :
    Fin (G.vertexCount i) :=
  ⟨(G.vertexNumbering.forward x).2.val,
    Nat.lt_of_lt_of_eq (G.vertexNumbering.forward x).2.isLt (congrArg G.vertexCount h)⟩

theorem embed_localVertexOf (x : Fin G.graph.vertexCount) {i : Fin G.parts}
    (h : G.vertexPart x = i) : G.embed i (G.localVertexOf x h) = x := by
  have hx : (⟨i, G.localVertexOf x h⟩ : G.Vertex) = G.vertexNumbering.forward x :=
    sigmaFin_ext (n := G.vertexCount) (a' := (G.vertexNumbering.forward x).2) h.symm rfl
  show G.vertexNumbering.backward ⟨i, G.localVertexOf x h⟩ = x
  rw [hx]
  exact G.vertexNumbering.leftInv x

/-- **The edge of part `i` at an edge of the glued diagram that is one.** -/
def localEdgeOf (e : Fin G.graph.edgeCount) {i : Fin G.parts} (h : ∃ f, e = G.embedEdge i f) :
    Fin (G.edgeCount i) :=
  ⟨Sum.elim (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val) (fun _ : Fin G.links => 0)
      (G.edgeNumbering.forward e), by
    obtain ⟨f, rfl⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (Sum.elim
      (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val) (fun _ : Fin G.links => 0))
      (G.edgeNumbering.rightInv (.inl ⟨i, f⟩)))) f.isLt⟩

theorem localEdgeOf_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i))
    (h : ∃ f', G.embedEdge i f = G.embedEdge i f') : G.localEdgeOf (G.embedEdge i f) h = f :=
  Fin.ext (congrArg (Sum.elim (fun x : Σ k : Fin G.parts, Fin (G.edgeCount k) => x.2.val)
    (fun _ : Fin G.links => 0)) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩)))

theorem embedEdge_localEdgeOf (e : Fin G.graph.edgeCount) {i : Fin G.parts}
    (h : ∃ f, e = G.embedEdge i f) : G.embedEdge i (G.localEdgeOf e h) = e := by
  obtain ⟨f, rfl⟩ := h
  exact congrArg (G.embedEdge i) (G.localEdgeOf_embedEdge i f _)

/-- **The link at an edge of the glued diagram that is one.** -/
def linkOf (e : Fin G.graph.edgeCount) (h : ∃ j, e = G.linkEdge j) : Fin G.links :=
  ⟨Sum.elim (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0) (fun j : Fin G.links => j.val)
      (G.edgeNumbering.forward e), by
    obtain ⟨j, rfl⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (Sum.elim
      (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0) (fun j : Fin G.links => j.val))
      (G.edgeNumbering.rightInv (.inr j)))) j.isLt⟩

theorem linkOf_linkEdge (j : Fin G.links) (h : ∃ j', G.linkEdge j = G.linkEdge j') :
    G.linkOf (G.linkEdge j) h = j :=
  Fin.ext (congrArg (Sum.elim (fun _ : Σ k : Fin G.parts, Fin (G.edgeCount k) => 0)
    (fun j : Fin G.links => j.val)) (G.edgeNumbering.rightInv (.inr j)))

theorem linkEdge_linkOf (e : Fin G.graph.edgeCount) (h : ∃ j, e = G.linkEdge j) :
    G.linkEdge (G.linkOf e h) = e := by
  obtain ⟨j, rfl⟩ := h
  exact congrArg G.linkEdge (G.linkOf_linkEdge j _)

/-- The source end of an edge of a part, in the glued diagram. -/
theorem leftPort_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.presentation.leftPort (G.embedEdge i f) =
      ⟨G.embed i ((G.part i).presentation.leftPort f).vertex,
        ((G.part i).presentation.leftPort f).position⟩ := by
  apply G.portOf_injective
  refine (G.portOf_leftPort _).trans (Eq.trans ?_ (G.portOf_embed i _ _).symm)
  exact (congrArg (fun E => G.edgeEnd E true) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩))).trans
    (G.edgeEnd_inl i f true)

/-- The target end of an edge of a part, in the glued diagram. -/
theorem rightPort_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.presentation.rightPort (G.embedEdge i f) =
      ⟨G.embed i ((G.part i).presentation.rightPort f).vertex,
        ((G.part i).presentation.rightPort f).position⟩ := by
  apply G.portOf_injective
  refine (G.portOf_rightPort _).trans (Eq.trans ?_ (G.portOf_embed i _ _).symm)
  exact (congrArg (fun E => G.edgeEnd E false) (G.edgeNumbering.rightInv (.inl ⟨i, f⟩))).trans
    (G.edgeEnd_inl i f false)

/-! ### An isomorphism of glued diagrams, part by part -/

section IsoPart

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))
  {i : Fin G₁.parts} {j : Fin G₂.parts}
  (hv : ∀ a, G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = j)
  (hv' : ∀ b, G₁.vertexPart (F.vertex.backward (G₂.embed j b)) = i)

/-- **The isomorphism on the vertices of a part that it sends onto a part.** -/
def isoPartVertices : IndexBijection (Fin (G₁.vertexCount i)) (Fin (G₂.vertexCount j)) where
  forward a := G₂.localVertexOf (F.vertex.forward (G₁.embed i a)) (hv a)
  backward b := G₁.localVertexOf (F.vertex.backward (G₂.embed j b)) (hv' b)
  leftInv a := by
    apply G₁.embed_injective i
    show G₁.embed i (G₁.localVertexOf (F.vertex.backward (G₂.embed j
      (G₂.localVertexOf (F.vertex.forward (G₁.embed i a)) (hv a)))) (hv' _)) = G₁.embed i a
    exact (G₁.embed_localVertexOf _ _).trans
      ((congrArg F.vertex.backward (G₂.embed_localVertexOf _ (hv a))).trans (F.vertex.leftInv _))
  rightInv b := by
    apply G₂.embed_injective j
    show G₂.embed j (G₂.localVertexOf (F.vertex.forward (G₁.embed i
      (G₁.localVertexOf (F.vertex.backward (G₂.embed j b)) (hv' b)))) (hv _)) = G₂.embed j b
    exact (G₂.embed_localVertexOf _ _).trans
      ((congrArg F.vertex.forward (G₁.embed_localVertexOf _ (hv' b))).trans (F.vertex.rightInv _))

variable (he : ∀ f, ∃ f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f')
  (he' : ∀ f', ∃ f, F.edge.backward (G₂.embedEdge j f') = G₁.embedEdge i f)

/-- **The isomorphism on the edges of a part whose edges it sends to those of a part.** -/
def isoPartEdges : IndexBijection (Fin (G₁.edgeCount i)) (Fin (G₂.edgeCount j)) where
  forward f := G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)
  backward f' := G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j f')) (he' f')
  leftInv f := by
    apply G₁.embedEdge_injective i
    show G₁.embedEdge i (G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j
      (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)))) (he' _)) = G₁.embedEdge i f
    exact (G₁.embedEdge_localEdgeOf _ _).trans
      ((congrArg F.edge.backward (G₂.embedEdge_localEdgeOf _ (he f))).trans (F.edge.leftInv _))
  rightInv f' := by
    apply G₂.embedEdge_injective j
    show G₂.embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i
      (G₁.localEdgeOf (F.edge.backward (G₂.embedEdge j f')) (he' f')))) (he _)) = G₂.embedEdge j f'
    exact (G₂.embedEdge_localEdgeOf _ _).trans
      ((congrArg F.edge.forward (G₁.embedEdge_localEdgeOf _ (he' f'))).trans (F.edge.rightInv _))

/-- **An isomorphism of glued diagrams restricts to an isomorphism of the parts** that it sends
onto each other, vertices and edges: it keeps the labels, and the ends of the part's edges. -/
def isoPart :
    DiagramOverIsomorphism (presentedDiagramOver (G₁.part i)) (presentedDiagramOver (G₂.part j)) where
  vertex := isoPartVertices F hv hv'
  edge := isoPartEdges F he he'
  starLabel a := (G₁.label_embed i a).symm.trans ((F.starLabel (G₁.embed i a)).trans
    ((congrArg G₂.homomorphism.vertex (G₂.embed_localVertexOf _ (hv a))).symm.trans
      (G₂.label_embed j _)))
  rayLink f := by
    have hE := G₂.embedEdge_localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f)
    have hl₂ := G₂.leftPort_embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f))
    have hr₂ := G₂.rightPort_embedEdge j (G₂.localEdgeOf (F.edge.forward (G₁.embedEdge i f)) (he f))
    rw [hE] at hl₂ hr₂
    have key : ∀ {p : RayPort (G₁.part i).presentation.graph}
        {q : RayPort (G₂.part j).presentation.graph},
        mapRayPort F.vertex (⟨G₁.embed i p.vertex, p.position⟩ : RayPort G₁.graph) =
          ⟨G₂.embed j q.vertex, q.position⟩ →
        mapRayPort (isoPartVertices F hv hv') p = q := fun {p} {q} h => by
      have hv0 := congrArg RayPort.vertex h
      have hp0 := congrArg RayPort.position h
      exact RayPort.ext (G₂.embed_injective j ((G₂.embed_localVertexOf _ (hv p.vertex)).trans hv0))
        hp0
    rcases F.rayLink (G₁.embedEdge i f) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl
        ⟨key ((congrArg (mapRayPort F.vertex) (G₁.leftPort_embedEdge i f).symm).trans (h1.trans hl₂)),
          key ((congrArg (mapRayPort F.vertex) (G₁.rightPort_embedEdge i f).symm).trans
            (h2.trans hr₂))⟩
    · exact Or.inr
        ⟨key ((congrArg (mapRayPort F.vertex) (G₁.leftPort_embedEdge i f).symm).trans (h1.trans hr₂)),
          key ((congrArg (mapRayPort F.vertex) (G₁.rightPort_embedEdge i f).symm).trans
            (h2.trans hl₂))⟩

/-- It sends each vertex of the part where the isomorphism does. -/
theorem embed_isoPart (a : Fin (G₁.vertexCount i)) :
    G₂.embed j ((isoPart F hv hv' he he').vertex.forward a) = F.vertex.forward (G₁.embed i a) :=
  G₂.embed_localVertexOf _ (hv a)

end IsoPart

/-! ### An isomorphism that maps parts to parts -/

section IsoParts

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))
  (hF : ∀ x y, G₂.vertexPart (F.vertex.forward x) = G₂.vertexPart (F.vertex.forward y) ↔
    G₁.vertexPart x = G₁.vertexPart y)

/-- **The parts correspond** along an isomorphism of glued diagrams under which two vertices
are in one part exactly when their images are. -/
def isoParts : IndexBijection (Fin G₁.parts) (Fin G₂.parts) where
  forward i := G₂.vertexPart (F.vertex.forward (G₁.firstVertex i))
  backward j := G₁.vertexPart (F.vertex.backward (G₂.firstVertex j))
  leftInv i :=
    ((hF (F.vertex.backward (G₂.firstVertex (G₂.vertexPart (F.vertex.forward (G₁.firstVertex i)))))
      (G₁.firstVertex i)).mp ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans
        (G₂.vertexPart_embed _ _))).trans (G₁.vertexPart_embed _ _)
  rightInv j :=
    ((hF (G₁.firstVertex (G₁.vertexPart (F.vertex.backward (G₂.firstVertex j))))
      (F.vertex.backward (G₂.firstVertex j))).mpr (G₁.vertexPart_embed _ _)).trans
      ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans (G₂.vertexPart_embed _ _))

/-- The isomorphism sends part `i` into its corresponding part. -/
theorem vertexPart_isoParts (i : Fin G₁.parts) (a : Fin (G₁.vertexCount i)) :
    G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = (isoParts F hF).forward i :=
  (hF (G₁.embed i a) (G₁.firstVertex i)).mpr
    ((G₁.vertexPart_embed i a).trans (G₁.vertexPart_embed i _).symm)

/-- And its inverse sends the corresponding part back into part `i`. -/
theorem vertexPart_isoParts_symm (i : Fin G₁.parts)
    (b : Fin (G₂.vertexCount ((isoParts F hF).forward i))) :
    G₁.vertexPart (F.vertex.backward (G₂.embed ((isoParts F hF).forward i) b)) = i :=
  ((hF (F.vertex.backward (G₂.embed ((isoParts F hF).forward i) b)) (G₁.firstVertex i)).mp
    ((congrArg G₂.vertexPart (F.vertex.rightInv _)).trans (G₂.vertexPart_embed _ _))).trans
    (G₁.vertexPart_embed i _)

end IsoParts

section IsoEdges

variable {G₁ G₂ : Gluing Φ S₀ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver G₁.glued) (presentedDiagramOver G₂.glued))

/-- **An isomorphism that sends edges of parts to edges of parts sends those of part `i` to
those of the part that it sends `i`'s vertices into**: an edge and its image have
corresponding ends. -/
theorem exists_embedEdge_of_parts
    (hE : ∀ i f, ∃ j f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f')
    {i : Fin G₁.parts} {j : Fin G₂.parts}
    (hv : ∀ a, G₂.vertexPart (F.vertex.forward (G₁.embed i a)) = j) (f : Fin (G₁.edgeCount i)) :
    ∃ f', F.edge.forward (G₁.embedEdge i f) = G₂.embedEdge j f' := by
  obtain ⟨j', f', hf⟩ := hE i f
  have hsrc : ∃ a, F.vertex.forward (G₁.embed i a) =
      G₂.graph.source (F.edge.forward (G₁.embedEdge i f)) := by
    rcases F.rayLink (G₁.embedEdge i f) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨_, (congrArg F.vertex.forward (G₁.source_embedEdge i f).symm).trans
        (congrArg RayPort.vertex h1)⟩
    · exact ⟨_, (congrArg F.vertex.forward (G₁.target_embedEdge i f).symm).trans
        (congrArg RayPort.vertex h2)⟩
  obtain ⟨a, ha⟩ := hsrc
  have hj : j' = j :=
    ((G₂.vertexPart_embed j' _).symm.trans (congrArg G₂.vertexPart
      ((G₂.source_embedEdge j' f').symm.trans
        ((congrArg G₂.graph.source hf).symm.trans ha.symm)))).trans (hv a)
  subst hj
  exact ⟨f', hf⟩

variable (hL : ∀ g, ∃ g', F.edge.forward (G₁.linkEdge g) = G₂.linkEdge g')
  (hL' : ∀ g', ∃ g, F.edge.backward (G₂.linkEdge g') = G₁.linkEdge g)

/-- **The links correspond** along an isomorphism of glued diagrams that sends links to
links. -/
def isoLinks : IndexBijection (Fin G₁.links) (Fin G₂.links) where
  forward g := G₂.linkOf (F.edge.forward (G₁.linkEdge g)) (hL g)
  backward g' := G₁.linkOf (F.edge.backward (G₂.linkEdge g')) (hL' g')
  leftInv g := by
    apply linkEdge_injective (G := G₁)
    show G₁.linkEdge (G₁.linkOf (F.edge.backward (G₂.linkEdge
      (G₂.linkOf (F.edge.forward (G₁.linkEdge g)) (hL g)))) (hL' _)) = G₁.linkEdge g
    exact (G₁.linkEdge_linkOf _ _).trans
      ((congrArg F.edge.backward (G₂.linkEdge_linkOf _ (hL g))).trans (F.edge.leftInv _))
  rightInv g' := by
    apply linkEdge_injective (G := G₂)
    show G₂.linkEdge (G₂.linkOf (F.edge.forward (G₁.linkEdge
      (G₁.linkOf (F.edge.backward (G₂.linkEdge g')) (hL' g')))) (hL _)) = G₂.linkEdge g'
    exact (G₂.linkEdge_linkOf _ _).trans
      ((congrArg F.edge.forward (G₁.linkEdge_linkOf _ (hL' g'))).trans (F.edge.rightInv _))

theorem linkEdge_isoLinks (g : Fin G₁.links) :
    G₂.linkEdge ((isoLinks F hL hL').forward g) = F.edge.forward (G₁.linkEdge g) :=
  G₂.linkEdge_linkOf _ (hL g)

end IsoEdges

end Gluing

end TranscendentalSyntax.SourceStellar
