import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FreeRays
import TranscendentalSyntax.PrincipalUnification

/-!
# Gluing diagrams along free ports

Diagrams over one raw constellation, the **parts**, can be glued into one
diagram by **links** between free ports of theirs (`Gluing`); a link may also
join two ports of the same part. The parts are
diagrams for a selection `S₀`, and the links and the glued diagram are for a
larger selection `S`. The glued graph has the parts' vertices and edges, and one
edge per link (`GluingData.graph`, `GluingData.presentation`):
- its vertices are numbered by a list of pairs of a part and one of its vertices
  (`sigmaList`, `IndexBijection.ofComplete`), so each part embeds
  (`GluingData.embed`, `GluingData.embedEdge`, `Gluing.partEmbedding`);
- it is connected when the **skeleton**, with one vertex per part and one edge
  per link, is connected (`GluingData.graph_connected`), and its ray links are
  simple when every end of a link is a port of its part that no edge of the part
  uses and no two ends of links share a port (`Gluing.simple`, `Gluing.glued`);
- it is ray-injective when the parts are (`Gluing.rayInjective`);
- its equation at a part's edge is the part's, moved to the glued vertices
  (`Gluing.underlyingEquation_embedEdge`), and at a link it is the link's
  (`Gluing.underlyingEquation_linkEdge`), so a substitution solves the glued
  problem exactly when it solves each part's problem and each link's equation
  (`Gluing.satisfied_iff`);
- a port of it is free exactly when it is a free port of its part that no link
  uses (`Gluing.freePort_embed_iff`).

This is the graph side of the expansion step of the correspondence behind
partial execution, ES2022 Lemma 3.17 and thesis Lemma 64.9: a diagram over
`Ex_B(Φ)` expands into the `B`-diagrams of its stars, glued along its links (#135,
gate 5, core part 2). It is new implementation mathematics, not a source
definition. It targets the ray-injective reconstruction: no two link ends share a
port, and no part edge uses one, whereas ES2022 Def 2.16 literally allows several
edges at one port. The links are given here; lifting them from a diagram over
`Ex_B(Φ)`, and showing that an expansion is correct and saturated, are later
steps.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Larger selections -/

/-- A link for a selection is a link for any larger one. -/
def DependencyEdge.mono {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop}
    (h : ∀ p f, S₀ p f → S p f) (d : DependencyEdge Φ S₀) : DependencyEdge Φ S where
  source := d.source
  target := d.target
  left := d.left
  right := d.right
  dual := Dual.mono h d.dual

/-- The same diagram, for a larger selection. -/
def PresentedDiagram.mono {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop}
    (h : ∀ p f, S₀ p f → S p f) (δ : PresentedDiagram Φ S₀) : PresentedDiagram Φ S where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := δ.presentation.map.vertex
          vertexDefined := δ.presentation.map.vertexDefined
          edge := fun e => (δ.presentation.map.edge e).mono h
          preservesSource := δ.presentation.map.preservesSource
          preservesTarget := δ.presentation.map.preservesTarget } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

/-- Moving the scopes of a term and then substituting is substituting across
scopes. -/
theorem ScopedTerm.subst_mapScope_eq_substAcross {ι κ : Type}
    (θ : κ → Nat → ScopedTerm σ κ) (g : ι → κ) (t : ScopedTerm σ ι) :
    ScopedTerm.subst θ (ScopedTerm.mapScope g t) =
      ScopedTerm.substAcross (fun v x => θ (g v) x) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.mapScope g (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.substAcross (fun v x => θ (g v) x) (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- Two ray ports with the same vertex and ray position are equal. -/
theorem RayPort.ext {g : FiniteMultigraph} {p q : RayPort g} (hv : p.vertex = q.vertex)
    (hp : p.position = q.position) : p = q := by
  obtain ⟨pv, pp⟩ := p
  obtain ⟨qv, qp⟩ := q
  simp only at hv hp
  subst hv hp
  rfl

/-! ## Gluing data -/

/-- **Gluing data** over one raw constellation: diagrams for a selection `S₀`, the
parts, and links for a larger selection `S`, each from a vertex of one part to a
vertex of a part. -/
structure GluingData (Φ : RawConstellation σ) (S₀ S : Bool → Nat → Prop) where
  mono : ∀ p f, S₀ p f → S p f
  parts : Nat
  part : Fin parts → PresentedDiagram Φ S₀
  links : Nat
  linkSource : Fin links → Fin parts
  linkTarget : Fin links → Fin parts
  sourceVertex : (j : Fin links) → Fin (part (linkSource j)).presentation.graph.vertexCount
  targetVertex : (j : Fin links) → Fin (part (linkTarget j)).presentation.graph.vertexCount
  link : Fin links → DependencyEdge Φ S
  link_source : ∀ j,
    (link j).source = (part (linkSource j)).presentation.map.vertex (sourceVertex j)
  link_target : ∀ j,
    (link j).target = (part (linkTarget j)).presentation.map.vertex (targetVertex j)

namespace GluingData

variable {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} (G : GluingData Φ S₀ S)

/-- The number of vertices of a part. -/
abbrev vertexCount (i : Fin G.parts) : Nat := (G.part i).presentation.graph.vertexCount

/-- The number of edges of a part. -/
abbrev edgeCount (i : Fin G.parts) : Nat := (G.part i).presentation.graph.edgeCount

/-- A vertex of the glued diagram: a part and one of its vertices. -/
abbrev Vertex : Type := Σ i : Fin G.parts, Fin (G.vertexCount i)

/-- An edge of the glued diagram: an edge of a part, or a link. -/
abbrev Edge : Type := (Σ i : Fin G.parts, Fin (G.edgeCount i)) ⊕ Fin G.links

/-- The skeleton: one vertex per part, one edge per link. -/
def skeleton : FiniteMultigraph := ⟨G.parts, G.links, G.linkSource, G.linkTarget⟩

/-- The ends of a link, as a vertex of a part and a ray position: its source end
(`true`) and its target end (`false`). -/
def linkEnd (j : Fin G.links) : Bool → G.Vertex × Nat
  | true => (⟨G.linkSource j, G.sourceVertex j⟩, (G.link j).left.index.val)
  | false => (⟨G.linkTarget j, G.targetVertex j⟩, (G.link j).right.index.val)

/-- Some edge of part `i` has an end at the ray position `pos` of its vertex `a`. -/
def PartPortUsed (i : Fin G.parts) (a : Fin (G.vertexCount i)) (pos : Nat) : Prop :=
  ∃ f, (G.part i).presentation.leftPort f = ⟨a, pos⟩ ∨
    (G.part i).presentation.rightPort f = ⟨a, pos⟩

/-! ### The glued graph -/

/-- The vertices, part by part. -/
def vertexList : List G.Vertex := sigmaList G.vertexCount

/-- The edges: the parts' edges, part by part, then the links. -/
def edgeList : List G.Edge :=
  (sigmaList G.edgeCount).map Sum.inl ++ (List.finRange G.links).map Sum.inr

theorem edgeList_nodup : G.edgeList.Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map Sum.inl (fun _ _ h e => h (Sum.inl.inj e)) (sigmaList_nodup _)
  · exact List.Pairwise.map Sum.inr (fun _ _ h e => h (Sum.inr.inj e)) (List.nodup_finRange _)
  · intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    cases hab

theorem mem_edgeList (e : G.Edge) : e ∈ G.edgeList := by
  cases e with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, mem_sigmaList _ x, rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- The glued graph's vertices, numbered. -/
def vertexNumbering : IndexBijection (Fin G.vertexList.length) G.Vertex :=
  IndexBijection.ofComplete _ (sigmaList_nodup _) (mem_sigmaList _)

/-- The glued graph's edges, numbered. -/
def edgeNumbering : IndexBijection (Fin G.edgeList.length) G.Edge :=
  IndexBijection.ofComplete _ G.edgeList_nodup G.mem_edgeList

/-- The source of an edge. -/
def edgeSource : G.Edge → G.Vertex
  | .inl ⟨i, f⟩ => ⟨i, (G.part i).presentation.graph.source f⟩
  | .inr j => ⟨G.linkSource j, G.sourceVertex j⟩

/-- The target of an edge. -/
def edgeTarget : G.Edge → G.Vertex
  | .inl ⟨i, f⟩ => ⟨i, (G.part i).presentation.graph.target f⟩
  | .inr j => ⟨G.linkTarget j, G.targetVertex j⟩

/-- The star index of a vertex. -/
def vertexLabel : G.Vertex → Nat
  | ⟨i, a⟩ => (G.part i).presentation.map.vertex a

/-- The dependency edge of an edge: a part's, for the larger selection, or a
link. -/
def edgeLink : G.Edge → DependencyEdge Φ S
  | .inl ⟨i, f⟩ => ((G.part i).presentation.map.edge f).mono G.mono
  | .inr j => G.link j

theorem edgeLink_source (E : G.Edge) :
    (G.edgeLink E).source = G.vertexLabel (G.edgeSource E) := by
  rcases E with ⟨i, f⟩ | j
  · exact (G.part i).presentation.map.preservesSource f
  · exact G.link_source j

theorem edgeLink_target (E : G.Edge) :
    (G.edgeLink E).target = G.vertexLabel (G.edgeTarget E) := by
  rcases E with ⟨i, f⟩ | j
  · exact (G.part i).presentation.map.preservesTarget f
  · exact G.link_target j

/-- The glued graph. -/
def graph : FiniteMultigraph where
  vertexCount := G.vertexList.length
  edgeCount := G.edgeList.length
  source e := G.vertexNumbering.backward (G.edgeSource (G.edgeNumbering.forward e))
  target e := G.vertexNumbering.backward (G.edgeTarget (G.edgeNumbering.forward e))

/-- The glued graph homomorphism into the dependency graph. -/
def homomorphism : GraphHomomorphism Φ S G.graph where
  vertex v := G.vertexLabel (G.vertexNumbering.forward v)
  vertexDefined v := by
    show Occurs Φ (G.vertexLabel (G.vertexNumbering.forward v))
    generalize G.vertexNumbering.forward v = x
    obtain ⟨i, a⟩ := x
    exact (G.part i).presentation.map.vertexDefined a
  edge e := G.edgeLink (G.edgeNumbering.forward e)
  preservesSource e := by
    show (G.edgeLink (G.edgeNumbering.forward e)).source = G.vertexLabel
      (G.vertexNumbering.forward
        (G.vertexNumbering.backward (G.edgeSource (G.edgeNumbering.forward e))))
    rw [G.vertexNumbering.rightInv]
    exact G.edgeLink_source _
  preservesTarget e := by
    show (G.edgeLink (G.edgeNumbering.forward e)).target = G.vertexLabel
      (G.vertexNumbering.forward
        (G.vertexNumbering.backward (G.edgeTarget (G.edgeNumbering.forward e))))
    rw [G.vertexNumbering.rightInv]
    exact G.edgeLink_target _

/-- The glued presentation. -/
def presentation : DiagramPresentation Φ S := ⟨G.graph, G.homomorphism⟩

/-- Vertex `a` of part `i`, in the glued graph. -/
def embed (i : Fin G.parts) (a : Fin (G.vertexCount i)) : Fin G.graph.vertexCount :=
  G.vertexNumbering.backward ⟨i, a⟩

/-- Edge `f` of part `i`, in the glued graph. -/
def embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) : Fin G.graph.edgeCount :=
  G.edgeNumbering.backward (.inl ⟨i, f⟩)

/-- Link `j`, in the glued graph. -/
def linkEdge (j : Fin G.links) : Fin G.graph.edgeCount :=
  G.edgeNumbering.backward (.inr j)

theorem embed_injective (i : Fin G.parts) : Function.Injective (G.embed i) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (G.vertexNumbering.backward_injective h)).2

theorem embedEdge_injective (i : Fin G.parts) : Function.Injective (G.embedEdge i) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (G.edgeNumbering.backward_injective h))).2

/-- Every vertex of the glued graph is a vertex of a part. -/
theorem vertex_cases (v : Fin G.graph.vertexCount) : ∃ i a, v = G.embed i a :=
  ⟨(G.vertexNumbering.forward v).1, (G.vertexNumbering.forward v).2,
    (G.vertexNumbering.leftInv v).symm⟩

/-- Every edge of the glued graph is an edge of a part or a link. -/
theorem edge_cases (e : Fin G.graph.edgeCount) :
    (∃ i f, e = G.embedEdge i f) ∨ ∃ j, e = G.linkEdge j := by
  have h := (G.edgeNumbering.leftInv e).symm
  generalize G.edgeNumbering.forward e = x at h
  rcases x with ⟨i, f⟩ | j
  · exact Or.inl ⟨i, f, h⟩
  · exact Or.inr ⟨j, h⟩

theorem label_embed (i : Fin G.parts) (a : Fin (G.vertexCount i)) :
    G.homomorphism.vertex (G.embed i a) = (G.part i).presentation.map.vertex a := by
  show G.vertexLabel (G.vertexNumbering.forward (G.vertexNumbering.backward ⟨i, a⟩)) = _
  rw [G.vertexNumbering.rightInv]
  rfl

theorem source_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.graph.source (G.embedEdge i f) = G.embed i ((G.part i).presentation.graph.source f) := by
  show G.vertexNumbering.backward
    (G.edgeSource (G.edgeNumbering.forward (G.edgeNumbering.backward _))) = _
  rw [G.edgeNumbering.rightInv]
  rfl

theorem target_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.graph.target (G.embedEdge i f) = G.embed i ((G.part i).presentation.graph.target f) := by
  show G.vertexNumbering.backward
    (G.edgeTarget (G.edgeNumbering.forward (G.edgeNumbering.backward _))) = _
  rw [G.edgeNumbering.rightInv]
  rfl

theorem source_linkEdge (j : Fin G.links) :
    G.graph.source (G.linkEdge j) = G.embed (G.linkSource j) (G.sourceVertex j) := by
  show G.vertexNumbering.backward
    (G.edgeSource (G.edgeNumbering.forward (G.edgeNumbering.backward _))) = _
  rw [G.edgeNumbering.rightInv]
  rfl

theorem target_linkEdge (j : Fin G.links) :
    G.graph.target (G.linkEdge j) = G.embed (G.linkTarget j) (G.targetVertex j) := by
  show G.vertexNumbering.backward
    (G.edgeTarget (G.edgeNumbering.forward (G.edgeNumbering.backward _))) = _
  rw [G.edgeNumbering.rightInv]
  rfl

theorem edge_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    G.homomorphism.edge (G.embedEdge i f) = ((G.part i).presentation.map.edge f).mono G.mono := by
  show G.edgeLink (G.edgeNumbering.forward (G.edgeNumbering.backward _)) = _
  rw [G.edgeNumbering.rightInv]
  rfl

theorem edge_linkEdge (j : Fin G.links) : G.homomorphism.edge (G.linkEdge j) = G.link j := by
  show G.edgeLink (G.edgeNumbering.forward (G.edgeNumbering.backward _)) = _
  rw [G.edgeNumbering.rightInv]
  rfl

/-! ### Connectedness -/

private theorem walk_embed (i : Fin G.parts) {a b : Fin (G.vertexCount i)}
    (p : (G.part i).presentation.graph.Walk a b) : G.graph.Walk (G.embed i a) (G.embed i b) := by
  induction p with
  | refl a => exact .refl _
  | step f adj _ ih =>
      refine .step (G.embedEdge i f) ?_ ih
      rw [G.source_embedEdge, G.target_embedEdge]
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg (G.embed i) h1, congrArg (G.embed i) h2⟩
      · exact Or.inr ⟨congrArg (G.embed i) h1, congrArg (G.embed i) h2⟩

private theorem walk_skeleton {i i' : Fin G.skeleton.vertexCount} (p : G.skeleton.Walk i i') :
    ∀ (a : Fin (G.vertexCount i)) (b : Fin (G.vertexCount i')),
      G.graph.Walk (G.embed i a) (G.embed i' b) := by
  induction p with
  | refl i => exact fun a b => G.walk_embed i ((G.part i).connected.2 a b)
  | step j adj _ ih =>
      intro a b
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        refine (G.walk_embed _ ((G.part _).connected.2 a (G.sourceVertex j))).trans ?_
        refine .step (G.linkEdge j) (Or.inl ⟨(G.source_linkEdge j).symm,
          (G.target_linkEdge j).symm⟩) ?_
        exact ih (G.targetVertex j) b
      · subst h1 h2
        refine (G.walk_embed _ ((G.part _).connected.2 a (G.targetVertex j))).trans ?_
        refine .step (G.linkEdge j) (Or.inr ⟨(G.target_linkEdge j).symm,
          (G.source_linkEdge j).symm⟩) ?_
        exact ih (G.sourceVertex j) b

/-- **The glued graph is connected** when the skeleton is. -/
theorem graph_connected (hc : G.skeleton.Connected) : G.graph.Connected := by
  refine ⟨?_, fun u v => ?_⟩
  · have hm : 0 < G.parts := hc.1
    exact List.length_pos_of_mem
      (mem_sigmaList G.vertexCount ⟨⟨0, hm⟩, ⟨0, (G.part ⟨0, hm⟩).connected.1⟩⟩)
  · obtain ⟨i, a, rfl⟩ := G.vertex_cases u
    obtain ⟨i', b, rfl⟩ := G.vertex_cases v
    exact G.walk_skeleton (hc.2 i i') a b

/-! ### Ports -/

/-- A port of the glued graph, as a vertex of a part and a ray position. -/
def portOf (p : RayPort G.graph) : G.Vertex × Nat := (G.vertexNumbering.forward p.vertex, p.position)

theorem portOf_injective : Function.Injective G.portOf := by
  intro ⟨pv, pp⟩ ⟨qv, qp⟩ h
  simp only [portOf, Prod.mk.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  rw [G.vertexNumbering.forward_injective hv]

theorem portOf_embed (i : Fin G.parts) (a : Fin (G.vertexCount i)) (pos : Nat) :
    G.portOf ⟨G.embed i a, pos⟩ = (⟨i, a⟩, pos) := by
  show (G.vertexNumbering.forward (G.vertexNumbering.backward _), pos) = _
  rw [G.vertexNumbering.rightInv]

/-- The ends of an edge, as a vertex of a part and a ray position: its source end
(`true`) and its target end (`false`). -/
def edgeEnd (E : G.Edge) : Bool → G.Vertex × Nat
  | true => (G.edgeSource E, (G.edgeLink E).left.index.val)
  | false => (G.edgeTarget E, (G.edgeLink E).right.index.val)

theorem edgeEnd_inr (j : Fin G.links) (b : Bool) : G.edgeEnd (.inr j) b = G.linkEnd j b := by
  cases b <;> rfl

/-- An end of a part's edge is the corresponding port of the part. -/
theorem edgeEnd_inl (i : Fin G.parts) (f : Fin (G.edgeCount i)) (b : Bool) :
    G.edgeEnd (.inl ⟨i, f⟩) b =
      (⟨i, (cond b ((G.part i).presentation.leftPort f)
        ((G.part i).presentation.rightPort f)).vertex⟩,
        (cond b ((G.part i).presentation.leftPort f)
          ((G.part i).presentation.rightPort f)).position) := by
  cases b <;> rfl

theorem portOf_leftPort (e : Fin G.graph.edgeCount) :
    G.portOf (G.presentation.leftPort e) = G.edgeEnd (G.edgeNumbering.forward e) true := by
  show (G.vertexNumbering.forward (G.vertexNumbering.backward _), _) = _
  rw [G.vertexNumbering.rightInv]
  rfl

theorem portOf_rightPort (e : Fin G.graph.edgeCount) :
    G.portOf (G.presentation.rightPort e) = G.edgeEnd (G.edgeNumbering.forward e) false := by
  show (G.vertexNumbering.forward (G.vertexNumbering.backward _), _) = _
  rw [G.vertexNumbering.rightInv]
  rfl

/-- An end of a part's edge at a port means that the port is that end of the edge
in its part. -/
theorem port_of_edgeEnd {i' i : Fin G.parts} {f : Fin (G.edgeCount i')} {a : Fin (G.vertexCount i)}
    {pos : Nat} {b : Bool} (h : G.edgeEnd (.inl ⟨i', f⟩) b = (⟨i, a⟩, pos)) :
    ∃ hi : i' = i, hi ▸ cond b ((G.part i').presentation.leftPort f)
      ((G.part i').presentation.rightPort f) = (⟨a, pos⟩ : RayPort (G.part i).presentation.graph) := by
  rw [G.edgeEnd_inl] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hv, hpos⟩ := h
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj hv
  exact ⟨rfl, RayPort.ext (eq_of_heq hv) hpos⟩

/-- A port of the glued graph is an end of some edge exactly when, as a part's
port, it is used by an edge of the part or is an end of a link. -/
theorem incident_iff (i : Fin G.parts) (a : Fin (G.vertexCount i)) (pos : Nat) :
    (∃ e : Fin G.graph.edgeCount, G.presentation.leftPort e = ⟨G.embed i a, pos⟩ ∨
        G.presentation.rightPort e = ⟨G.embed i a, pos⟩) ↔
      G.PartPortUsed i a pos ∨ ∃ j b, G.linkEnd j b = (⟨i, a⟩, pos) := by
  have keyL : ∀ e : Fin G.graph.edgeCount, G.presentation.leftPort e = ⟨G.embed i a, pos⟩ ↔
      G.edgeEnd (G.edgeNumbering.forward e) true = (⟨i, a⟩, pos) := by
    intro e
    rw [← G.portOf_embed i a pos, ← G.portOf_leftPort]
    exact ⟨fun h => congrArg G.portOf h, fun h => G.portOf_injective h⟩
  have keyR : ∀ e : Fin G.graph.edgeCount, G.presentation.rightPort e = ⟨G.embed i a, pos⟩ ↔
      G.edgeEnd (G.edgeNumbering.forward e) false = (⟨i, a⟩, pos) := by
    intro e
    rw [← G.portOf_embed i a pos, ← G.portOf_rightPort]
    exact ⟨fun h => congrArg G.portOf h, fun h => G.portOf_injective h⟩
  have toEdge : ∀ (e : Fin G.graph.edgeCount) (b : Bool),
      G.edgeEnd (G.edgeNumbering.forward e) b = (⟨i, a⟩, pos) →
      G.presentation.leftPort e = ⟨G.embed i a, pos⟩ ∨
        G.presentation.rightPort e = ⟨G.embed i a, pos⟩ := by
    intro e b h
    cases b
    · exact Or.inr ((keyR e).mpr h)
    · exact Or.inl ((keyL e).mpr h)
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨b, hb⟩ : ∃ b, G.edgeEnd (G.edgeNumbering.forward e) b = (⟨i, a⟩, pos) := by
      rcases he with h | h
      · exact ⟨true, (keyL e).mp h⟩
      · exact ⟨false, (keyR e).mp h⟩
    generalize G.edgeNumbering.forward e = E at hb
    rcases E with ⟨i', f⟩ | j
    · obtain ⟨rfl, hport⟩ := G.port_of_edgeEnd hb
      refine Or.inl ⟨f, ?_⟩
      cases b
      · exact Or.inr hport
      · exact Or.inl hport
    · rw [G.edgeEnd_inr] at hb
      exact Or.inr ⟨j, b, hb⟩
  · rintro (⟨f, hf⟩ | ⟨j, b, hj⟩)
    · obtain ⟨b, hb⟩ : ∃ b, cond b ((G.part i).presentation.leftPort f)
          ((G.part i).presentation.rightPort f) = ⟨a, pos⟩ := by
        rcases hf with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      refine ⟨G.embedEdge i f, toEdge _ b ?_⟩
      show G.edgeEnd (G.edgeNumbering.forward (G.edgeNumbering.backward _)) b = _
      rw [G.edgeNumbering.rightInv, G.edgeEnd_inl, hb]
    · refine ⟨G.linkEdge j, toEdge _ b ?_⟩
      show G.edgeEnd (G.edgeNumbering.forward (G.edgeNumbering.backward _)) b = _
      rw [G.edgeNumbering.rightInv, G.edgeEnd_inr, hj]

end GluingData

/-! ## Valid gluing data -/

/-- **Valid gluing data**: the skeleton is connected, no edge of a part uses an end
of a link, and no two ends of links are at the same port. -/
structure Gluing (Φ : RawConstellation σ) (S₀ S : Bool → Nat → Prop)
    extends GluingData Φ S₀ S where
  skeleton_connected : toGluingData.skeleton.Connected
  ends_free : ∀ j b, ¬ toGluingData.PartPortUsed (toGluingData.linkEnd j b).1.1
    (toGluingData.linkEnd j b).1.2 (toGluingData.linkEnd j b).2
  ends_distinct : ∀ j b j' b', toGluingData.linkEnd j b = toGluingData.linkEnd j' b' →
    j = j' ∧ b = b'

namespace Gluing

variable {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop} (G : Gluing Φ S₀ S)

/-- Two edges with ends at one port are two edges of one part, or the same edge. -/
private theorem end_cases {E F : G.Edge} {b b' : Bool} (h : G.edgeEnd E b = G.edgeEnd F b') :
    (∃ i f f', E = .inl ⟨i, f⟩ ∧ F = .inl ⟨i, f'⟩) ∨ E = F := by
  rcases E with ⟨i, f⟩ | j <;> rcases F with ⟨i', f'⟩ | j'
  · rw [G.edgeEnd_inl, G.edgeEnd_inl] at h
    have hi : i = i' := congrArg Sigma.fst (congrArg Prod.fst h)
    subst hi
    exact Or.inl ⟨i, f, f', rfl, rfl⟩
  · rw [G.edgeEnd_inr] at h
    have hf := G.ends_free j' b'
    rw [← h, G.edgeEnd_inl] at hf
    exact (hf ⟨f, by cases b <;> simp⟩).elim
  · rw [G.edgeEnd_inr] at h
    have hf := G.ends_free j b
    rw [h, G.edgeEnd_inl] at hf
    exact (hf ⟨f', by cases b' <;> simp⟩).elim
  · rw [G.edgeEnd_inr, G.edgeEnd_inr] at h
    exact Or.inr (congrArg Sum.inr (G.ends_distinct j b j' b' h).1)

/-- Ends of two edges of one part at one port are ends of them at one port of the
part. -/
private theorem part_end_eq {i : Fin G.parts} {f f' : Fin (G.edgeCount i)} {b b' : Bool}
    (h : G.edgeEnd (.inl ⟨i, f⟩) b = G.edgeEnd (.inl ⟨i, f'⟩) b') :
    cond b ((G.part i).presentation.leftPort f) ((G.part i).presentation.rightPort f) =
      cond b' ((G.part i).presentation.leftPort f') ((G.part i).presentation.rightPort f') := by
  rw [G.edgeEnd_inl, G.edgeEnd_inl] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hv, hpos⟩ := h
  exact RayPort.ext (eq_of_heq (Sigma.mk.inj hv).2) hpos

/-- **The glued ray links are simple.** -/
theorem simple : SimpleRayLinks G.presentation := by
  have endL : ∀ e : Fin G.graph.edgeCount,
      G.portOf (G.presentation.leftPort e) = G.edgeEnd (G.edgeNumbering.forward e) true :=
    G.portOf_leftPort
  have endR : ∀ e : Fin G.graph.edgeCount,
      G.portOf (G.presentation.rightPort e) = G.edgeEnd (G.edgeNumbering.forward e) false :=
    G.portOf_rightPort
  constructor
  · intro e h
    have h' : G.edgeEnd (G.edgeNumbering.forward e) true =
        G.edgeEnd (G.edgeNumbering.forward e) false :=
      (endL e).symm.trans ((congrArg G.portOf h).trans (endR e))
    generalize G.edgeNumbering.forward e = E at h'
    rcases E with ⟨i, f⟩ | j
    · exact (G.part i).rayLinksSimple.1 f (G.part_end_eq (b := true) (b' := false) h')
    · rw [G.edgeEnd_inr, G.edgeEnd_inr] at h'
      exact Bool.noConfusion (G.ends_distinct j true j false h').2
  · intro e f hef h
    have hEF : G.edgeNumbering.forward e ≠ G.edgeNumbering.forward f :=
      fun he => hef (G.edgeNumbering.forward_injective he)
    obtain ⟨b, h1, h2⟩ : ∃ b : Bool,
        G.edgeEnd (G.edgeNumbering.forward e) true = G.edgeEnd (G.edgeNumbering.forward f) b ∧
        G.edgeEnd (G.edgeNumbering.forward e) false =
          G.edgeEnd (G.edgeNumbering.forward f) (!b) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨true, (endL e).symm.trans ((congrArg G.portOf h1).trans (endL f)),
          (endR e).symm.trans ((congrArg G.portOf h2).trans (endR f))⟩
      · exact ⟨false, (endL e).symm.trans ((congrArg G.portOf h1).trans (endR f)),
          (endR e).symm.trans ((congrArg G.portOf h2).trans (endL f))⟩
    generalize G.edgeNumbering.forward e = E at hEF h1 h2
    generalize G.edgeNumbering.forward f = F at hEF h1 h2
    rcases G.end_cases h1 with ⟨i, g, g', rfl, rfl⟩ | hE
    · have hg : g ≠ g' := fun he => hEF (by rw [he])
      apply (G.part i).rayLinksSimple.2 g g' hg
      have e1 := G.part_end_eq h1
      have e2 := G.part_end_eq h2
      cases b
      · exact Or.inr ⟨e1, e2⟩
      · exact Or.inl ⟨e1, e2⟩
    · exact hEF hE

/-- **The glued diagram.** -/
def glued : PresentedDiagram Φ S where
  presentation := G.presentation
  connected := G.graph_connected G.skeleton_connected
  rayLinksSimple := G.simple

variable {Ψ : Constellation σ} (hΨ : quotientOfRaw Φ = Ψ)

/-- The glued diagram over a constellation that `Φ` presents. -/
def diagramOver : DiagramOver Ψ S := ⟨Φ, hΨ, G.glued⟩

/-- A part over that constellation. -/
def partOver (i : Fin G.parts) : DiagramOver Ψ S₀ := ⟨Φ, hΨ, G.part i⟩

/-- **The glued diagram is ray-injective** when its parts are. -/
theorem rayInjective (h : ∀ i, DiagramRayInjective (G.partOver hΨ i)) :
    DiagramRayInjective (G.diagramOver hΨ) := by
  intro p e f he hf
  have toEnd : ∀ g : Fin G.graph.edgeCount, PortUsedBy (G.diagramOver hΨ) p g →
      ∃ b, G.edgeEnd (G.edgeNumbering.forward g) b = G.portOf p := by
    intro g hg
    rcases hg with hg | hg
    · exact ⟨true, (G.portOf_leftPort g).symm.trans (congrArg G.portOf hg)⟩
    · exact ⟨false, (G.portOf_rightPort g).symm.trans (congrArg G.portOf hg)⟩
  obtain ⟨b, hb⟩ := toEnd e he
  obtain ⟨b', hb'⟩ := toEnd f hf
  apply G.edgeNumbering.forward_injective
  have heq := hb.trans hb'.symm
  generalize G.edgeNumbering.forward e = E at heq
  generalize G.edgeNumbering.forward f = F at heq
  rcases G.end_cases heq with ⟨i, g, g', rfl, rfl⟩ | hE
  · have hport := G.part_end_eq heq
    have u1 : PortUsedBy (G.partOver hΨ i) (cond b ((G.part i).presentation.leftPort g)
        ((G.part i).presentation.rightPort g)) g := by
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    have u2 : PortUsedBy (G.partOver hΨ i) (cond b ((G.part i).presentation.leftPort g)
        ((G.part i).presentation.rightPort g)) g' := by
      cases b'
      · exact Or.inr hport.symm
      · exact Or.inl hport.symm
    rw [h i _ g g' u1 u2]
  · exact hE

/-! ### Equations -/

theorem underlyingEquation_embedEdge (i : Fin G.parts) (f : Fin (G.edgeCount i)) :
    (G.diagramOver hΨ).underlyingEquation (G.embedEdge i f) =
      ⟨ScopedTerm.mapScope (G.embed i) ((G.partOver hΨ i).underlyingEquation f).lhs,
        ScopedTerm.mapScope (G.embed i) ((G.partOver hΨ i).underlyingEquation f).rhs⟩ := by
  unfold DiagramOver.underlyingEquation
  show ScopedEquation.mk
      (ScopedTerm.fromTerm (G.graph.source (G.embedEdge i f))
        (Term.underlying (G.homomorphism.edge (G.embedEdge i f)).left.value))
      (ScopedTerm.fromTerm (G.graph.target (G.embedEdge i f))
        (Term.underlying (G.homomorphism.edge (G.embedEdge i f)).right.value)) =
    ScopedEquation.mk
      (ScopedTerm.mapScope (G.embed i) (ScopedTerm.fromTerm ((G.part i).presentation.graph.source f)
        (Term.underlying ((G.part i).presentation.map.edge f).left.value)))
      (ScopedTerm.mapScope (G.embed i) (ScopedTerm.fromTerm ((G.part i).presentation.graph.target f)
        (Term.underlying ((G.part i).presentation.map.edge f).right.value)))
  rw [G.source_embedEdge, G.target_embedEdge, G.edge_embedEdge, ScopedTerm.mapScope_fromTerm,
    ScopedTerm.mapScope_fromTerm]
  rfl

theorem underlyingEquation_linkEdge (j : Fin G.links) :
    (G.diagramOver hΨ).underlyingEquation (G.linkEdge j) =
      ⟨ScopedTerm.fromTerm (G.embed (G.linkSource j) (G.sourceVertex j))
          (Term.underlying (G.link j).left.value),
        ScopedTerm.fromTerm (G.embed (G.linkTarget j) (G.targetVertex j))
          (Term.underlying (G.link j).right.value)⟩ := by
  unfold DiagramOver.underlyingEquation
  show ScopedEquation.mk
      (ScopedTerm.fromTerm (G.graph.source (G.linkEdge j))
        (Term.underlying (G.homomorphism.edge (G.linkEdge j)).left.value))
      (ScopedTerm.fromTerm (G.graph.target (G.linkEdge j))
        (Term.underlying (G.homomorphism.edge (G.linkEdge j)).right.value)) = _
  rw [G.source_linkEdge, G.target_linkEdge, G.edge_linkEdge]
  rfl

/-- **A substitution solves the glued problem** exactly when, moved to each part,
it solves the part's problem, and it solves each link's equation. -/
theorem satisfied_iff
    (θ : Fin G.graph.vertexCount → Nat → ScopedTerm σ (Fin G.graph.vertexCount)) :
    (∀ e, ScopedEquation.Satisfied θ ((G.diagramOver hΨ).underlyingEquation e)) ↔
      (∀ i f, ScopedTerm.substAcross (fun a x => θ (G.embed i a) x)
          ((G.partOver hΨ i).underlyingEquation f).lhs =
        ScopedTerm.substAcross (fun a x => θ (G.embed i a) x)
          ((G.partOver hΨ i).underlyingEquation f).rhs) ∧
      ∀ j, ScopedEquation.Satisfied θ ((G.diagramOver hΨ).underlyingEquation (G.linkEdge j)) := by
  have part : ∀ i f, ScopedEquation.Satisfied θ
      ((G.diagramOver hΨ).underlyingEquation (G.embedEdge i f)) ↔
      ScopedTerm.substAcross (fun a x => θ (G.embed i a) x)
          ((G.partOver hΨ i).underlyingEquation f).lhs =
        ScopedTerm.substAcross (fun a x => θ (G.embed i a) x)
          ((G.partOver hΨ i).underlyingEquation f).rhs := by
    intro i f
    rw [G.underlyingEquation_embedEdge hΨ i f]
    have e1 := ScopedTerm.subst_mapScope_eq_substAcross θ (G.embed i)
      ((G.partOver hΨ i).underlyingEquation f).lhs
    have e2 := ScopedTerm.subst_mapScope_eq_substAcross θ (G.embed i)
      ((G.partOver hΨ i).underlyingEquation f).rhs
    exact ⟨fun h => e1.symm.trans (h.trans e2), fun h => e1.trans (h.trans e2.symm)⟩
  constructor
  · intro h
    exact ⟨fun i f => (part i f).mp (h _), fun j => h _⟩
  · rintro ⟨hp, hl⟩ e
    rcases G.edge_cases e with ⟨i, f, rfl⟩ | ⟨j, rfl⟩
    · exact (part i f).mpr (hp i f)
    · exact hl j

/-! ### Free ports -/

theorem portAvailable_embed_iff (i : Fin G.parts) (a : Fin (G.vertexCount i)) (pos : Nat) :
    PortAvailable (G.diagramOver hΨ) ⟨G.embed i a, pos⟩ ↔
      PortAvailable (G.partOver hΨ i) ⟨a, pos⟩ := by
  unfold PortAvailable
  rw [show (G.diagramOver hΨ).diagram.presentation.map.vertex (G.embed i a) =
    (G.part i).presentation.map.vertex a from G.label_embed i a]
  rfl

/-- **A port of the glued diagram is free** exactly when it is a free port of its
part that no link has an end at. -/
theorem freePort_embed_iff (i : Fin G.parts) (a : Fin (G.vertexCount i)) (pos : Nat) :
    FreePort (G.diagramOver hΨ) ⟨G.embed i a, pos⟩ ↔
      FreePort (G.partOver hΨ i) ⟨a, pos⟩ ∧ ∀ j b, G.linkEnd j b ≠ (⟨i, a⟩, pos) := by
  unfold FreePort
  rw [G.portAvailable_embed_iff hΨ]
  have hinc : PortIncident (G.diagramOver hΨ) ⟨G.embed i a, pos⟩ ↔
      G.PartPortUsed i a pos ∨ ∃ j b, G.linkEnd j b = (⟨i, a⟩, pos) :=
    G.incident_iff i a pos
  rw [hinc]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨⟨ha, fun hu => hn (Or.inl hu)⟩, fun j b hj => hn (Or.inr ⟨j, b, hj⟩)⟩
  · rintro ⟨⟨ha, hn⟩, hl⟩
    refine ⟨ha, ?_⟩
    rintro (hu | ⟨j, b, hj⟩)
    · exact hn hu
    · exact hl j b hj

/-! ### The parts embed -/

/-- A part, for the larger selection. -/
def partLifted (i : Fin G.parts) : PresentedDiagram Φ S := (G.part i).mono G.mono

/-- **Each part is a sub-diagram of the glued diagram.** -/
def partEmbedding (i : Fin G.parts) :
    DiagramEmbedding (⟨Φ, hΨ, G.partLifted i⟩ : DiagramOver Ψ S) (G.diagramOver hΨ) where
  vertex := ⟨G.embed i, G.embed_injective i⟩
  edge := ⟨G.embedEdge i, G.embedEdge_injective i⟩
  starLabel v := (G.label_embed i v).symm
  rayLink f := Or.inl
    ⟨RayPort.ext (G.source_embedEdge i f).symm
      (congrArg (fun d : DependencyEdge Φ S => d.left.index.val) (G.edge_embedEdge i f).symm),
    RayPort.ext (G.target_embedEdge i f).symm
      (congrArg (fun d : DependencyEdge Φ S => d.right.index.val) (G.edge_embedEdge i f).symm)⟩

end Gluing

end TranscendentalSyntax.SourceStellar
