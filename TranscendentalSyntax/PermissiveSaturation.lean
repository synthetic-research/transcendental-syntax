import TranscendentalSyntax.DiagramExtension

/-!
# Permissive structural saturation is degenerate

Eng–Seiller (2022), Definitions 2.16 and 2.19, under the
occurrence-indexed reading of ray ports used by `PresentedDiagram`
(compare `RayLinkInterpretations`).

`SimpleRayLinks` forbids ray-link loops and repeated unordered port
pairs, but it does not bound how many links one ray port carries.
Hence any edge `e₀` of a diagram can be copied onto a fresh vertex
carrying the star label of `e₀`'s target. The copy reuses `e₀`'s
dependency edge (the same two indexed rays and the same `Dual`
witness); its link pair is new because the fresh vertex is new; and
connectedness is preserved. The original diagram embeds into this
extension, which has one more vertex, so it cannot embed back.

Consequently no permissive source diagram with an edge is
`StructurallySaturated`: only single-vertex, edgeless diagrams can be.
`SaturationExamples.closed_but_not_saturated` is one instance.

The argument does not apply to `RayInjectiveSaturated`, because the
copy reuses an occupied ray port, nor to the template-indexed reading
`TemplateSimpleRayLinks`, under which the copy repeats a template-level
port pair.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Pigeonhole principle for `Fin`, using only Lean core arithmetic. -/
theorem no_injection_fin_succ :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), Function.Injective f → False
  | 0, f, _ => Fin.elim0 (f 0)
  | n + 1, f, hf => by
    let a := f (Fin.last (n + 1))
    have hne : ∀ i : Fin (n + 1), (f i.castSucc).val ≠ a.val := by
      intro i h
      have hcast := congrArg Fin.val (hf (Fin.ext h))
      simp at hcast
      omega
    let g : Fin (n + 1) → Fin n := fun i =>
      if h : (f i.castSucc).val < a.val then
        ⟨(f i.castSucc).val, by have := a.isLt; omega⟩
      else
        ⟨(f i.castSucc).val - 1, by
          have := (f i.castSucc).isLt; have := hne i; omega⟩
    apply no_injection_fin_succ n g
    intro i j hij
    have hi := hne i
    have hj := hne j
    have hval : (f i.castSucc).val = (f j.castSucc).val := by
      simp only [g] at hij
      split at hij <;> split at hij <;>
        simp only [Fin.mk.injEq] at hij <;> omega
    have hcs := congrArg Fin.val (hf (Fin.ext hval))
    simp at hcs
    exact Fin.ext hcs

private theorem castSucc_ne_last {n : Nat} (i : Fin n) :
    i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  have := i.isLt
  omega

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- One fresh vertex and one new edge from the source of `e₀` to it.
The fresh vertex will carry the star label of `e₀`'s target. -/
def FiniteMultigraph.withFreshTargetCopy (g : FiniteMultigraph)
    (e₀ : Fin g.edgeCount) : FiniteMultigraph where
  vertexCount := g.vertexCount + 1
  edgeCount := g.edgeCount + 1
  source := Fin.lastCases (g.source e₀).castSucc
    (fun e => (g.source e).castSucc)
  target := Fin.lastCases (Fin.last g.vertexCount)
    (fun e => (g.target e).castSucc)

/-- The new edge reuses `e₀`'s dependency edge: the same two indexed
rays and the same `Dual` witness, so no new duality proof is needed. -/
def GraphHomomorphism.withFreshTargetCopy {Φ : RawConstellation σ}
    {g : FiniteMultigraph} (m : GraphHomomorphism Φ A g)
    (e₀ : Fin g.edgeCount) :
    GraphHomomorphism Φ A (g.withFreshTargetCopy e₀) where
  vertex := Fin.lastCases (m.vertex (g.target e₀)) (fun v => m.vertex v)
  vertexDefined := by
    intro v
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using m.vertexDefined (g.target e₀)
    · simpa using m.vertexDefined v
  edge := Fin.lastCases (m.edge e₀) (fun e => m.edge e)
  preservesSource := by
    intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · simpa [FiniteMultigraph.withFreshTargetCopy] using m.preservesSource e₀
    · simpa [FiniteMultigraph.withFreshTargetCopy] using m.preservesSource e
  preservesTarget := by
    intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · simpa [FiniteMultigraph.withFreshTargetCopy] using m.preservesTarget e₀
    · simpa [FiniteMultigraph.withFreshTargetCopy] using m.preservesTarget e

theorem GraphHomomorphism.withFreshTargetCopy_edge_castSucc
    {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (m : GraphHomomorphism Φ A g) (e₀ e : Fin g.edgeCount) :
    (m.withFreshTargetCopy e₀).edge e.castSucc = m.edge e := by
  simp [GraphHomomorphism.withFreshTargetCopy]

theorem FiniteMultigraph.withFreshTargetCopy_source_castSucc
    (g : FiniteMultigraph) (e₀ e : Fin g.edgeCount) :
    (g.withFreshTargetCopy e₀).source e.castSucc = (g.source e).castSucc := by
  simp [FiniteMultigraph.withFreshTargetCopy]

theorem FiniteMultigraph.withFreshTargetCopy_target_castSucc
    (g : FiniteMultigraph) (e₀ e : Fin g.edgeCount) :
    (g.withFreshTargetCopy e₀).target e.castSucc = (g.target e).castSucc := by
  simp [FiniteMultigraph.withFreshTargetCopy]

/-- Old walks survive in the extended graph, on the old vertices. -/
private theorem walk_castSucc {g : FiniteMultigraph} (e₀ : Fin g.edgeCount)
    {u v : Fin g.vertexCount} (w : g.Walk u v) :
    (g.withFreshTargetCopy e₀).Walk u.castSucc v.castSucc := by
  induction w with
  | refl v => exact .refl _
  | step e adj tail ih =>
      refine .step e.castSucc ?_ ih
      rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simp [FiniteMultigraph.withFreshTargetCopy, h1],
          by simp [FiniteMultigraph.withFreshTargetCopy, h2]⟩
      · exact Or.inr ⟨by simp [FiniteMultigraph.withFreshTargetCopy, h1],
          by simp [FiniteMultigraph.withFreshTargetCopy, h2]⟩

theorem FiniteMultigraph.withFreshTargetCopy_connected
    {g : FiniteMultigraph} (e₀ : Fin g.edgeCount) (hc : g.Connected) :
    (g.withFreshTargetCopy e₀).Connected := by
  have hfresh : (g.withFreshTargetCopy e₀).Walk (Fin.last g.vertexCount)
      (g.source e₀).castSucc :=
    .step (Fin.last g.edgeCount)
      (Or.inr ⟨by simp [FiniteMultigraph.withFreshTargetCopy],
        by simp [FiniteMultigraph.withFreshTargetCopy]⟩) (.refl _)
  have toSource : ∀ x : Fin (g.withFreshTargetCopy e₀).vertexCount,
      (g.withFreshTargetCopy e₀).Walk x (g.source e₀).castSucc := by
    intro x
    refine Fin.lastCases ?_ (fun x => ?_) x
    · exact hfresh
    · exact walk_castSucc e₀ (hc.2 x (g.source e₀))
  exact ⟨Nat.succ_pos _, fun x y => (toSource x).trans (toSource y).symm⟩

def DiagramPresentation.withFreshTargetCopy {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ : Fin δ.graph.edgeCount) :
    DiagramPresentation Φ A :=
  ⟨δ.graph.withFreshTargetCopy e₀, δ.map.withFreshTargetCopy e₀⟩

private theorem leftPort_castSucc {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ e : Fin δ.graph.edgeCount) :
    (δ.withFreshTargetCopy e₀).leftPort e.castSucc =
      ⟨(δ.leftPort e).vertex.castSucc, (δ.leftPort e).position⟩ := by
  show (⟨(δ.graph.withFreshTargetCopy e₀).source e.castSucc,
      ((δ.map.withFreshTargetCopy e₀).edge e.castSucc).left.index.val⟩ :
      RayPort _) = _
  rw [GraphHomomorphism.withFreshTargetCopy_edge_castSucc,
    FiniteMultigraph.withFreshTargetCopy_source_castSucc]
  rfl

private theorem rightPort_castSucc {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ e : Fin δ.graph.edgeCount) :
    (δ.withFreshTargetCopy e₀).rightPort e.castSucc =
      ⟨(δ.rightPort e).vertex.castSucc, (δ.rightPort e).position⟩ := by
  show (⟨(δ.graph.withFreshTargetCopy e₀).target e.castSucc,
      ((δ.map.withFreshTargetCopy e₀).edge e.castSucc).right.index.val⟩ :
      RayPort _) = _
  rw [GraphHomomorphism.withFreshTargetCopy_edge_castSucc,
    FiniteMultigraph.withFreshTargetCopy_target_castSucc]
  rfl

private theorem leftPort_last_vertex {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ : Fin δ.graph.edgeCount) :
    ((δ.withFreshTargetCopy e₀).leftPort (Fin.last _)).vertex =
      (δ.graph.source e₀).castSucc := by
  simp [DiagramPresentation.withFreshTargetCopy, DiagramPresentation.leftPort,
    FiniteMultigraph.withFreshTargetCopy]

private theorem rightPort_last_vertex {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ : Fin δ.graph.edgeCount) :
    ((δ.withFreshTargetCopy e₀).rightPort (Fin.last _)).vertex =
      Fin.last δ.graph.vertexCount := by
  simp [DiagramPresentation.withFreshTargetCopy, DiagramPresentation.rightPort,
    FiniteMultigraph.withFreshTargetCopy]

/-- Ports of old edges stay on old vertices. -/
private theorem old_ports_not_fresh {Φ : RawConstellation σ}
    (δ : DiagramPresentation Φ A) (e₀ e : Fin δ.graph.edgeCount) :
    ((δ.withFreshTargetCopy e₀).leftPort e.castSucc).vertex ≠
        Fin.last δ.graph.vertexCount ∧
      ((δ.withFreshTargetCopy e₀).rightPort e.castSucc).vertex ≠
        Fin.last δ.graph.vertexCount := by
  rw [leftPort_castSucc, rightPort_castSucc]
  exact ⟨castSucc_ne_last _, castSucc_ne_last _⟩

private theorem port_castSucc_inj {g : FiniteMultigraph}
    {e₀ : Fin g.edgeCount} {p q : RayPort g}
    (h : (⟨p.vertex.castSucc, p.position⟩ :
        RayPort (g.withFreshTargetCopy e₀)) =
      ⟨q.vertex.castSucc, q.position⟩) : p = q := by
  obtain ⟨v, j⟩ := p
  obtain ⟨w, k⟩ := q
  have hv : v = w := Fin.castSucc_inj.mp (congrArg RayPort.vertex h)
  have hj : j = k := congrArg RayPort.position h
  subst hv hj
  rfl

/-- The copied link is new, so the simple ray-link condition survives
even though one ray port is now linked twice. -/
theorem DiagramPresentation.withFreshTargetCopy_simple
    {Φ : RawConstellation σ} (δ : DiagramPresentation Φ A)
    (e₀ : Fin δ.graph.edgeCount) (hs : SimpleRayLinks δ) :
    SimpleRayLinks (δ.withFreshTargetCopy e₀) := by
  constructor
  · intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · intro h
      have hv := congrArg RayPort.vertex h
      rw [leftPort_last_vertex, rightPort_last_vertex] at hv
      exact castSucc_ne_last _ hv
    · intro h
      rw [leftPort_castSucc, rightPort_castSucc] at h
      exact hs.1 e (port_castSucc_inj h)
  · intro e f hne hsame
    revert hne hsame
    refine Fin.lastCases ?_ (fun e => ?_) e <;>
      refine Fin.lastCases ?_ (fun f => ?_) f
    · intro hne
      exact absurd rfl hne
    · intro _ hsame
      rcases hsame with ⟨_, h⟩ | ⟨_, h⟩
      · have hv := congrArg RayPort.vertex h
        rw [rightPort_last_vertex] at hv
        exact (old_ports_not_fresh δ e₀ f).2 hv.symm
      · have hv := congrArg RayPort.vertex h
        rw [rightPort_last_vertex] at hv
        exact (old_ports_not_fresh δ e₀ f).1 hv.symm
    · intro _ hsame
      rcases hsame with ⟨_, h⟩ | ⟨h, _⟩
      · have hv := congrArg RayPort.vertex h
        rw [rightPort_last_vertex] at hv
        exact (old_ports_not_fresh δ e₀ e).2 hv
      · have hv := congrArg RayPort.vertex h
        rw [rightPort_last_vertex] at hv
        exact (old_ports_not_fresh δ e₀ e).1 hv
    · intro hne hsame
      have hef : e ≠ f := fun h => hne (congrArg Fin.castSucc h)
      apply hs.2 e f hef
      rw [leftPort_castSucc, rightPort_castSucc,
        leftPort_castSucc, rightPort_castSucc] at hsame
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨port_castSucc_inj h1, port_castSucc_inj h2⟩
      · exact Or.inr ⟨port_castSucc_inj h1, port_castSucc_inj h2⟩

/-- The extension as a diagram over the *same* raw presentation. -/
def DiagramOver.withFreshTargetCopy (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : DiagramOver Ψ A where
  raw := δ.raw
  identifies := δ.identifies
  diagram :=
    { presentation := δ.diagram.presentation.withFreshTargetCopy e₀
      connected := FiniteMultigraph.withFreshTargetCopy_connected e₀
        δ.diagram.connected
      rayLinksSimple := DiagramPresentation.withFreshTargetCopy_simple _ e₀
        δ.diagram.rayLinksSimple }

/-- The original diagram is a labelled subgraph of the extension. -/
def DiagramOver.embedWithFreshTargetCopy (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    DiagramEmbedding δ (δ.withFreshTargetCopy e₀) where
  vertex := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  edge := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  starLabel := by
    intro v
    simp [DiagramOver.withFreshTargetCopy,
      DiagramPresentation.withFreshTargetCopy,
      GraphHomomorphism.withFreshTargetCopy]
  rayLink := by
    intro e
    exact Or.inl ⟨(leftPort_castSucc δ.diagram.presentation e₀ e).symm,
      (rightPort_castSucc δ.diagram.presentation e₀ e).symm⟩

/-- No permissive source diagram with an edge is structurally
saturated: it always has a proper extension. -/
theorem not_structurallySaturated_of_edge (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    ¬ StructurallySaturated (sourceDiagramOf δ) := by
  intro hsat
  have hext : SourceExtension (sourceDiagramOf δ)
      (sourceDiagramOf (δ.withFreshTargetCopy e₀)) :=
    ⟨δ, δ.withFreshTargetCopy e₀, rfl, rfl,
      ⟨δ.embedWithFreshTargetCopy e₀⟩⟩
  obtain ⟨f⟩ := sourceExtension_all_presentations (hsat _ hext)
    (δ.withFreshTargetCopy e₀) δ rfl rfl
  exact no_injection_fin_succ _ f.vertex.forward f.vertex.injective

/-- Equivalently: every structurally saturated permissive source
diagram is presented by an edgeless (hence single-vertex) graph. -/
theorem structurallySaturated_edgeCount_eq_zero (δ : DiagramOver Ψ A)
    (hsat : StructurallySaturated (sourceDiagramOf δ)) :
    δ.diagram.presentation.graph.edgeCount = 0 := by
  rcases h : δ.diagram.presentation.graph.edgeCount with _ | k
  · rfl
  · exact absurd hsat
      (not_structurallySaturated_of_edge δ ⟨0, by omega⟩)

end TranscendentalSyntax.SourceStellar
