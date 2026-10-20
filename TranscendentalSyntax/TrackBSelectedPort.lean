import TranscendentalSyntax.TrackBRayInjectiveSaturation
import TranscendentalSyntax.TrackBWitnessMultiplicity
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.TrackBGraphRigidity

/-!
# Track B1.0 — source-qualified single selectable ray position

Over the exact ground raw constellation [a,+c]+[-c]+[-c],
each source star has *at most one selected ray position*:
source 0 has selected position 1; source 1 or 2 has position 0.
This proof transports the raw star inventory through arbitrary
per-source bijective alpha-renamings before using the source ray
indices. It makes no finiteness assumption on diagram presentations.

Combined with occurrence-ray injectivity, this will impose a
degree-one bound on any source diagram over this constellation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every selected ray of an arbitrary α-representative has the one
    permitted position. For the positive source template it is 1;
    for either negative source template it is 0. -/
theorem selected_ray_position
    (ε : DiagramOver (quotientOfRaw Φ) C)
    {i : Nat} (r : IndexedRay ε.raw i)
    (hsel : HasSelectedColour C r.value) :
    r.index.val = if i = 0 then 1 else 0 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (diagram true) ε
  have hraw : renameRawConstellation ρ Φ = ε.raw := by
    simpa only [diagram, presentedDiagramOver] using hρ
  by_cases hi : i = 0
  · subst i
    have hs : ε.raw 0 =
        some ⟨2, renameStar (ρ 0).forward centre⟩ := by
      rw [← hraw]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hsigma :
        (⟨r.count, r.star⟩ : RawStar σ) =
        ⟨2, renameStar (ρ 0).forward centre⟩ :=
      Option.some.inj (r.found.symm.trans hs)
    have hc : r.count = 2 := congrArg Sigma.fst hsigma
    have hb : r.index.val < 2 := by
      simpa [hc] using r.index.isLt
    have hp : r.index.val = 1 := by
      by_cases hpos : r.index.val = 1
      · exact hpos
      · have hz : r.index.val = 0 := by omega
        exact False.elim (unselectable_zero ε r hz hsel)
    simpa using hp
  · have hsupport : i = 1 ∨ i = 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · by_cases h2 : i = 2
        · exact Or.inr h2
        · have hn : ε.raw i = none := by
            rw [← hraw]
            simp [renameRawConstellation, Φ, hi, h1, h2]
          have hf := r.found
          rw [hn] at hf
          cases hf
    rcases hsupport with h1 | h2
    · subst i
      have hs : ε.raw 1 =
          some ⟨1, renameStar (ρ 1).forward negative⟩ := by
        rw [← hraw]
        simp [renameRawConstellation, renameRawStar, Φ]
      have heq :
          (⟨r.count, r.star⟩ : RawStar σ) =
          ⟨1, renameStar (ρ 1).forward negative⟩ :=
        Option.some.inj (r.found.symm.trans hs)
      have hc : r.count = 1 := congrArg Sigma.fst heq
      have hb : r.index.val < 1 := by
        simpa [hc] using r.index.isLt
      have hp : r.index.val = 0 := by omega
      simpa using hp
    · subst i
      have hs : ε.raw 2 =
          some ⟨1, renameStar (ρ 2).forward negative⟩ := by
        rw [← hraw]
        simp [renameRawConstellation, renameRawStar, Φ]
      have heq :
          (⟨r.count, r.star⟩ : RawStar σ) =
          ⟨1, renameStar (ρ 2).forward negative⟩ :=
        Option.some.inj (r.found.symm.trans hs)
      have hc : r.count = 1 := congrArg Sigma.fst heq
      have hb : r.index.val < 1 := by
        simpa [hc] using r.index.isLt
      have hp : r.index.val = 0 := by omega
      simpa using hp


/-- The distinguished selected port position of a source-labelled
    diagram occurrence. The source labels are intentionally retained. -/
def chosenPosition
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (v : Fin δ.diagram.presentation.graph.vertexCount) : Nat :=
  if δ.diagram.presentation.map.vertex v = 0 then 1 else 0

/-- Every link endpoint uses the uniquely selected position of the
    corresponding source-star occurrence. -/
theorem linked_positions_unique
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.leftPort e).position =
      chosenPosition δ (δ.diagram.presentation.graph.source e) ∧
    (δ.diagram.presentation.rightPort e).position =
      chosenPosition δ (δ.diagram.presentation.graph.target e) := by
  constructor
  · change (δ.diagram.presentation.map.edge e).left.index.val =
        if δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e) = 0 then 1 else 0
    rw [← δ.diagram.presentation.map.preservesSource e]
    exact selected_ray_position δ (δ.diagram.presentation.map.edge e).left
      (δ.diagram.presentation.map.edge e).dual.1
  · change (δ.diagram.presentation.map.edge e).right.index.val =
        if δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e) = 0 then 1 else 0
    rw [← δ.diagram.presentation.map.preservesTarget e]
    exact selected_ray_position δ (δ.diagram.presentation.map.edge e).right
      (δ.diagram.presentation.map.edge e).dual.2.1

/-- All ray-injective diagrams over the three-star ground constellation
    have a degree-one *underlying graph*. In particular the 2022
    template-simple fan from the previous fixture cannot satisfy this
    hypothesis. -/
theorem rayInjective_unique_incident
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ) :
    UniqueIncidentEdge δ.diagram.presentation.graph := by
  have hl : ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      (δ.diagram.presentation.leftPort e).position =
        chosenPosition δ (δ.diagram.presentation.graph.source e) :=
    fun e => (linked_positions_unique δ e).1
  have hr : ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      (δ.diagram.presentation.rightPort e).position =
        chosenPosition δ (δ.diagram.presentation.graph.target e) :=
    fun e => (linked_positions_unique δ e).2
  intro v e f he hf
  have used (k : Fin δ.diagram.presentation.graph.edgeCount)
      (hk : δ.diagram.presentation.graph.source k = v ∨
        δ.diagram.presentation.graph.target k = v) :
      PortUsedBy δ ⟨v, chosenPosition δ v⟩ k := by
    rcases hk with hs | ht
    · left
      change (⟨δ.diagram.presentation.graph.source k,
        (δ.diagram.presentation.leftPort k).position⟩ :
          RayPort δ.diagram.presentation.graph) =
          ⟨v, chosenPosition δ v⟩
      calc
        (⟨δ.diagram.presentation.graph.source k,
          (δ.diagram.presentation.leftPort k).position⟩ :
            RayPort δ.diagram.presentation.graph) =
            ⟨v, (δ.diagram.presentation.leftPort k).position⟩ :=
          congrArg (fun x => (⟨x,
            (δ.diagram.presentation.leftPort k).position⟩ :
            RayPort δ.diagram.presentation.graph)) hs
        _ = ⟨v, chosenPosition δ v⟩ :=
          congrArg (fun pos => (⟨v, pos⟩ :
            RayPort δ.diagram.presentation.graph))
            ((hl k).trans (congrArg (chosenPosition δ) hs))
    · right
      change (⟨δ.diagram.presentation.graph.target k,
        (δ.diagram.presentation.rightPort k).position⟩ :
          RayPort δ.diagram.presentation.graph) =
          ⟨v, chosenPosition δ v⟩
      calc
        (⟨δ.diagram.presentation.graph.target k,
          (δ.diagram.presentation.rightPort k).position⟩ :
            RayPort δ.diagram.presentation.graph) =
            ⟨v, (δ.diagram.presentation.rightPort k).position⟩ :=
          congrArg (fun x => (⟨x,
            (δ.diagram.presentation.rightPort k).position⟩ :
            RayPort δ.diagram.presentation.graph)) ht
        _ = ⟨v, chosenPosition δ v⟩ :=
          congrArg (fun pos => (⟨v, pos⟩ :
            RayPort δ.diagram.presentation.graph))
            ((hr k).trans (congrArg (chosenPosition δ) ht))
  exact hi ⟨v, chosenPosition δ v⟩ e f (used e he) (used f hf)

/-- An edge cannot be a self-loop in this ground constellation:
    the source-level uniqueness of the selected ray would make its
    two endpoints the same ray port, contrary to simple ray links. -/
theorem rayInjective_edge_has_distinct_vertices
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.source e ≠
      δ.diagram.presentation.graph.target e := by
  intro hs
  have hp :
      (δ.diagram.presentation.leftPort e).position =
        (δ.diagram.presentation.rightPort e).position := by
    calc
      (δ.diagram.presentation.leftPort e).position =
          chosenPosition δ (δ.diagram.presentation.graph.source e) :=
        (linked_positions_unique δ e).1
      _ = chosenPosition δ (δ.diagram.presentation.graph.target e) :=
        congrArg (chosenPosition δ) hs
      _ = (δ.diagram.presentation.rightPort e).position :=
        (linked_positions_unique δ e).2.symm
  have heq :
      δ.diagram.presentation.leftPort e =
        δ.diagram.presentation.rightPort e := by
    change
      (⟨δ.diagram.presentation.graph.source e,
          (δ.diagram.presentation.leftPort e).position⟩ :
          RayPort δ.diagram.presentation.graph) =
      ⟨δ.diagram.presentation.graph.target e,
          (δ.diagram.presentation.rightPort e).position⟩
    calc
      (⟨δ.diagram.presentation.graph.source e,
        (δ.diagram.presentation.leftPort e).position⟩ :
          RayPort δ.diagram.presentation.graph) =
          ⟨δ.diagram.presentation.graph.target e,
            (δ.diagram.presentation.leftPort e).position⟩ :=
        congrArg (fun v => (⟨v,
          (δ.diagram.presentation.leftPort e).position⟩ :
            RayPort δ.diagram.presentation.graph)) hs
      _ = ⟨δ.diagram.presentation.graph.target e,
          (δ.diagram.presentation.rightPort e).position⟩ :=
        congrArg (fun pos => (⟨δ.diagram.presentation.graph.target e,
          pos⟩ : RayPort δ.diagram.presentation.graph)) hp
  exact δ.diagram.rayLinksSimple.1 e heq

/-- A global, unbounded structural edge census: *if* a connected
    ray-injective source diagram contains an edge, that edge is the
    diagram's only edge. -/
theorem nonempty_rayInjective_has_only_one_edge
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    ∀ e : Fin δ.diagram.presentation.graph.edgeCount, e = e₀ := by
  exact connected_unique_incident_edge
    δ.diagram.presentation.graph δ.diagram.connected
    (rayInjective_unique_incident δ hi) e₀

/-- The same graph has no additional isolated or chained vertices:
    every vertex is one of the selected link's two endpoints. -/
theorem nonempty_rayInjective_has_only_two_endpoints
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    ∀ v : Fin δ.diagram.presentation.graph.vertexCount,
      v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀ := by
  exact connected_unique_incident_vertices
    δ.diagram.presentation.graph δ.diagram.connected
    (rayInjective_unique_incident δ hi) e₀

/-- Any nonempty ray-injective connected ground diagram has literally
    one indexed edge, not merely a list of equal edge identities. -/
theorem nonempty_rayInjective_edgeCount_one
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.edgeCount = 1 := by
  have all := nonempty_rayInjective_has_only_one_edge δ hi e₀
  have hn : 0 < δ.diagram.presentation.graph.edgeCount :=
    Nat.zero_lt_of_lt e₀.isLt
  by_cases hb : δ.diagram.presentation.graph.edgeCount ≤ 1
  · omega
  · have htwo : 1 < δ.diagram.presentation.graph.edgeCount := by omega
    let eZero : Fin δ.diagram.presentation.graph.edgeCount :=
      ⟨0, hn⟩
    let eOne : Fin δ.diagram.presentation.graph.edgeCount :=
      ⟨1, htwo⟩
    have heq : eZero = eOne :=
      (all eZero).trans (all eOne).symm
    have hh := congrArg Fin.val heq
    have : (0 : Nat) = 1 := hh
    omega

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
