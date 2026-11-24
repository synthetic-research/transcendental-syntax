import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.ExecutionLinkPaths

/-!
# Probe (#58, C3, track C): the classes of a forest with solvable links

Research probe, never merged. General facts about the correct saturated classes of a raw
constellation `R` for a selection `B`, when `R` has bounded support, at most one partner per ray
for `B`, an acyclic dependency graph for `B` (`D[R; B]` a forest), and one substitution per star
solving every link for `B` (`RawConstellation.LinksSolvedBySubstitutions`). Nothing here is about
the localised stellar model.

- **Every star lies in exactly one class** (`TreeExecution.classOf`, `TreeExecution.classOf_hasVertexAt`,
  `TreeExecution.eq_classOf`): the class of its component, through the colour erasure of the rays
  with no partner (#292), where #207's uniqueness for tree components applies.
- **Two stars have one class exactly when they are linked** (`TreeExecution.classOf_eq_iff`), and
  every class is the class of a star (`TreeExecution.exists_eq_classOf`). So the classes are the
  components for `B`, singleton components included.
- **Inside a class** (`TreeExecution.onRaw_vertex_injective`, `TreeExecution.exists_vertex_of_reach`):
  its representative on `R` has exactly one vertex at each star of the component.
- **The free ports of a class are the rays with no partner** (`TreeExecution.freePort_iff`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-! ## Classes along the colour erasure -/

section Across

variable {R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **A class at a star moves across a link-for-link correspondence**, with its star: the
representative moved across keeps its vertex labels. -/
theorem hasVertexAt_across (h : R.LinkCorrespondence R' S S')
    {c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} {j : Nat} (hc : c.HasVertexAt j) :
    (c.across h).HasVertexAt j := by
  obtain ⟨v, hv⟩ := hc.of_class (presentedDiagramOver c.onRaw) c.onRaw_class
  exact ⟨presentedDiagramOver (c.onRaw.across h), rfl, v, hv⟩

end Across

/-! ## A class's representative -/

section Representative

/-- The representative of a class on `R` is correct, and saturated as no free port is linkable. -/
theorem onRaw_facts (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (∃ θ : Fin d.onRaw.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin d.onRaw.presentation.graph.vertexCount),
      ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver d.onRaw).underlyingEquation e)) ∧
    ∀ q, ¬ PortIncident (presentedDiagramOver d.onRaw) q →
      ¬ (presentedDiagramOver d.onRaw).Linkable q :=
  ⟨d.onRaw_correct,
    (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated⟩

/-- **A class's representative has a vertex at every star its stars reach.** -/
theorem exists_vertex_of_reach (hone : R.AtMostOnePartner B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount} {j : Nat}
    (hj : R.LinkReach B (d.onRaw.presentation.map.vertex v) j) :
    ∃ w, d.onRaw.presentation.map.vertex w = j := by
  obtain ⟨⟨θ, hθ⟩, hsat⟩ := onRaw_facts d
  exact PresentedDiagram.exists_vertex_of_reach hone d.onRaw hθ hsat rfl hj

/-- **The stars of a class's representative reach each other.** -/
theorem linkReach_of_vertices (hN : R.SupportBelow N)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v w : Fin d.onRaw.presentation.graph.vertexCount) :
    R.LinkReach B (d.onRaw.presentation.map.vertex v) (d.onRaw.presentation.map.vertex w) :=
  (R.mem_component.mp (R.mem_component_of_vertex hN d.onRaw (v₀ := v) rfl w)).2.2

/-- **A class's representative on `R` uses each star once** (#151's forest lemma). -/
theorem onRaw_vertex_injective (hacyc : DependencyAcyclic R B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    Function.Injective d.onRaw.presentation.map.vertex :=
  (presentedDiagramOver d.onRaw).vertex_injective_of_acyclic hacyc d.onRaw_rayInjective

end Representative

/-! ## The class of a star -/

/-- **The tree hypotheses of C1**, for the selection `B`: bounded support, at most one partner per
ray, an acyclic dependency graph (each component a tree), and one substitution per star solving
every link (the components' links jointly solvable; a substitution is per star, so solving each
component on its own is the same). -/
structure SolvableForest (R : RawConstellation σ) (B : Bool → Nat → Prop) (N : Nat) : Prop where
  support : R.SupportBelow N
  partner : R.AtMostOnePartner B
  acyclic : DependencyAcyclic R B
  solvable : ∃ κ : Nat → Nat → Term σ, R.LinksSolvedBySubstitutions B κ

section Classes

variable (H : SolvableForest R B N)

/-- The colour erasure of the rays with no partner, and its correspondence with `R`. -/
theorem hcE : R.LinkCorrespondence (R.eraseUnlinked B) B B :=
  RawConstellation.linkCorrespondence_eraseUnlinked

/-- Every diagram of the colour erasure is correct. -/
theorem SolvableForest.erasedCorrect (H : SolvableForest R B N) :
    (R.eraseUnlinked B).DiagramsCorrect B :=
  H.solvable.elim fun _ hκ => RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect
    hκ.eraseUnlinked

/-- A star of `R` is a star of its colour erasure. -/
def toErased (o : R.Occurrence) : (R.eraseUnlinked B).Occurrence :=
  ⟨o.val, RawConstellation.occurs_of_shape (hcE (R := R) (B := B)).shape o.property⟩

/-- **The class of a star**: the class of its component in the colour erasure of the rays with no
partner (which has unique partners), moved back to `R`. -/
noncomputable def classOf (o : R.Occurrence) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B :=
  ((R.eraseUnlinked B).componentClassOf (RawConstellation.SupportBelow.eraseUnlinked H.support)
    (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner) H.erasedCorrect (toErased o)).across
    (hcE (R := R) (B := B)).symm

/-- **The class of a star has a vertex at it.** -/
theorem classOf_hasVertexAt (o : R.Occurrence) : (classOf H o).HasVertexAt o.val :=
  hasVertexAt_across _ (((R.eraseUnlinked B).componentClassOf_hasVertexAt_iff
    (RawConstellation.SupportBelow.eraseUnlinked H.support)
    (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner) H.erasedCorrect
    (toErased o)).mpr
    ((R.eraseUnlinked B).self_mem_component (RawConstellation.SupportBelow.eraseUnlinked H.support) (toErased o).property))

/-- **A class with a vertex at a star is the class of that star** (#207's uniqueness for tree
components, in the colour erasure). -/
theorem eq_classOf {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B} {o : R.Occurrence}
    (hd : d.HasVertexAt o.val) : d = classOf H o := by
  have hacycE : DependencyAcyclic (R.eraseUnlinked B) B :=
    DependencyAcyclic.of_linkCorrespondence (hcE (R := R) (B := B)).symm H.acyclic
  have h := (hacycE.treeComponent N (toErased o).val).eq_componentClassOf (o := toErased o)
    (RawConstellation.SupportBelow.eraseUnlinked H.support) (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner) H.erasedCorrect
    (hasVertexAt_across (hcE (R := R) (B := B)) hd)
  calc d = (d.across (hcE (R := R) (B := B))).across (hcE (R := R) (B := B)).symm :=
        (RayInjectiveCorrectSaturatedDiagram.across_across _ d).symm
    _ = classOf H o := by rw [h]; rfl

/-- **Two stars have one class exactly when they are linked**: the classes are the components
for `B`. -/
theorem classOf_eq_iff (o o' : R.Occurrence) :
    classOf H o = classOf H o' ↔ R.LinkReach B o.val o'.val := by
  constructor
  · intro h
    have h₁ := classOf_hasVertexAt H o
    have h₂ := classOf_hasVertexAt H o'
    rw [← h] at h₂
    obtain ⟨v, hv⟩ : ∃ v, (classOf H o).onRaw.presentation.map.vertex v = o.val :=
      h₁.of_class (presentedDiagramOver (classOf H o).onRaw) (classOf H o).onRaw_class
    obtain ⟨w, hw⟩ : ∃ w, (classOf H o).onRaw.presentation.map.vertex w = o'.val :=
      h₂.of_class (presentedDiagramOver (classOf H o).onRaw) (classOf H o).onRaw_class
    have := linkReach_of_vertices H.support (classOf H o) v w
    rwa [hv, hw] at this
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, (classOf H o).onRaw.presentation.map.vertex v = o.val :=
      (classOf_hasVertexAt H o).of_class (presentedDiagramOver (classOf H o).onRaw)
        (classOf H o).onRaw_class
    obtain ⟨w, hw⟩ := exists_vertex_of_reach H.partner (classOf H o) (v := v) (hv ▸ h)
    exact eq_classOf H ⟨presentedDiagramOver (classOf H o).onRaw, (classOf H o).onRaw_class, w, hw⟩

/-- **Every class is the class of a star**: the label of any vertex of its representative. -/
theorem exists_eq_classOf (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    ∃ o : R.Occurrence, d = classOf H o := by
  let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  refine ⟨⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩, ?_⟩
  exact eq_classOf H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, v, rfl⟩

/-- **The vertex of a star** in its class's representative. -/
noncomputable def vertexOf (o : R.Occurrence) : Fin (classOf H o).onRaw.presentation.graph.vertexCount :=
  Classical.choose ((classOf_hasVertexAt H o).of_class (presentedDiagramOver (classOf H o).onRaw)
    (classOf H o).onRaw_class)

theorem vertexOf_spec (o : R.Occurrence) :
    (classOf H o).onRaw.presentation.map.vertex (vertexOf H o) = o.val :=
  Classical.choose_spec ((classOf_hasVertexAt H o).of_class
    (presentedDiagramOver (classOf H o).onRaw) (classOf H o).onRaw_class)

/-- **A vertex at a star is that star's vertex**, in that star's class: any function of a class
and one of its vertices takes the same value. -/
theorem eq_vertexOf {β : Type} (F : (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) →
      Fin d.onRaw.presentation.graph.vertexCount → β)
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {w : Fin d.onRaw.presentation.graph.vertexCount} {o : R.Occurrence}
    (hw : d.onRaw.presentation.map.vertex w = o.val) :
    F d w = F (classOf H o) (vertexOf H o) := by
  have hd : d = classOf H o := eq_classOf H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, w, hw⟩
  subst hd
  rw [onRaw_vertex_injective H.acyclic _ (hw.trans (vertexOf_spec H o).symm)]

end Classes

/-! ## Free ports -/

section FreePorts

/-- **A port of a class's representative is free exactly when its ray has no partner**: a ray
with a partner is used by an edge, since the diagram is saturated, and a ray used by an edge has a
partner, the ray at the edge's other end. -/
theorem freePort_iff (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount}
    (r : IndexedRay R (d.onRaw.presentation.map.vertex v)) :
    FreePort (presentedDiagramOver d.onRaw) ⟨v, r.index.val⟩ ↔
      ∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value := by
  obtain ⟨⟨θ, hθ⟩, hsat⟩ := onRaw_facts d
  constructor
  · rintro ⟨-, hinc⟩ j s hd
    exact hinc (d.onRaw.portIncident_of_dual hsat r s hd)
  · intro h
    refine ⟨portAvailable_of_ray (presentedDiagramOver d.onRaw) _ r rfl, fun hinc => ?_⟩
    obtain ⟨w, s, hd, -⟩ := d.onRaw.exists_edge_of_portIncident hθ r hinc
    exact h _ s (hd.elim id Dual.symm)

end FreePorts

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
