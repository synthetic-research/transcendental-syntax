import Calibration.ExecutionMultiplicity

/-!
# Thesis §52.3 on the template-simple domain

A calibration of ES2022 Def 2.16 read with ray ports per template
(`SourceDiagram.templateSimple`), on the constellation of thesis §52.3,
`[X, +c(X)] + [−c(X)] + [−c(X)]`. The argument is #67's, which proves the same
census on the ground instance `[a, +c] + [−c] + [−c]`; here it uses the fixture
of `ExecutionMultiplicity`.

Three admissibility domains give three answers for this constellation:
- **ray-injective** diagrams, the execution's domain, with the incidence
  condition of ES2020 Def 18 and thesis §49.16: two correct saturated classes,
  as the thesis prints (`ExecutionMultiplicity.printed_example`);
- **template-simple** diagrams, Def 2.16 read with ports per template: one,
  the fan's class (this module);
- **occurrence-simple** diagrams alone, Def 2.16 read with ports per
  occurrence: saturation degenerates, since no class with a link is saturated
  (`not_structurallySaturated_of_edge`).

So two against one comes from the choice of domain, not from the reading of
the ports alone. On the template-simple domain:

- **At most one link of each kind.** Every link joins the centre's `+c(X)` to
  the `−c(X)` of one of the two `[−c(X)]` (`templatePorts`). So in a
  template-simple diagram two links to the same `[−c(X)]` are equal
  (`negativeTemplate_injective`), and there are at most two links
  (`edgeCount_le_two`).
- **The fan.** A template-simple diagram with two links is the fan, both
  `[−c(X)]` on the centre's `+c(X)` (`fan_of_two_links`).
- **One saturated class.** The fan's class is the only template-simple
  saturated class (`templateSimpleSaturated_iff`): diagrams with fewer links
  embed in a larger template-simple diagram that does not embed back.
- **Output `[X]`, once among the class outputs.** The fan is correct, and every
  representative and every principal solution of its class give output `[X]`
  up to a variant (`fan_output_variant`). This is #120's independence of the
  representative and the principal solution, on the symbolic constellation;
  #120's ground statement is not specialised here.

The counts are of classes and their outputs. The outputs are not reified into
`RawStar`s, and the execution is not built as a constellation (#135), so
nothing here is an equation `Ex(Φ) = [X]` in the published codomain.

The fan is not ray-injective (`fan_not_rayInjective`): the centre's `+c(X)`
carries both links. This calibrates the template reading of Def 2.16; it is not
a competing definition of the execution (#135).
-/

namespace TranscendentalSyntax.SourceStellar.TemplateSimpleCensus

open ExecutionMultiplicity

/-- A class is **template-simple saturated** when it is template-simple and
every template-simple class that extends it extends back: ES2022 Def 2.19 on the
template-simple domain. -/
def TemplateSimpleSaturated {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (d : SourceDiagram Ψ A) : Prop :=
  d.templateSimple ∧
    ∀ e : SourceDiagram Ψ A, e.templateSimple → SourceExtension d e → SourceExtension e d

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by omega))

private theorem fin_three_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  have hv := v.isLt
  have h : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-! ## The fan -/

/-- The fan's graph: the centre at vertex 0, linked by edge 0 to vertex 1 and by
edge 1 to vertex 2. -/
def fanGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
  target := fun e => if e.val = 0 then 1 else 2

private theorem fanGraph_connected : fanGraph.Connected := by
  have toCentre : ∀ v : Fin 3, FiniteMultigraph.Walk fanGraph v (0 : Fin 3) := by
    intro v
    rcases fin_three_cases v with h | h | h <;> subst v
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (toCentre u).trans (toCentre v).symm⟩

/-- Vertex `v` is labelled by the star at index `v`; edge 0 is the link to the
`[−c(X)]` at index 1, and edge 1 the link to the one at index 2. -/
def fanMap : GraphHomomorphism Φ C fanGraph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    rcases fin_three_cases v with h | h | h <;> subst v <;> simp [Occurs, Φ]
  edge := fun e => if e.val = 0 then link true else link false
  preservesSource := by
    intro e
    rcases fin_two_cases e with h | h <;> subst e <;> rfl
  preservesTarget := by
    intro e
    rcases fin_two_cases e with h | h <;> subst e <;> rfl

private def fanPresentation : DiagramPresentation Φ C := ⟨fanGraph, fanMap⟩

private theorem fanPresentation_templateSimple : TemplateSimpleRayLinks fanPresentation := by
  unfold TemplateSimpleRayLinks
  decide

private def fanPresented : PresentedDiagram Φ C where
  presentation := fanPresentation
  connected := fanGraph_connected
  rayLinksSimple :=
    templateSimple_implies_occurrenceSimple fanPresentation fanPresentation_templateSimple

/-- **The fan**: both `[−c(X)]` linked to the centre's `+c(X)`. -/
def fan : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver fanPresented

/-- The fan's class. -/
def fanClass : SourceDiagram (quotientOfRaw Φ) C :=
  sourceDiagramOf fan

theorem fanClass_templateSimple : fanClass.templateSimple :=
  fanPresentation_templateSimple

/-- The fan is not ray-injective: the centre's `+c(X)` carries both links. -/
theorem fan_not_rayInjective : ¬ DiagramRayInjective fan := by
  intro h
  have := h ⟨(0 : Fin 3), 1⟩ (0 : Fin 2) (1 : Fin 2) (Or.inl rfl) (Or.inl rfl)
  exact absurd (congrArg Fin.val this) (by decide)

/-! ## Links read per template -/

/-- The index of the `[−c(X)]` at an edge's negative end: 1 or 2. -/
def negativeTemplate (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) : Nat :=
  if δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0 then
    δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e)
  else δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e)

/-- One end of every edge is at the centre, the other at a `[−c(X)]`. -/
private theorem end_labels (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0 ∧
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e) ≠ 0) ∨
    (δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) ≠ 0 ∧
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e) = 0) := by
  have hs := δ.diagram.presentation.map.preservesSource e
  have ht := δ.diagram.presentation.map.preservesTarget e
  rw [← hs, ← ht]
  exact edge_has_positive_and_negative δ e

theorem negativeTemplate_cases (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    negativeTemplate δ e = 1 ∨ negativeTemplate δ e = 2 := by
  unfold negativeTemplate
  rcases end_labels δ e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0]
    rcases vertex_label_three δ (δ.diagram.presentation.graph.target e) with h | h | h
    · exact absurd h h1
    · exact Or.inl h
    · exact Or.inr h
  · rw [ite_eq_right h0]
    rcases vertex_label_three δ (δ.diagram.presentation.graph.source e) with h | h | h
    · exact absurd h h0
    · exact Or.inl h
    · exact Or.inr h

/-- **Every link joins the centre's `+c(X)` to a `−c(X)`**: its template ports are
`(0, 1)` and `(negativeTemplate, 0)`. -/
theorem templatePorts (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e)
      ⟨0, 1⟩ ⟨negativeTemplate δ e, 0⟩ := by
  have hpos := linked_positions_unique δ e
  change SameUndirectedLink
    (⟨δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e),
      (δ.diagram.presentation.leftPort e).position⟩ : TemplateRayPort)
    ⟨δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e),
      (δ.diagram.presentation.rightPort e).position⟩ _ _
  rw [hpos.1, hpos.2]
  unfold negativeTemplate chosenPosition
  rcases end_labels δ e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h1, h0]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, h1]
    exact Or.inr ⟨rfl, rfl⟩

/-- **At most one link of each kind.** In a template-simple diagram, two links
to the same `[−c(X)]` are equal. -/
theorem negativeTemplate_injective (δ : DiagramOver (quotientOfRaw Φ) C)
    (hδ : TemplateSimpleRayLinks δ.diagram.presentation)
    {e f : Fin δ.diagram.presentation.graph.edgeCount}
    (h : negativeTemplate δ e = negativeTemplate δ f) : e = f := by
  apply Classical.byContradiction
  intro hne
  apply hδ.2 e f hne
  have k := (templatePorts δ f).symm
  rw [← h] at k
  exact (templatePorts δ e).trans k

/-- So a template-simple diagram has at most two links. -/
theorem edgeCount_le_two (δ : DiagramOver (quotientOfRaw Φ) C)
    (hδ : TemplateSimpleRayLinks δ.diagram.presentation) :
    δ.diagram.presentation.graph.edgeCount ≤ 2 := by
  apply Classical.byContradiction
  intro hlt
  have h3 : 2 < δ.diagram.presentation.graph.edgeCount := by omega
  let e0 : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  let e1 : Fin δ.diagram.presentation.graph.edgeCount := ⟨1, by omega⟩
  let e2 : Fin δ.diagram.presentation.graph.edgeCount := ⟨2, h3⟩
  have d01 : e0 ≠ e1 := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have d02 : e0 ≠ e2 := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  have d12 : e1 ≠ e2 := fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)
  rcases negativeTemplate_cases δ e0 with a | a <;>
    rcases negativeTemplate_cases δ e1 with b | b <;>
    rcases negativeTemplate_cases δ e2 with c | c
  all_goals first
    | exact d01 (negativeTemplate_injective δ hδ (a.trans b.symm))
    | exact d02 (negativeTemplate_injective δ hδ (a.trans c.symm))
    | exact d12 (negativeTemplate_injective δ hδ (b.trans c.symm))

/-- An edge's end at the centre. -/
def positiveEnd (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    Fin δ.diagram.presentation.graph.vertexCount :=
  if δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0 then
    δ.diagram.presentation.graph.source e
  else δ.diagram.presentation.graph.target e

/-- An edge's end at a `[−c(X)]`. -/
def negativeEnd (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    Fin δ.diagram.presentation.graph.vertexCount :=
  if δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0 then
    δ.diagram.presentation.graph.target e
  else δ.diagram.presentation.graph.source e

private theorem label_positiveEnd (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.map.vertex (positiveEnd δ e) = 0 := by
  unfold positiveEnd
  rcases end_labels δ e with ⟨h0, -⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0]
    exact h0
  · rw [ite_eq_right h0]
    exact h1

private theorem label_negativeEnd (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.map.vertex (negativeEnd δ e) = negativeTemplate δ e := by
  unfold negativeEnd negativeTemplate
  by_cases h0 : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]

private theorem positiveEnd_ne_negativeEnd (δ : DiagramOver (quotientOfRaw Φ) C)
    (e f : Fin δ.diagram.presentation.graph.edgeCount) :
    positiveEnd δ e ≠ negativeEnd δ f := by
  intro h
  have k := (label_positiveEnd δ e).symm.trans ((congrArg _ h).trans (label_negativeEnd δ f))
  rcases negativeTemplate_cases δ f with c | c <;> rw [c] at k <;> exact absurd k (by decide)

/-- The two ends of an edge are its positive and its negative end. -/
private theorem ends (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (δ.diagram.presentation.graph.source e = positiveEnd δ e ∧
        δ.diagram.presentation.graph.target e = negativeEnd δ e) ∨
      (δ.diagram.presentation.graph.source e = negativeEnd δ e ∧
        δ.diagram.presentation.graph.target e = positiveEnd δ e) := by
  unfold positiveEnd negativeEnd
  by_cases h0 : δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e) = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact Or.inr ⟨rfl, rfl⟩

/-- An edge's ports: the centre's `+c(X)` at position 1, and the `−c(X)` at
position 0. -/
private theorem ends_ports (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink
      (⟨positiveEnd δ e, 1⟩ : RayPort δ.diagram.presentation.graph)
      (⟨negativeEnd δ e, 0⟩ : RayPort δ.diagram.presentation.graph)
      (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e) := by
  unfold positiveEnd negativeEnd
  rcases end_labels δ e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact ports_of_positive_source δ e h0 h1
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact ports_of_positive_target δ e h0 h1

/-! ## The fan is the only template-simple diagram with two links -/

/-- A diagram with two links of different kinds, on one centre, and no other
vertex, is the fan. -/
private theorem fan_iso_of (δ : DiagramOver (quotientOfRaw Φ) C)
    (one two : Fin δ.diagram.presentation.graph.edgeCount)
    (hone : negativeTemplate δ one = 1) (htwo : negativeTemplate δ two = 2)
    (hcentre : positiveEnd δ two = positiveEnd δ one)
    (hedges : ∀ e, e = one ∨ e = two)
    (hvertices : ∀ v, v = positiveEnd δ one ∨ v = negativeEnd δ one ∨ v = negativeEnd δ two) :
    Nonempty (DiagramOverIsomorphism fan δ) := by
  have hne : one ≠ two := fun h => by rw [h, htwo] at hone; exact absurd hone (by decide)
  have hneg : negativeEnd δ one ≠ negativeEnd δ two := by
    intro h
    have k := (label_negativeEnd δ one).symm.trans ((congrArg _ h).trans (label_negativeEnd δ two))
    rw [hone, htwo] at k
    exact absurd k (by decide)
  let vIso := IndexBijection.ofThree (positiveEnd δ one) (negativeEnd δ one)
    (negativeEnd δ two) (positiveEnd_ne_negativeEnd δ one one)
    (positiveEnd_ne_negativeEnd δ one two) hneg hvertices
  let eIso := IndexBijection.ofTwo one two hne hedges
  refine ⟨{ vertex := vIso, edge := eIso, starLabel := ?_, rayLink := ?_ }⟩
  · intro v
    rcases fin_three_cases v with h | h | h <;> subst v
    · exact (label_positiveEnd δ one).symm
    · exact ((label_negativeEnd δ one).trans hone).symm
    · exact ((label_negativeEnd δ two).trans htwo).symm
  · intro e
    rcases fin_two_cases e with h | h <;> subst e
    · exact ends_ports δ one
    · change SameUndirectedLink
        (⟨positiveEnd δ one, 1⟩ : RayPort δ.diagram.presentation.graph)
        ⟨negativeEnd δ two, 0⟩ _ _
      rw [← hcentre]
      exact ends_ports δ two

/-- **A template-simple diagram with two links is the fan.** Its links have
different kinds; connectivity puts their positive ends on one centre; and no
other vertex is reachable. -/
theorem fan_of_two_links (δ : DiagramOver (quotientOfRaw Φ) C)
    (hδ : TemplateSimpleRayLinks δ.diagram.presentation)
    (h2 : δ.diagram.presentation.graph.edgeCount = 2) :
    Nonempty (DiagramOverIsomorphism fan δ) := by
  have hconn := δ.diagram.connected
  let e0 : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, by omega⟩
  let e1 : Fin δ.diagram.presentation.graph.edgeCount := ⟨1, by omega⟩
  have hne : e0 ≠ e1 := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have hkinds : negativeTemplate δ e0 ≠ negativeTemplate δ e1 :=
    fun h => hne (negativeTemplate_injective δ hδ h)
  have hedges : ∀ e : Fin δ.diagram.presentation.graph.edgeCount, e = e0 ∨ e = e1 := by
    intro e
    have he := e.isLt
    rcases Nat.lt_or_ge e.val 1 with h | h
    · exact Or.inl (Fin.ext (by change e.val = 0; omega))
    · exact Or.inr (Fin.ext (by change e.val = 1; omega))
  have hnegs : negativeEnd δ e0 ≠ negativeEnd δ e1 := by
    intro h
    exact hkinds ((label_negativeEnd δ e0).symm.trans
      ((congrArg _ h).trans (label_negativeEnd δ e1)))
  -- The positive ends coincide: otherwise the first link's ends would be a
  -- component of their own.
  have hcentre : positiveEnd δ e1 = positiveEnd δ e0 := by
    apply Classical.byContradiction
    intro hp
    have hS := hconn.forall_of_closed
      (fun v => v = positiveEnd δ e0 ∨ v = negativeEnd δ e0)
      (positiveEnd δ e0) (Or.inl rfl) (fun e => ?_) (positiveEnd δ e1)
    · rcases hS with h | h
      · exact hp h
      · exact positiveEnd_ne_negativeEnd δ e1 e0 h
    · rcases hedges e with h | h <;> subst e
      · rcases ends δ e0 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;> simp
      · have hp' : ¬ (positiveEnd δ e1 = positiveEnd δ e0 ∨
            positiveEnd δ e1 = negativeEnd δ e0) := by
          rintro (h | h)
          · exact hp h
          · exact positiveEnd_ne_negativeEnd δ e1 e0 h
        have hn' : ¬ (negativeEnd δ e1 = positiveEnd δ e0 ∨
            negativeEnd δ e1 = negativeEnd δ e0) := by
          rintro (h | h)
          · exact positiveEnd_ne_negativeEnd δ e0 e1 h.symm
          · exact hnegs h.symm
        rcases ends δ e1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht]
        · exact ⟨fun h => absurd h hp', fun h => absurd h hn'⟩
        · exact ⟨fun h => absurd h hn', fun h => absurd h hp'⟩
  -- Every vertex is one of the three ends.
  have hvertices : ∀ v, v = positiveEnd δ e0 ∨ v = negativeEnd δ e0 ∨ v = negativeEnd δ e1 := by
    refine hconn.forall_of_closed _ (positiveEnd δ e0) (Or.inl rfl) (fun e => ?_)
    rcases hedges e with h | h <;> subst e
    · rcases ends δ e0 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;> simp
    · rcases ends δ e1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht, hcentre] <;> simp
  rcases negativeTemplate_cases δ e0 with h0 | h0
  · have h1 : negativeTemplate δ e1 = 2 := by
      rcases negativeTemplate_cases δ e1 with h | h
      · exact absurd (h0.trans h.symm) hkinds
      · exact h
    exact fan_iso_of δ e0 e1 h0 h1 hcentre hedges hvertices
  · have h1 : negativeTemplate δ e1 = 1 := by
      rcases negativeTemplate_cases δ e1 with h | h
      · exact h
      · exact absurd (h0.trans h.symm) hkinds
    refine fan_iso_of δ e1 e0 h1 h0 hcentre.symm (fun e => (hedges e).symm) (fun v => ?_)
    rcases hvertices v with h | h | h
    · exact Or.inl (h.trans hcentre.symm)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-! ## One saturated class -/

/-- The fan's class is template-simple saturated: a template-simple diagram
extending the fan has at most two links, so the embedding takes every link,
and it is an isomorphism (`incidence_complete_embedding_is_iso`). -/
theorem fan_templateSimpleSaturated : TemplateSimpleSaturated fanClass := by
  refine ⟨fanClass_templateSimple, fun e he hext => ?_⟩
  induction e using Quotient.ind with
  | _ ε =>
    obtain ⟨f⟩ := sourceExtension_all_presentations hext fan ε rfl rfl
    have hle := edgeCount_le_two ε he
    have hcover : ∀ e' : Fin ε.diagram.presentation.graph.edgeCount,
        ∃ t, f.edge.forward t = e' := by
      intro e'
      have hdiff : f.edge.forward (0 : Fin 2) ≠ f.edge.forward (1 : Fin 2) := fun h =>
        (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (f.edge.injective h))
      have h0 := (f.edge.forward (0 : Fin 2)).isLt
      have h1 := (f.edge.forward (1 : Fin 2)).isLt
      have he' := e'.isLt
      have hvals : (f.edge.forward (0 : Fin 2)).val ≠ (f.edge.forward (1 : Fin 2)).val :=
        fun h => hdiff (Fin.ext h)
      rcases Nat.lt_or_ge e'.val 1 with h | h
      · by_cases hz : (f.edge.forward (0 : Fin 2)).val = 0
        · exact ⟨(0 : Fin 2), Fin.ext (by omega)⟩
        · exact ⟨(1 : Fin 2), Fin.ext (by omega)⟩
      · by_cases hz : (f.edge.forward (0 : Fin 2)).val = 1
        · exact ⟨(0 : Fin 2), Fin.ext (by omega)⟩
        · exact ⟨(1 : Fin 2), Fin.ext (by omega)⟩
    obtain ⟨i⟩ := incidence_complete_embedding_is_iso f (fun _ e' _ => hcover e')
      (fun _ e' _ => hcover e')
    have hclass : fanClass = sourceDiagramOf ε := sourceDiagram_eq_of_iso i
    change SourceExtension (sourceDiagramOf ε) fanClass
    rw [← hclass]
    exact sourceExtension_refl _

/-- Each one-link diagram embeds in the fan, as the link of its kind. -/
private def chosenEmbedding (first : Bool) : DiagramEmbedding (diagram first) fan where
  vertex := {
    forward := fun v => if v.val = 0 then (0 : Fin 3) else if first then (1 : Fin 3) else (2 : Fin 3)
    injective := by
      intro v w h
      rcases fin_two_cases v with hv | hv <;> rcases fin_two_cases w with hw | hw <;>
        subst v <;> subst w
      all_goals first
        | rfl
        | (cases first <;> exact absurd (congrArg Fin.val h) (by decide)) }
  edge := {
    forward := fun _ => if first then (0 : Fin 2) else (1 : Fin 2)
    injective := by
      intro e f _
      apply Fin.ext
      have he := e.isLt
      have hf := f.isLt
      change e.val < 1 at he
      change f.val < 1 at hf
      omega }
  starLabel := by
    intro v
    rcases fin_two_cases v with h | h <;> subst v <;> cases first <;> rfl
  rayLink := by
    intro e
    obtain ⟨k, hk⟩ := e
    obtain rfl : k = 0 := by change k < 1 at hk; omega
    cases first <;> exact Or.inl ⟨rfl, rfl⟩

private theorem chosen_templateSimple (first : Bool) : (chosenDiagram first).templateSimple := by
  change TemplateSimpleRayLinks (diagram first).diagram.presentation
  unfold TemplateSimpleRayLinks
  cases first <;> decide

/-- Below two links, a template-simple class is not saturated: it embeds in a
larger template-simple class that does not embed back. -/
private theorem not_saturated_of_lt_two (δ : DiagramOver (quotientOfRaw Φ) C)
    (hlt : δ.diagram.presentation.graph.edgeCount < 2) :
    ¬ TemplateSimpleSaturated (sourceDiagramOf δ) := by
  rintro ⟨-, hsat⟩
  rcases Nat.lt_or_ge δ.diagram.presentation.graph.edgeCount 1 with h0 | h1
  · have hz : δ.diagram.presentation.graph.edgeCount = 0 := by omega
    obtain ⟨first, hext⟩ := zeroEdge_embeds_in_chosen δ hz
    exact zeroEdge_no_reverse δ hz first (hsat _ (chosen_templateSimple first) hext)
  · have hone : δ.diagram.presentation.graph.edgeCount = 1 := by omega
    have hi : DiagramRayInjective δ := by
      intro p e f _ _
      apply Fin.ext
      have he := e.isLt
      have hf := f.isLt
      omega
    have hback : ∀ first, sourceDiagramOf δ = chosenDiagram first → False := by
      intro first hclass
      rw [hclass] at hsat
      have hext : SourceExtension (chosenDiagram first) fanClass :=
        ⟨diagram first, fan, rfl, rfl, ⟨chosenEmbedding first⟩⟩
      obtain ⟨f⟩ := sourceExtension_all_presentations
        (hsat fanClass fanClass_templateSimple hext) fan (diagram first) rfl rfl
      have hsame : f.edge.forward (0 : Fin 2) = f.edge.forward (1 : Fin 2) := Fin.ext (by
        have h0 := (f.edge.forward (0 : Fin 2)).isLt
        have h1 := (f.edge.forward (1 : Fin 2)).isLt
        change (f.edge.forward (0 : Fin 2)).val < 1 at h0
        change (f.edge.forward (1 : Fin 2)).val < 1 at h1
        omega)
      exact (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (f.edge.injective hsame))
    rcases any_nonempty_rayInjective_is_chosen δ hi ⟨0, by omega⟩ with h | h
    · exact hback true h
    · exact hback false h

/-- **The template reading has one saturated class: the fan's.** -/
theorem templateSimpleSaturated_iff (d : SourceDiagram (quotientOfRaw Φ) C) :
    TemplateSimpleSaturated d ↔ d = fanClass := by
  constructor
  · intro hd
    induction d using Quotient.ind with
    | _ δ =>
      have hδ : TemplateSimpleRayLinks δ.diagram.presentation := hd.1
      have hle := edgeCount_le_two δ hδ
      by_cases h2 : δ.diagram.presentation.graph.edgeCount = 2
      · obtain ⟨i⟩ := fan_of_two_links δ hδ h2
        exact (sourceDiagram_eq_of_iso i).symm
      · exact absurd hd (not_saturated_of_lt_two δ (by omega))
  · rintro rfl
    exact fan_templateSimpleSaturated

/-! ## The fan's output -/

private def fanSubstitution : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x => if x = 0 ∧ (v = 1 ∨ v = 2) then .var 0 0 else .var v x

/-- The fan's equations are `c(X₀) = c(X₁)` and `c(X₀) = c(X₂)`. -/
private theorem fan_satisfied_iff
    (η : Fin 3 → Nat → ScopedTerm σ (Fin 3)) :
    (∀ e, ScopedEquation.Satisfied η (fan.underlyingEquation e)) ↔
      η 0 0 = η 1 0 ∧ η 0 0 = η 2 0 := by
  have side : ∀ (v w : Fin 3), (ScopedTerm.app (Head.plain 0 : Head σ)
      (fun _ => η v 0) = ScopedTerm.app (Head.plain 0 : Head σ) (fun _ => η w 0)) ↔
      η v 0 = η w 0 := by
    intro v w
    constructor
    · intro h
      exact congrFun (eq_of_heq (ScopedTerm.app.inj h).2) (0 : Fin 1)
    · intro h
      rw [h]
  constructor
  · intro h
    exact ⟨(side 0 1).mp (h (0 : Fin 2)), (side 0 2).mp (h (1 : Fin 2))⟩
  · rintro ⟨h1, h2⟩ e
    rcases fin_two_cases e with he | he <;> subst e
    · exact (side 0 1).mpr h1
    · exact (side 0 2).mpr h2

/-- A principal solution of the fan: it identifies the three `X`. -/
def fanPrincipal : fan.PrincipalProblemSolution where
  substitution := fanSubstitution
  solves := (fan_satisfied_iff fanSubstitution).mpr ⟨rfl, rfl⟩
  principal := by
    intro η hη
    obtain ⟨h1, h2⟩ := (fan_satisfied_iff η).mp hη
    refine ⟨η, fun v x => ?_⟩
    change η v x = ScopedTerm.subst η (fanSubstitution v x)
    by_cases h : x = 0 ∧ (v = (1 : Fin 3) ∨ v = (2 : Fin 3))
    · obtain ⟨rfl, hv | hv⟩ := h
      · subst v
        exact h1.symm
      · subst v
        exact h2.symm
    · have hu : fanSubstitution v x = ScopedTerm.var v x := by
        unfold fanSubstitution
        split
        · rename_i hh
          exact absurd hh h
        · rfl
      rw [hu]
      rfl

theorem fan_correct2022 : fan.correct2022 :=
  ⟨fanPrincipal.substitution, fanPrincipal.solves⟩

/-- The centre's `X` is the fan's only free ray. -/
private theorem fan_onlyFree (p : RayPort fan.diagram.presentation.graph)
    (hp : FreePort fan p) : p = ⟨(0 : Fin 3), 0⟩ := by
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  rcases p with ⟨v, k⟩
  change k < s.1 at hlt
  rcases fin_three_cases v with hv | hv | hv <;> subst v
  · have hn : s.1 = 2 := by
      change (quotientOfRaw Φ) 0 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk <;> subst k
    · rfl
    · exact False.elim (hnot ⟨(0 : Fin 2), Or.inl rfl⟩)
  · have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) 1 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    obtain rfl : k = 0 := by omega
    exact False.elim (hnot ⟨(0 : Fin 2), Or.inr rfl⟩)
  · have hn : s.1 = 1 := by
      change (quotientOfRaw Φ) 2 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    obtain rfl : k = 0 := by omega
    exact False.elim (hnot ⟨(1 : Fin 2), Or.inr rfl⟩)

private theorem fan_xFree : FreePort fan ⟨(0 : Fin 3), 0⟩ := by
  constructor
  · exact ⟨alphaClassOfRaw (⟨2, centre⟩ : RawStar σ), rfl, by change (0 : Nat) < 2; decide⟩
  · rintro ⟨e, he⟩
    have hn : ∀ e : Fin fan.diagram.presentation.graph.edgeCount,
        fan.diagram.presentation.leftPort e ≠ ⟨(0 : Fin 3), 0⟩ ∧
        fan.diagram.presentation.rightPort e ≠ ⟨(0 : Fin 3), 0⟩ := by
      decide
    rcases he with he | he
    · exact (hn e).1 he
    · exact (hn e).2 he

private def fanFreeRay : fan.FreeRayWitness where
  port := ⟨(0 : Fin 3), 0⟩
  ray := { count := 2, star := centre, found := rfl, index := 0 }
  position_eq := rfl
  free := fan_xFree

/-- With `fanPrincipal`, the fan's output is `[X]`. -/
private theorem fanPrincipal_output : OutputEquivalent fanPrincipal.actualisation starX := by
  have hout : fanPrincipal.actualisation ⟨fanFreeRay.port, fanFreeRay.free⟩ =
      ScopedTerm.var (0 : Fin 3) 0 :=
    (fanPrincipal.actualisation_witness fanFreeRay).trans rfl
  refine ⟨⟨fun _ => (), fun _ => ⟨fanFreeRay.port, fanFreeRay.free⟩,
      fun p => Subtype.ext (fan_onlyFree p.val p.property).symm, fun _ => rfl⟩,
    ⟨fun _ _ => .var 0 0, fun p => ?_⟩, ⟨fun _ _ => .var (0 : Fin 3) 0, fun _ => ?_⟩⟩
  · have hp : p = ⟨fanFreeRay.port, fanFreeRay.free⟩ :=
      Subtype.ext (fan_onlyFree p.val p.property)
    rw [hp, hout]
    rfl
  · exact hout.symm

/-- **The fan's class has output `[X]`**, up to a variant, for every
representative and every principal solution. This is #120's independence of
the representative and the principal solution, on the symbolic constellation;
#120's ground statement is not specialised here. -/
theorem fan_output_variant (δ : DiagramOver (quotientOfRaw Φ) C)
    (hδ : sourceDiagramOf δ = fanClass) (θ : δ.PrincipalProblemSolution) :
    OutputVariant θ.actualisation starX := by
  obtain ⟨h⟩ := Quotient.exact hδ.symm
  obtain ⟨ρ, hraw⟩ := (quotientOfRaw_eq_iff_renaming fan.raw δ.raw).mp
    (fan.identifies.trans δ.identifies.symm)
  have hθ : OutputEquivalent θ.actualisation fanPrincipal.actualisation :=
    (((h.actualisation_outputEquivalent ρ hraw fanPrincipal).trans
      ((h.principalProblemSolution_transport ρ hraw fanPrincipal).actualisation_outputEquivalent
        θ)).symm)
  exact (hθ.trans fanPrincipal_output).variant

/-! ## Two readings of Def 2.16 -/

/-- **Thesis §52.3 on two admissibility domains.**
- On ray-injective diagrams, the execution's domain, the constellation has two
  correct saturated classes, as the thesis prints
  (`ExecutionMultiplicity.printed_example`).
- On template-simple diagrams it has one, the fan's class, and every
  representative and principal solution of it give output `[X]` up to a
  variant.

The difference comes from the domains: ray-injectivity is an incidence
condition, and template-simplicity one reading of Def 2.16's simple ray-link
graph. The counts are of classes, and the outputs are not reified (#135). -/
theorem two_domains :
    Nonempty (IndexBijection Bool (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C)) ∧
    (∀ d : SourceDiagram (quotientOfRaw Φ) C,
      TemplateSimpleSaturated d ∧ d.correct2022 ↔ d = fanClass) ∧
    ∀ (δ : DiagramOver (quotientOfRaw Φ) C), sourceDiagramOf δ = fanClass →
      ∀ θ : δ.PrincipalProblemSolution, OutputVariant θ.actualisation starX := by
  refine ⟨⟨classesBijectionBool⟩, fun d => ⟨fun h => (templateSimpleSaturated_iff d).mp h.1, ?_⟩,
    fan_output_variant⟩
  rintro rfl
  exact ⟨fan_templateSimpleSaturated, fan_correct2022⟩

end TranscendentalSyntax.SourceStellar.TemplateSimpleCensus
