import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.ExactConstellations
import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FusionPositions

/-!
# Closed is not saturated in the source ray-link calculus

Eng–Seiller (2022), Definitions 2.16 and 2.19, and Notation 2.18.
The paper requires a *simple* ray-link graph, not a matching of rays.
The following independent two-diagram fixture makes the distinction
visible even when every ray in the smaller diagram is already linked.

Two vertices of the larger diagram carry the same source-star index 1:
they are distinct occurrences of one negative one-ray template.  No
operational growth grammar is assumed.
-/

namespace TranscendentalSyntax.SaturationExamples
open SourceStellar

private def σ : Signature :=
  { arity := fun _ => 0
    colourable := fun f => f = 0 }

private def A : Bool → Nat → Prop := fun _ f => f = 0

private def plus : Term σ :=
  .app (.colour true 0 rfl) Fin.elim0

private def minus : Term σ :=
  .app (.colour false 0 rfl) Fin.elim0

private theorem plus_minus_dual : Dual A plus minus := by
  refine ⟨Or.inl rfl, Or.inl rfl, (fun x => Term.var x), ?_⟩
  dsimp [plus, minus, Term.rename, Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 0 rfl : Head σ))
  funext i
  exact Fin.elim0 i

private def plusStar : RawStar σ := ⟨1, fun _ => plus⟩
private def minusStar : RawStar σ := ⟨1, fun _ => minus⟩

/-- Index 0 supplies the positive ray; index 1 supplies a reusable
negative star *template*.  Distinct diagram vertices can map to 1. -/
private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some plusStar else some minusStar

private def Ψ : Constellation σ := quotientOfRaw Φ

private def plusAt : IndexedRay Φ 0 :=
  { count := 1
    star := fun _ => plus
    found := rfl
    index := ⟨0, by decide⟩ }

private def minusAt : IndexedRay Φ 1 :=
  { count := 1
    star := fun _ => minus
    found := rfl
    index := ⟨0, by decide⟩ }

private def dependency : DependencyEdge Φ A :=
  { source := 0
    target := 1
    left := plusAt
    right := minusAt
    dual := plus_minus_dual }

private abbrev baseGraph : FiniteMultigraph :=
  { vertexCount := 2
    edgeCount := 1
    source := fun _ => ⟨0, by decide⟩
    target := fun _ => ⟨1, by decide⟩ }

private abbrev extendedGraph : FiniteMultigraph :=
  { vertexCount := 3
    edgeCount := 2
    source := fun _ => ⟨0, by decide⟩
    target := fun e =>
      if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩ }

private def templateLabel (n : Nat) : Nat :=
  if n = 0 then 0 else 1

private def baseMap : GraphHomomorphism Φ A baseGraph :=
  { vertex := fun v => templateLabel v.val
    vertexDefined := by
      intro v
      simp only [Occurs, Φ, templateLabel]
      split <;> rfl
    edge := fun _ => dependency
    preservesSource := by intro e; rfl
    preservesTarget := by intro e; rfl }

private def extendedMap : GraphHomomorphism Φ A extendedGraph :=
  { vertex := fun v => templateLabel v.val
    vertexDefined := by
      intro v
      simp only [Occurs, Φ, templateLabel]
      split <;> rfl
    edge := fun _ => dependency
    preservesSource := by intro e; rfl
    preservesTarget := by
      intro e
      by_cases he : e.val = 0
      · simp [dependency, extendedGraph, templateLabel, he]
      · simp [dependency, extendedGraph, templateLabel, he] }

private theorem base_connected : baseGraph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left; exact Fin.ext h
      · right; apply Fin.ext; omega
    rcases split u with rfl | rfl
    · rcases split v with rfl | rfl
      · exact .refl _
      · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · rcases split v with rfl | rfl
      · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .refl _

private theorem extended_from_root (v : Fin 3) :
    FiniteMultigraph.Walk extendedGraph 0 v := by
  by_cases h0 : v.val = 0
  · have hv : v = (0 : Fin 3) := Fin.ext h0
    subst v
    exact .refl _
  · by_cases h1 : v.val = 1
    · have hv : v = (1 : Fin 3) := Fin.ext h1
      subst v
      exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · have h2 : v.val = 2 := by have hb := v.isLt; omega
      have hv : v = (2 : Fin 3) := Fin.ext h2
      subst v
      exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)

private theorem extended_connected : extendedGraph.Connected := by
  constructor
  · decide
  · intro u v
    exact FiniteMultigraph.Walk.trans
      (FiniteMultigraph.Walk.symm (extended_from_root u))
      (extended_from_root v)

private abbrev basePresentation : DiagramPresentation Φ A :=
  { graph := baseGraph, map := baseMap }

private abbrev extendedPresentation : DiagramPresentation Φ A :=
  { graph := extendedGraph, map := extendedMap }

private theorem base_simple : SimpleRayLinks basePresentation := by
  letI : DecidableEq (RayPort basePresentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private theorem extended_simple : SimpleRayLinks extendedPresentation := by
  letI : DecidableEq (RayPort extendedPresentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

def baseDiagram : PresentedDiagram Φ A :=
  { presentation := basePresentation
    connected := base_connected
    rayLinksSimple := base_simple }

def extendedDiagram : PresentedDiagram Φ A :=
  { presentation := extendedPresentation
    connected := extended_connected
    rayLinksSimple := extended_simple }

private abbrev baseOver : DiagramOver Ψ A :=
  presentedDiagramOver baseDiagram

private abbrev extendedOver : DiagramOver Ψ A :=
  presentedDiagramOver extendedDiagram

def baseClass : SourceDiagram Ψ A := sourceDiagramOf baseOver
def extendedClass : SourceDiagram Ψ A := sourceDiagramOf extendedOver

/-- All source stars in this constellation have precisely one ray.
This is about actual ray *positions*, not term-value equality. -/
private theorem all_stars_one_ray (i : Nat) :
    ∃ s : AlphaStar σ 1, Ψ i = some ⟨1, s⟩ := by
  by_cases hi : i = 0
  · subst i
    refine ⟨Quotient.mk (alphaSetoid σ 1) (fun _ => plus), ?_⟩
    rfl
  · refine ⟨Quotient.mk (alphaSetoid σ 1) (fun _ => minus), ?_⟩
    simp [Ψ, quotientOfRaw, Φ, hi, minusStar, alphaClassOfRaw]

private theorem available_position_zero (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable δ p) : p.position = 0 := by
  obtain ⟨s, hs, hlt⟩ := hp
  obtain ⟨t, ht⟩ :=
    all_stars_one_ray (δ.diagram.presentation.map.vertex p.vertex)
  rw [ht] at hs
  have h : s = ⟨1, t⟩ := Option.some.inj hs.symm
  rw [h] at hlt
  have hb : p.position < 1 := by simpa using hlt
  omega

private theorem base_closed : DiagramClosed baseOver := by
  intro hfree
  obtain ⟨p, hp, hnot⟩ := hfree
  have hpos : p.position = 0 := available_position_zero baseOver p hp
  have split (v : Fin 2) :
      v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases h : v.val = 0
    · left; exact Fin.ext h
    · right; apply Fin.ext; omega
  rcases split p.vertex with hv | hv
  · have hport : p = ⟨(0 : Fin 2), 0⟩ := by
      cases p with
      | mk v j =>
          simp only at hv hpos
          cases hv
          cases hpos
          rfl
    subst p
    apply hnot
    exact ⟨⟨0, by decide⟩, Or.inl rfl⟩
  · have hport : p = ⟨(1 : Fin 2), 0⟩ := by
      cases p with
      | mk v j =>
          simp only at hv hpos
          cases hv
          cases hpos
          rfl
    subst p
    apply hnot
    exact ⟨⟨0, by decide⟩, Or.inr rfl⟩

/-- The edge/vertex inclusions exhibit a proper source extension,
not an operational growth trace. -/
private def includeBase : DiagramEmbedding baseOver extendedOver where
  vertex :=
    { forward := fun v => ⟨v.val, by
        have hb : v.val < 2 := by
          simpa [baseOver, presentedDiagramOver, baseDiagram,
            basePresentation, baseGraph] using v.isLt
        have hc : v.val < 3 := by omega
        simpa [extendedOver, presentedDiagramOver, extendedDiagram,
          extendedPresentation, extendedGraph] using hc⟩
      injective := by
        intro a b h
        apply Fin.ext
        exact congrArg (fun w : Fin extendedOver.diagram.presentation.graph.vertexCount => w.val) h }
  edge :=
    { forward := fun e => ⟨e.val, by
        have hb : e.val < 1 := by
          simpa [baseOver, presentedDiagramOver, baseDiagram,
            basePresentation, baseGraph] using e.isLt
        have hc : e.val < 2 := by omega
        simpa [extendedOver, presentedDiagramOver, extendedDiagram,
          extendedPresentation, extendedGraph] using hc⟩
      injective := by
        intro a b h
        apply Fin.ext
        exact congrArg (fun w : Fin extendedOver.diagram.presentation.graph.edgeCount => w.val) h }
  starLabel := by intro v; rfl
  rayLink := by
    intro e
    have he : e = (0 : Fin 1) := by
      apply Fin.ext
      have hb : e.val < 1 := by
        simpa [baseOver, presentedDiagramOver, baseDiagram,
          basePresentation, baseGraph] using e.isLt
      change e.val = 0
      omega
    subst e
    exact SameUndirectedLink.refl _ _

theorem base_extends : SourceExtension baseClass extendedClass := by
  exact ⟨baseOver, extendedOver, rfl, rfl, ⟨includeBase⟩⟩

private theorem no_injective_three_into_two
    (f : Fin 3 → Fin 2) (hf : Function.Injective f) : False := by
  have h01 : f 0 ≠ f 1 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (hf h)
  have h02 : f 0 ≠ f 2 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (hf h)
  have h12 : f 1 ≠ f 2 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) (hf h)
  have n01 : (f 0).val ≠ (f 1).val := by
    intro h
    exact h01 (Fin.ext h)
  have n02 : (f 0).val ≠ (f 2).val := by
    intro h
    exact h02 (Fin.ext h)
  have n12 : (f 1).val ≠ (f 2).val := by
    intro h
    exact h12 (Fin.ext h)
  have b0 := (f 0).isLt
  have b1 := (f 1).isLt
  have b2 := (f 2).isLt
  omega

theorem extension_is_proper :
    ¬ SourceExtension extendedClass baseClass := by
  intro h
  obtain ⟨f⟩ := sourceExtension_all_presentations h
    extendedOver baseOver rfl rfl
  exact no_injective_three_into_two f.vertex.forward f.vertex.injective

/-- Concrete source-level counterexample: a closed diagram need not be
saturated.  The two-edge extension is simple but reuses the positive
ray of the smaller, already closed diagram. -/
theorem closed_but_not_saturated :
    baseClass.closed ∧ ¬ StructurallySaturated baseClass := by
  constructor
  · change DiagramClosed baseOver
    exact base_closed
  · intro hsat
    exact extension_is_proper (hsat extendedClass base_extends)


/-!
## Classification under the 2020 ray-injective diagram convention

The smaller diagram satisfies ray injectivity. The larger diagram
does not: both distinct edges use the same positive ray occurrence.
Thus the closed/non-saturated counterexample is a genuine separator
between the permissive and ray-injective *domains*, not a theorem
about saturation in the restricted theory.
-/

theorem base_ray_injective : baseClass.rayInjective := by
  change DiagramRayInjective baseOver
  intro p e f _ _
  apply Fin.ext
  have he : e.val < 1 := by
    simpa [baseOver, presentedDiagramOver, baseDiagram,
      basePresentation, baseGraph] using e.isLt
  have hf : f.val < 1 := by
    simpa [baseOver, presentedDiagramOver, baseDiagram,
      basePresentation, baseGraph] using f.isLt
  omega

theorem extended_not_ray_injective :
    ¬ extendedClass.rayInjective := by
  change ¬ DiagramRayInjective extendedOver
  intro h
  have h0 : PortUsedBy extendedOver
      ⟨(0 : Fin 3), 0⟩ (0 : Fin 2) := by
    left
    rfl
  have h1 : PortUsedBy extendedOver
      ⟨(0 : Fin 3), 0⟩ (1 : Fin 2) := by
    left
    rfl
  have eq := h ⟨(0 : Fin 3), 0⟩
    (0 : Fin 2) (1 : Fin 2) h0 h1
  exact (by decide : (0 : Fin 2) ≠ 1) eq

def baseInRayInjectiveTheory : RayInjectiveDiagram Ψ A :=
  ⟨baseClass, base_ray_injective⟩


/-- The original closed base diagram *is* saturated in the
    ray-injective subtheory: its only nontrivial permissive extension
    was invalidated by ray reuse. This is a specialization of the
    general source-layer theorem, not a solver experiment. -/
theorem base_saturated_in_ray_injective_theory :
    RayInjectiveSaturated baseInRayInjectiveTheory := by
  apply rayInjective_closed_implies_saturated
  change DiagramClosed baseOver
  exact base_closed


/-- A fully checked separating witness for the *correctness*
    criterion, not just the structural admissibility criterion:
    the base has a solvable single equation but no free ray.
    Hence it is 2022-correct and not 2020-correct. -/
theorem base_correct2022_not_correct2020 :
    baseOver.correct2022 ∧ ¬ baseOver.correct2020 := by
  apply closed_solvable_separates_correctness baseOver base_closed
  refine ⟨fun v x => ScopedTerm.var v x, ?_⟩
  intro e
  dsimp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
    baseOver, presentedDiagramOver, baseDiagram, basePresentation,
    baseMap, dependency, plusAt, minusAt, IndexedRay.value,
    plus, minus, Term.underlying, ScopedTerm.fromTerm,
    ScopedTerm.subst, Head.underlying]
  apply congrArg (ScopedTerm.app (Head.plain 0 : Head σ))
  funext i
  exact Fin.elim0 i


/-!
## Fusion-port obstruction in the permissive two-edge fan

The same *diagram-occurrence ray* at vertex zero is used by both
distinct edges, while the original star at that occurrence has only
one ray. If the first edge consumes that ray, the second edge cannot
retain an endpoint at that very ray. This is an obstruction to
literal source-port-preserving contraction, not a proof that all
possible alternative definitions of fusion must fail.
-/

/-- The source two-edge fan violates the condition needed to retain
the endpoints of the unfused edge after contracting the first one. -/
theorem extended_first_edge_not_fusion_port_safe :
    ¬ FusionPortSafe extendedOver (0 : Fin 2) := by
  intro hs
  have hother : PortUsedBy extendedOver
      ⟨(0 : Fin 3), 0⟩ (1 : Fin 2) := Or.inl rfl
  have hconsumed : PortUsedBy extendedOver
      ⟨(0 : Fin 3), 0⟩ (0 : Fin 2) := Or.inl rfl
  exact (hs (1 : Fin 2) (by decide : (1 : Fin 2) ≠ 0)
    ⟨(0 : Fin 3), 0⟩ hother) hconsumed

/-- In particular, no assignment of the *original* endpoints of
every remaining edge to surviving original ray ports exists. -/
theorem extended_first_edge_no_literal_fusion_trace :
    ¬ Nonempty (LiteralFusionPortTrace extendedOver (0 : Fin 2)) := by
  exact no_literalFusionPortTrace_of_shared extendedOver
    (0 : Fin 2) (1 : Fin 2) (by decide : (1 : Fin 2) ≠ 0)
    ⟨(0 : Fin 3), 0⟩
    (Or.inl rfl) (Or.inl rfl)


/-- The permissively admissible two-edge fan is not an inconsistent
equation problem: both underlying equations erase to the same
nullary plain constant. Hence this is an obstruction within the
*2022-correct* domain, not merely a malformed/unifiable toy graph. -/
theorem extended_correct2022 : extendedOver.correct2022 := by
  refine ⟨fun v x => ScopedTerm.var v x, ?_⟩
  intro e
  dsimp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
    extendedOver, presentedDiagramOver, extendedDiagram,
    extendedPresentation, extendedMap, dependency, plusAt, minusAt,
    IndexedRay.value, plus, minus, Term.underlying,
    ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
  apply congrArg (ScopedTerm.app (Head.plain 0 : Head σ))
  funext i
  exact Fin.elim0 i

/-- The witnessed conjunction for the 2022 diagram grammar:
a correct diagram may have a chosen link for which no literal
edge/port-preserving residual exists. This cannot be claimed for
the ray-injective subtheory. -/
theorem extended_correct_but_no_literal_fusion_trace :
    extendedOver.correct2022 ∧
      ¬ Nonempty (LiteralFusionPortTrace extendedOver (0 : Fin 2)) :=
  ⟨extended_correct2022,
    extended_first_edge_no_literal_fusion_trace⟩


/-- Definition 2.22 removes the chosen ray from each fused star.
Both stars selected by the fan's first edge have exactly one ray;
therefore their fused star has **no remaining ray position**, even
if a principal unifier is available. -/
theorem extended_first_fusion_has_no_residual_ray :
    ¬ Nonempty (FusionRayPositions plusAt.index minusAt.index) := by
  exact fusionRayPositions_singletons_empty

/-- The stronger three-part obstruction: the input is correct under
the permissive 2022 criterion, the remaining second edge really
touches the same central occurrence, and the merged star formed
from the first edge's two one-ray stars has no ray index at all.

This excludes redirecting the remaining edge *within the fused
star's prescribed surviving ray inventory*. An alternative must
change the rule, manufacture a ray or remove/redirect the edge
outside this inventory. It is not yet a formal result about every
possible graph rewrite. -/
theorem extended_correct_with_stranded_second_edge :
    extendedOver.correct2022 ∧
      PortUsedBy extendedOver ⟨(0 : Fin 3), 0⟩ (1 : Fin 2) ∧
      ¬ Nonempty (FusionRayPositions plusAt.index minusAt.index) := by
  exact ⟨extended_correct2022, Or.inl rfl,
    extended_first_fusion_has_no_residual_ray⟩

/-- The same fan is invalid under the 2020 ray-injective discipline.
Thus ray-injectivity supplies an actual domain restriction sufficient
to avoid this obstruction, while the 2022 simple-link rule does not. -/
theorem extended_failure_coexists_with_source_admissibility :
    ¬ FusionPortSafe extendedOver (0 : Fin 2) ∧
      ¬ extendedClass.rayInjective :=
  ⟨extended_first_edge_not_fusion_port_safe,
    extended_not_ray_injective⟩


/-!
## Template-distinct fan: robustness to the paper's \`δ(x)\` port notation

Definition 2.16 indexes the ray-link graph with pairs (δ(x), j),
while the current DiagramPresentation.SimpleRayLinks uses (x, j).
The preceding fan has two vertices both labelled by template 1, so
their distinct occurrence ports become the *same template ray*.

This second source diagram gives the two negative occurrences
*different constellation indices* 1 and 2. It has two distinct
template-level ray-link pairs and still reuses the *same positive*
ray of occurrence zero. It tests the fusion obstruction against both
readings without presuming which reading the authors intended.
-/

/-- In the original fan, two different occurrence links collapse
onto the same unordered pair of *source-template* ray positions.
It therefore fails the literal graph-simplicity condition. -/
theorem extended_not_template_simple :
    ¬ TemplateSimpleRayLinks extendedPresentation := by
  intro h
  have hneq : (0 : Fin 2) ≠ 1 := by decide
  apply (h.2 (0 : Fin 2) (1 : Fin 2) hneq)
  left
  constructor <;> rfl

private def minusAtTwo : IndexedRay Φ 2 :=
  { count := 1
    star := fun _ => minus
    found := rfl
    index := ⟨0, by decide⟩ }

private def dependencyTwo : DependencyEdge Φ A :=
  { source := 0
    target := 2
    left := plusAt
    right := minusAtTwo
    dual := plus_minus_dual }

private def distinctTemplateMap :
    GraphHomomorphism Φ A extendedGraph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    change (if v.val = 0 then some plusStar else some minusStar).isSome = true
    split <;> rfl
  edge := fun e =>
    if e.val = 0 then dependency else dependencyTwo
  preservesSource := by
    intro e
    by_cases h : e.val = 0
    · simp [extendedGraph, h, dependency]
    · simp [extendedGraph, h, dependencyTwo]
  preservesTarget := by
    intro e
    by_cases h : e.val = 0
    · simp [extendedGraph, h, dependency]
    · simp [extendedGraph, h, dependencyTwo]

private abbrev distinctTemplatePresentation :
    DiagramPresentation Φ A :=
  { graph := extendedGraph
    map := distinctTemplateMap }

private theorem distinctTemplateLinksSimple :
    TemplateSimpleRayLinks distinctTemplatePresentation := by
  unfold TemplateSimpleRayLinks
  decide

/-- A valid source diagram under *both* template-index and
occurrence-index readings of the 2022 ray-link simplicity rule. -/
def distinctTemplateFan : PresentedDiagram Φ A :=
  { presentation := distinctTemplatePresentation
    connected := extended_connected
    rayLinksSimple := templateSimple_implies_occurrenceSimple
      distinctTemplatePresentation distinctTemplateLinksSimple }

private abbrev distinctTemplateOver : DiagramOver Ψ A :=
  presentedDiagramOver distinctTemplateFan

theorem distinctTemplateFan_template_simple :
    TemplateSimpleRayLinks distinctTemplateFan.presentation :=
  distinctTemplateLinksSimple

/-- Both edges still have the same nullary uncoloured equation,
so the robust template-distinct fan is correct in the 2022 sense. -/
theorem distinctTemplateFan_correct2022 :
    distinctTemplateOver.correct2022 := by
  refine ⟨fun v x => ScopedTerm.var v x, ?_⟩
  intro e
  have hedge : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    by_cases h : e.val = 0
    · left
      exact Fin.ext h
    · right
      apply Fin.ext
      change e.val = 1
      have bound : e.val < 2 := by
        simpa [distinctTemplateOver, presentedDiagramOver,
          distinctTemplateFan, distinctTemplatePresentation,
          extendedGraph] using e.isLt
      omega
  rcases hedge with rfl | rfl
  · dsimp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
      distinctTemplateOver, presentedDiagramOver, distinctTemplateFan,
      distinctTemplatePresentation, distinctTemplateMap,
      dependency, dependencyTwo, plusAt, minusAt, minusAtTwo,
      IndexedRay.value, plus, minus, Term.underlying,
      ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
    apply congrArg (ScopedTerm.app (Head.plain 0 : Head σ))
    funext i
    exact Fin.elim0 i
  · dsimp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
      distinctTemplateOver, presentedDiagramOver, distinctTemplateFan,
      distinctTemplatePresentation, distinctTemplateMap,
      dependency, dependencyTwo, plusAt, minusAt, minusAtTwo,
      IndexedRay.value, plus, minus, Term.underlying,
      ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
    apply congrArg (ScopedTerm.app (Head.plain 0 : Head σ))
    funext i
    exact Fin.elim0 i

/-- The robust fan is also *not* ray-injective: links to two
different source-template negative rays both consume the same
positive occurrence-specific port. -/
theorem distinctTemplateFan_not_port_safe :
    ¬ FusionPortSafe distinctTemplateOver (0 : Fin 2) := by
  intro h
  exact (h (1 : Fin 2) (by decide : (1 : Fin 2) ≠ 0)
    ⟨(0 : Fin 3), 0⟩ (Or.inl rfl)) (Or.inl rfl)

/-- The obstruction persists even when the 2022 graph is simple
under the literal *template-indexed* interpretation. This is the
replacement for relying on the original repeated-template fan
as a source-faithful counterexample. -/
theorem distinctTemplateFan_robust_fusion_obstruction :
    TemplateSimpleRayLinks distinctTemplateFan.presentation ∧
      distinctTemplateOver.correct2022 ∧
      ¬ Nonempty
        (LiteralFusionPortTrace distinctTemplateOver (0 : Fin 2)) := by
  refine ⟨distinctTemplateFan_template_simple,
    distinctTemplateFan_correct2022, ?_⟩
  intro t
  exact distinctTemplateFan_not_port_safe
    ((literalFusionPortTrace_iff_safe distinctTemplateOver
      (0 : Fin 2)).mp t)

/-! ## ES2022 Lemma 3.13

This constellation has `[+c]` at index `0` and `[−c]` at every other index, so
countably many occurrences of `[−c]`; the counterexample below uses only indices
`0` and `1`. It is exact (ES2022 Def 3.9): every ray's underlying term is `c`. So every diagram over it is correct
(`DiagramOver.correct2022_of_exact`). Lemma 3.13's printed statement,
`Diags_A(Φ) = CSatDiags_A(Φ)`, also says that every diagram is saturated, and
that fails here: the one-vertex diagram `[+c]` extends to the base diagram. -/

/-- Every ray of this constellation has the underlying term `c`. -/
private theorem underlying_ray (i : Nat) (r : IndexedRay Φ i) :
    Term.underlying r.value = .app (.plain 0) Fin.elim0 := by
  obtain ⟨count, star, found, index⟩ := r
  by_cases hi : i = 0
  · simp only [Φ, hi, ite_true, plusStar, Option.some.injEq, Sigma.mk.injEq] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact congrArg (Term.app (.plain 0)) (funext fun j => Fin.elim0 j)
  · simp only [Φ, hi, ite_false, minusStar, Option.some.injEq, Sigma.mk.injEq] at found
    obtain ⟨rfl, h⟩ := found
    cases h
    exact congrArg (Term.app (.plain 0)) (funext fun j => Fin.elim0 j)

/-- **The constellation is exact.** -/
theorem exact : Φ.Exact A := fun d => (underlying_ray _ d.left).trans (underlying_ray _ d.right).symm

/-- So every diagram presented over it is correct. -/
theorem every_diagram_correct (d : PresentedDiagram Φ A) : (presentedDiagramOver d).correct2022 :=
  (presentedDiagramOver d).correct2022_of_exact exact

private abbrev singletonGraph : FiniteMultigraph :=
  { vertexCount := 1
    edgeCount := 0
    source := Fin.elim0
    target := Fin.elim0 }

private def singletonMap : GraphHomomorphism Φ A singletonGraph :=
  { vertex := fun _ => 0
    vertexDefined := fun _ => rfl
    edge := Fin.elim0
    preservesSource := fun e => Fin.elim0 e
    preservesTarget := fun e => Fin.elim0 e }

/-- The one-vertex diagram `[+c]`. -/
def singletonDiagram : PresentedDiagram Φ A :=
  { presentation := { graph := singletonGraph, map := singletonMap }
    connected := FiniteMultigraph.singleton_connected
    rayLinksSimple := ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩ }

private abbrev singletonOver : DiagramOver Ψ A := presentedDiagramOver singletonDiagram

private theorem singleton_rayInjective : (sourceDiagramOf singletonOver).rayInjective :=
  fun _ e => Fin.elim0 e

/-- The one-vertex diagram, in the ray-injective theory. -/
def singletonInRayInjectiveTheory : RayInjectiveDiagram Ψ A :=
  ⟨sourceDiagramOf singletonOver, singleton_rayInjective⟩

private def includeSingleton : DiagramEmbedding singletonOver baseOver where
  vertex :=
    { forward := fun _ => ⟨0, by decide⟩
      injective := by
        intro a b _
        apply Fin.ext
        have ha : a.val < 1 := a.isLt
        have hb : b.val < 1 := b.isLt
        omega }
  edge :=
    { forward := fun e => Fin.elim0 e
      injective := fun e => Fin.elim0 e }
  starLabel := fun _ => rfl
  rayLink := fun e => Fin.elim0 e

/-- **ES2022 Lemma 3.13's printed statement fails**: the constellation is exact,
the one-vertex diagram `[+c]` is correct and ray-injective, but it is not
saturated among ray-injective diagrams, since it extends to the base diagram. -/
theorem lemma3_13_statement_fails :
    Φ.Exact A ∧ singletonOver.correct2022 ∧
      ¬ RayInjectiveSaturated singletonInRayInjectiveTheory := by
  refine ⟨exact, singletonOver.correct2022_of_exact exact, fun hsat => ?_⟩
  have hback := hsat baseInRayInjectiveTheory ⟨singletonOver, baseOver, rfl, rfl, ⟨includeSingleton⟩⟩
  obtain ⟨f⟩ := sourceExtension_all_presentations hback baseOver singletonOver rfl rfl
  have h := f.vertex.injective (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) (Fin.ext (by
    have h0 := (f.vertex.forward ⟨0, by decide⟩).isLt
    have h1 := (f.vertex.forward ⟨1, by decide⟩).isLt
    change _ < 1 at h0 h1
    omega))
  exact absurd (congrArg Fin.val h) (by decide)

end TranscendentalSyntax.SaturationExamples
