import TranscendentalSyntax.FiniteModel.Stellar

/-!
# Fresh occurrences and structural saturation (Study 20)

This file formalises the explicit *operational fragment* described in Study 20:
a finite catalogue of reusable star templates generates diagrams with arbitrarily
many fresh occurrences. An occurrence is identified by its index in a finite
list of template identifiers; two occurrences can use the same template.

A link is **structurally compatible** when its two template rays have
opposite polarities, the same colour, and their address terms can be matched
under independent substitutions for the two template occurrences.

The diagram grammar permits:
1. external extension by a fresh occurrence of a template; and
2. internal extension connecting two distinct existing occurrences.

Structural availability deliberately ignores joint equations accumulated
by other links. An independent global correctness judgment comes later.

The central theorem is `saturated_iff_no_frontier`. Saturation is defined
against *nonempty finite chains* of the two allowed extensions—not defined
directly as empty frontier.

This is a restricted executable-specification skeleton, not yet the full
Eng–Seiller diagram semantics: it does not prove that all abstract connected
graph-homomorphism diagrams are generated, or formalise alpha-renamed joint
unification, actualization, or execution witness counting.
-/

namespace TranscendentalSyntax

universe u

/-- An occurrence stores a template index. Its position in the list gives
    it a fresh identity, even when a template is reused. -/
structure OccurrenceDiagram where
  instances : List Nat
  wiring : List Link
  deriving Repr

namespace OccurrenceDiagram

/-- A port is occupied by some already selected edge. -/
def Used (d : OccurrenceDiagram) (p : Port) : Prop :=
  ∃ e ∈ d.wiring, e.left = p ∨ e.right = p

def Free (d : OccurrenceDiagram) (p : Port) : Prop :=
  ¬ d.Used p

/-- Add a new occurrence to the *end* of the occurrence list, then connect
    the selected old port to a ray of that fresh occurrence. -/
def extendExternal (d : OccurrenceDiagram)
    (p : Port) (template ray : Nat) : OccurrenceDiagram :=
  { instances := d.instances ++ [template]
    wiring := d.wiring ++
      [{ left := p, right := { occurrence := d.instances.length, ray := ray } }] }

/-- Add an internal edge between two existing ports. -/
def extendInternal (d : OccurrenceDiagram)
    (p q : Port) : OccurrenceDiagram :=
  { d with wiring := d.wiring ++ [{ left := p, right := q }] }

/-- Each of the two primitive extensions introduces exactly one link. -/
@[simp] theorem extendExternal_wiring_length
    (d : OccurrenceDiagram) (p : Port) (template ray : Nat) :
    (d.extendExternal p template ray).wiring.length =
      d.wiring.length + 1 := by
  simp [extendExternal]

@[simp] theorem extendInternal_wiring_length
    (d : OccurrenceDiagram) (p q : Port) :
    (d.extendInternal p q).wiring.length =
      d.wiring.length + 1 := by
  simp [extendInternal]

@[simp] theorem extendExternal_instances_length
    (d : OccurrenceDiagram) (p : Port) (template ray : Nat) :
    (d.extendExternal p template ray).instances.length =
      d.instances.length + 1 := by
  simp [extendExternal]

end OccurrenceDiagram

/-- A ray in the reusable catalogue. The port's "occurrence" coordinate
    denotes a *template index* here, not a diagram occurrence. -/
def templateRay {Symbol : Type u}
    (templates : List (Star Symbol)) (p : Port) : Option (Ray Symbol) :=
  (templates[p.occurrence]?).bind (fun star => star[p.ray]?)

/-- Two template rays can be joined after choosing independent
    substitutions for the two fresh occurrences. This is the potential
    dependency relation of Study 20, *not* a joint correctness test. -/
def TemplateCompatible {Symbol : Type u}
    (templates : List (Star Symbol)) (a b : Port) : Prop :=
  ∃ (ra rb : Ray Symbol) (ρ σ : Nat → Term Symbol),
    templateRay templates a = some ra ∧
    templateRay templates b = some rb ∧
    ra.color = rb.color ∧
    ra.positive ≠ rb.positive ∧
    Term.subst ρ ra.address = Term.subst σ rb.address

/-- Read the actual ray of an indexed occurrence, rather than the ray
    of a source template. -/
def occurrenceRay {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram)
    (p : Port) : Option (Ray Symbol) :=
  (d.instances[p.occurrence]?).bind (fun sourceTemplate =>
    templateRay templates { occurrence := sourceTemplate, ray := p.ray })

/-- One occurrence-local substitution must solve *all* selected link
    equations incident to that occurrence. Unlike structural saturation,
    correctness is global over a diagram's currently selected links. -/
def JointlyCorrect {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ∃ ρ : Nat → Nat → Term Symbol,
    ∀ edge ∈ d.wiring,
      ∃ ra rb,
        occurrenceRay templates d edge.left = some ra ∧
        occurrenceRay templates d edge.right = some rb ∧
        ra.color = rb.color ∧
        ra.positive ≠ rb.positive ∧
        Term.subst (ρ edge.left.occurrence) ra.address =
          Term.subst (ρ edge.right.occurrence) rb.address

theorem empty_wiring_correct {Symbol : Type u}
    (templates : List (Star Symbol))
    (d : OccurrenceDiagram) (h : d.wiring = []) :
    JointlyCorrect templates d := by
  refine ⟨fun _ => Term.var, ?_⟩
  intro edge hedge
  rw [h] at hedge
  cases hedge

/-- An active frontier ray is free and has some possible partner anywhere
    in the source catalogue. Fresh template occurrences are always permitted. -/
def HasFrontier {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ∃ (p partner : Port) (sourceTemplate : Nat),
    d.instances[p.occurrence]? = some sourceTemplate ∧
    d.Free p ∧
    TemplateCompatible templates
      { occurrence := sourceTemplate, ray := p.ray } partner

/-- Primitive structural extensions, independent of correctness.

    The internal rule is restricted to distinct occurrences; extending
    to self-links requires a same-occurrence unification discipline. -/
inductive StructuralStep {Symbol : Type u}
    (templates : List (Star Symbol)) :
    OccurrenceDiagram → OccurrenceDiagram → Prop where
  | external (d : OccurrenceDiagram) (p partner : Port)
      (sourceTemplate : Nat)
      (hsource : d.instances[p.occurrence]? = some sourceTemplate)
      (hfree : d.Free p)
      (hcompatible : TemplateCompatible templates
        { occurrence := sourceTemplate, ray := p.ray } partner) :
      StructuralStep templates d
        (d.extendExternal p partner.occurrence partner.ray)
  | internal (d : OccurrenceDiagram) (p q : Port)
      (sourceTemplate targetTemplate : Nat)
      (hsource : d.instances[p.occurrence]? = some sourceTemplate)
      (htarget : d.instances[q.occurrence]? = some targetTemplate)
      (hdistinct : p.occurrence ≠ q.occurrence)
      (hfreeP : d.Free p) (hfreeQ : d.Free q)
      (hcompatible : TemplateCompatible templates
        { occurrence := sourceTemplate, ray := p.ray }
        { occurrence := targetTemplate, ray := q.ray }) :
      StructuralStep templates d (d.extendInternal p q)

/-- Proper growth is a nonempty finite chain of structural steps. -/
inductive StructuralGrowth {Symbol : Type u}
    (templates : List (Star Symbol)) :
    OccurrenceDiagram → OccurrenceDiagram → Prop where
  | one {d e : OccurrenceDiagram}
      (h : StructuralStep templates d e) : StructuralGrowth templates d e
  | next {d e f : OccurrenceDiagram}
      (h : StructuralStep templates d e)
      (tail : StructuralGrowth templates e f) : StructuralGrowth templates d f

/-- Saturation is the absence of *any proper reachable extension*. -/
def StructurallySaturated {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ¬ ∃ e, StructuralGrowth templates d e

/-- Every permitted one-step extension has an unused ray with a
    template-compatible potential partner. -/
theorem step_implies_frontier {Symbol : Type u}
    (templates : List (Star Symbol)) {d e : OccurrenceDiagram}
    (h : StructuralStep templates d e) : HasFrontier templates d := by
  cases h with
  | external p partner sourceTemplate hsource hfree hcompatible =>
      exact ⟨p, partner, sourceTemplate, hsource, hfree, hcompatible⟩
  | internal p q sourceTemplate targetTemplate hsource _ _ hfreeP _ hcompatible =>
      exact ⟨p, { occurrence := targetTemplate, ray := q.ray },
        sourceTemplate, hsource, hfreeP, hcompatible⟩

/-- A frontier witness constructs an extension using a fresh occurrence,
    regardless of the joint unifier of the existing diagram. -/
theorem frontier_implies_step {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : HasFrontier templates d) :
    ∃ e, StructuralStep templates d e := by
  obtain ⟨p, partner, sourceTemplate, hsource, hfree, hcompatible⟩ := h
  exact ⟨_, StructuralStep.external d p partner sourceTemplate
    hsource hfree hcompatible⟩

theorem growth_implies_frontier {Symbol : Type u}
    (templates : List (Star Symbol)) {d e : OccurrenceDiagram}
    (h : StructuralGrowth templates d e) : HasFrontier templates d := by
  cases h with
  | one h => exact step_implies_frontier templates h
  | next h _ => exact step_implies_frontier templates h

/-- Study 20's exact structural-frontier criterion, for this operational
    occurrence grammar. The two directions are non-circular:
    saturation quantifies over finite *growth histories*, while frontier
    inspects just a finite current diagram and its reusable catalogue. -/
theorem saturated_iff_no_frontier {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) :
    StructurallySaturated templates d ↔ ¬ HasFrontier templates d := by
  constructor
  · intro saturated frontier
    obtain ⟨e, step⟩ := frontier_implies_step templates d frontier
    exact saturated ⟨e, StructuralGrowth.one step⟩
  · intro noFrontier ⟨e, growth⟩
    exact noFrontier (growth_implies_frontier templates growth)

/-- Every permitted extension really adds a new link. -/
theorem step_increases_wiring {Symbol : Type u}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : StructuralStep templates d e) :
    e.wiring.length = d.wiring.length + 1 := by
  cases h with
  | external p partner sourceTemplate _ _ _ =>
      simp
  | internal p q sourceTemplate targetTemplate _ _ _ _ _ _ =>
      simp

end TranscendentalSyntax
