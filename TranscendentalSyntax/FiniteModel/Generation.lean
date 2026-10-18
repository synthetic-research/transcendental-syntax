import TranscendentalSyntax.FiniteModel.Connectivity

/-!
# First converse fragment for Study 20

Every compatible *two-occurrence, one-edge* diagram in canonical orientation
is produced by a fresh-occurrence step. This is a genuine reverse direction
from an independently specified finite diagram, not a completeness claim for
arbitrary connected graphs.

General connected diagrams require a spanning-tree enumeration, edge
orientation normalisation, occurrence reindexing, and separate well-formedness.
-/

namespace TranscendentalSyntax
namespace Generation

def seed (source : Nat) : OccurrenceDiagram :=
  { instances := [source], wiring := [] }

def twoNode (source target input output : Nat) : OccurrenceDiagram :=
  { instances := [source, target],
    wiring := [{ left := ⟨0, input⟩, right := ⟨1, output⟩ }] }

/-- Independent of the inductive structural-step definition, this is a
    fixed finite graph with one edge and two explicitly indexed vertices. -/
theorem twoNode_generated {Symbol : Type}
    (templates : List (Star Symbol))
    (source target input output : Nat)
    (h : TemplateCompatible templates ⟨source, input⟩ ⟨target, output⟩) :
    StructuralStep templates (seed source)
      (twoNode source target input output) := by
  have hsource : (seed source).instances[0]? = some source := rfl
  have hfree : (seed source).Free ⟨0, input⟩ := by
    intro hused
    obtain ⟨edge, he, _⟩ := hused
    simp [seed] at he
  have step := StructuralStep.external (templates := templates)
      (d := seed source) (p := ⟨0, input⟩)
      (partner := ⟨target, output⟩)
      source hsource hfree h
  simpa [seed, twoNode, OccurrenceDiagram.extendExternal] using step

theorem twoNode_connected {Symbol : Type}
    (templates : List (Star Symbol))
    (source target input output : Nat)
    (h : TemplateCompatible templates ⟨source, input⟩ ⟨target, output⟩) :
    OccurrenceGraph.Connected (twoNode source target input output) := by
  exact OccurrenceGraph.connected_step templates
    (twoNode_generated templates source target input output h)
    (OccurrenceGraph.connected_seed source)

/-- An indexed link is well-formed only when its endpoint occurrence and
    its ray position resolve to actual source-template rays. -/
def ValidPort {Symbol : Type}
    (templates : List (Star Symbol))
    (d : OccurrenceDiagram) (p : Port) : Prop :=
  ∃ ray : Ray Symbol, occurrenceRay templates d p = some ray

/-- A separate condition: our raw diagram structure does not enforce it. -/
def ValidWiring {Symbol : Type}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram) : Prop :=
  ∀ edge ∈ d.wiring,
    ValidPort templates d edge.left ∧
    ValidPort templates d edge.right

/-- The minimal independently specified two-vertex graph is well-formed
    when the template rays are compatible. -/
theorem twoNode_valid {Symbol : Type}
    (templates : List (Star Symbol))
    (source target input output : Nat)
    (h : TemplateCompatible templates ⟨source, input⟩ ⟨target, output⟩) :
    ValidWiring templates (twoNode source target input output) := by
  obtain ⟨ra, rb, ρ, σ, ha, hb, _, _, _⟩ := h
  intro edge he
  have heq : edge = { left := ⟨0, input⟩, right := ⟨1, output⟩ } := by
    simpa [twoNode] using he
  subst edge
  constructor
  · exact ⟨ra, by simpa [ValidPort, occurrenceRay, twoNode] using ha⟩
  · exact ⟨rb, by simpa [ValidPort, occurrenceRay, twoNode] using hb⟩

end Generation
end TranscendentalSyntax
