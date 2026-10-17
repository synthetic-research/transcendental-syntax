import TranscendentalSyntax.Occurrence
import Lean

/-!
# Connectedness of generated stellar interaction diagrams

Study 20 uses a seed star, fresh-occurrence extensions, and internal links
to generate finite connected occurrence graphs. Connectedness here is defined
*independently* through undirected paths in the link graph, not by reusing
the structural generation relation as its definition.

This establishes soundness of the grammar for graph connectivity. The
converse (every abstract, suitably well-formed connected diagram is generated
up to occurrence renaming) requires a separate spanning-tree proof.
-/

namespace TranscendentalSyntax

namespace OccurrenceGraph

def Adjacent (d : OccurrenceDiagram) (i j : Nat) : Prop :=
  ∃ edge ∈ d.wiring,
    (edge.left.occurrence = i ∧ edge.right.occurrence = j) ∨
    (edge.left.occurrence = j ∧ edge.right.occurrence = i)

/-- Undirected finite walks; cycles and repeated vertices are permitted. -/
inductive Walk (d : OccurrenceDiagram) : Nat → Nat → Prop where
  | refl (i : Nat) : Walk d i i
  | cons (i j k : Nat) (edge : Adjacent d i j)
      (tail : Walk d j k) : Walk d i k

def Connected (d : OccurrenceDiagram) : Prop :=
  d.instances ≠ [] ∧
  ∀ i, i < d.instances.length → Walk d 0 i

private theorem adjacent_mono {d e : OccurrenceDiagram}
    (h : ∀ edge, edge ∈ d.wiring → edge ∈ e.wiring)
    {i j : Nat} (a : Adjacent d i j) : Adjacent e i j := by
  obtain ⟨edge, hmem, hor⟩ := a
  exact ⟨edge, h edge hmem, hor⟩

private theorem walk_mono {d e : OccurrenceDiagram}
    (h : ∀ edge, edge ∈ d.wiring → edge ∈ e.wiring)
    {i j : Nat} (w : Walk d i j) : Walk e i j := by
  induction w with
  | refl i => exact Walk.refl i
  | cons i j k a _ ih =>
      exact Walk.cons i j k (adjacent_mono h a) ih

private theorem walk_trans {d : OccurrenceDiagram}
    {i j k : Nat} (w : Walk d i j) (v : Walk d j k) :
    Walk d i k := by
  induction w with
  | refl _ => exact v
  | cons i j _ a _ ih => exact Walk.cons i j k a (ih v)

private theorem extendExternal_contains
    (d : OccurrenceDiagram) (p : Port) (template ray : Nat)
    (edge : Link) (h : edge ∈ d.wiring) :
    edge ∈ (d.extendExternal p template ray).wiring := by
  simp [OccurrenceDiagram.extendExternal, h]

private theorem extendInternal_contains
    (d : OccurrenceDiagram) (p q : Port)
    (edge : Link) (h : edge ∈ d.wiring) :
    edge ∈ (d.extendInternal p q).wiring := by
  simp [OccurrenceDiagram.extendInternal, h]

/-- External extension maintains graph connectivity. The source template
    lookup proves the selected old occurrence exists. -/
theorem connected_external (d : OccurrenceDiagram)
    (p : Port) (partnerTemplate partnerRay sourceTemplate : Nat)
    (hsource : d.instances[p.occurrence]? = some sourceTemplate)
    (hc : Connected d) :
    Connected (d.extendExternal p partnerTemplate partnerRay) := by
  obtain ⟨_, oldWalk⟩ := hc
  constructor
  · simp [OccurrenceDiagram.extendExternal]
  · intro i hi
    have hp : p.occurrence < d.instances.length := by
      by_cases h : p.occurrence < d.instances.length
      · exact h
      · have hl : d.instances[p.occurrence]? = none := by
          exact List.getElem?_eq_none.mpr (Nat.le_of_not_gt h)
        rw [hl] at hsource
        cases hsource
    have hm : ∀ edge, edge ∈ d.wiring →
        edge ∈ (d.extendExternal p partnerTemplate partnerRay).wiring := by
      intro edge he
      exact extendExternal_contains d p partnerTemplate partnerRay edge he
    have hlen : i < d.instances.length + 1 := by
      simpa [OccurrenceDiagram.extendExternal] using hi
    by_cases hold : i < d.instances.length
    · exact walk_mono hm (oldWalk i hold)
    · have heq : i = d.instances.length := by omega
      subst i
      have adj : Adjacent
          (d.extendExternal p partnerTemplate partnerRay)
          p.occurrence d.instances.length := by
        refine ⟨{ left := p,
            right := { occurrence := d.instances.length, ray := partnerRay } },
          ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp [OccurrenceDiagram.extendExternal]
      exact walk_trans (walk_mono hm (oldWalk p.occurrence hp))
        (Walk.cons _ _ _ adj (Walk.refl _))

/-- An internal new edge cannot break any existing path. -/
theorem connected_internal (d : OccurrenceDiagram)
    (p q : Port) (hc : Connected d) :
    Connected (d.extendInternal p q) := by
  obtain ⟨hne, oldWalk⟩ := hc
  constructor
  · simpa [OccurrenceDiagram.extendInternal] using hne
  · intro i hi
    have hm : ∀ edge, edge ∈ d.wiring →
        edge ∈ (d.extendInternal p q).wiring := by
      intro edge he
      exact extendInternal_contains d p q edge he
    exact walk_mono hm (oldWalk i (by simpa [OccurrenceDiagram.extendInternal] using hi))

/-- Structural steps preserve connectivity, independently of unification. -/
theorem connected_step {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram}
    (h : StructuralStep templates d e) (hc : Connected d) :
    Connected e := by
  cases h with
  | external p partner sourceTemplate hsource _ _ =>
      exact connected_external _ p partner.occurrence partner.ray sourceTemplate hsource hc
  | internal p q _ _ _ _ _ _ _ _ =>
      exact connected_internal _ p q hc

theorem connected_growth {Symbol : Type}
    (templates : List (Star Symbol))
    {d e : OccurrenceDiagram}
    (h : StructuralGrowth templates d e) (hc : Connected d) :
    Connected e := by
  induction h with
  | one h => exact connected_step templates h hc
  | next h _ ih => exact ih (connected_step templates h hc)

/-- Seed diagram contains one occurrence and is connected. -/
theorem connected_seed (template : Nat) :
    Connected { instances := [template], wiring := [] } := by
  constructor
  · simp
  · intro i hi
    have hi' : i < 1 := by simpa using hi
    have heq : i = 0 := by omega
    subst i
    exact Walk.refl 0

end OccurrenceGraph
end TranscendentalSyntax
