import TranscendentalSyntax.Orientation

/-!
# Occurrence identifiers can be renamed in the independent link graph

An arbitrary connected diagram cannot generally be generated using its
original vertex names: fresh occurrences in the current grammar receive
consecutive indices. Study 20's converse consequently requires a formal
occurrence-reindexing argument.

This module formalizes the *graph* component of renaming for any map on
vertex identifiers and proves that graph walks are transported. Under a
bijection of Nat the graph-walk relation is transported in both directions.

CAUTION: `renameWiring` changes only endpoint labels, not the positional
source-template inventory. It is therefore NOT a whole-diagram isomorphism;
it is an intermediate graph theorem. Full semantic reindexing must also
permute the source-template inventory and local substitution environments.
-/

namespace TranscendentalSyntax
namespace GraphRenaming

def renamePort (f : Nat → Nat) (p : Port) : Port :=
  ⟨f p.occurrence, p.ray⟩

def renameLink (f : Nat → Nat) (link : Link) : Link :=
  ⟨renamePort f link.left, renamePort f link.right⟩

/-- A transport of graph edges only: occurrence templates stay positional. -/
def renameWiring (d : OccurrenceDiagram)
    (f : Nat → Nat) : OccurrenceDiagram :=
  { d with wiring := d.wiring.map (renameLink f) }

@[simp] theorem renamePort_id (p : Port) :
    renamePort id p = p := by
  cases p
  rfl

@[simp] theorem renameLink_id (link : Link) :
    renameLink id link = link := by
  cases link
  simp [renameLink]

@[simp] theorem renamePort_comp (f g : Nat → Nat) (p : Port) :
    renamePort g (renamePort f p) =
      renamePort (g ∘ f) p := by
  cases p
  rfl

@[simp] theorem renameLink_comp (f g : Nat → Nat) (link : Link) :
    renameLink g (renameLink f link) =
      renameLink (g ∘ f) link := by
  cases link
  simp [renameLink]

@[simp] theorem renameWiring_id (d : OccurrenceDiagram) :
    renameWiring d id = d := by
  cases d with
  | mk instances wiring =>
      change wiring.map (renameLink id) = wiring
      have hfun : renameLink id = id := by
        funext link
        exact renameLink_id link
      rw [hfun]
      simp

theorem renameWiring_comp (d : OccurrenceDiagram) (f g : Nat → Nat) :
    renameWiring (renameWiring d f) g =
      renameWiring d (g ∘ f) := by
  cases d with
  | mk instances wiring =>
      simp [renameWiring, List.map_map, Function.comp_def,
        renameLink_comp]

theorem adjacent_rename (d : OccurrenceDiagram) (f : Nat → Nat)
    {i j : Nat} (h : OccurrenceGraph.Adjacent d i j) :
    OccurrenceGraph.Adjacent (renameWiring d f) (f i) (f j) := by
  obtain ⟨link, he, endpoints⟩ := h
  refine ⟨renameLink f link, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨link, he, rfl⟩
  · rcases endpoints with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨congrArg f hl, congrArg f hr⟩
    · exact Or.inr ⟨congrArg f hl, congrArg f hr⟩

/-- Every finite undirected walk can be transported under any map of
    occurrence labels; injectivity is not needed for this direction. -/
theorem walk_rename (d : OccurrenceDiagram) (f : Nat → Nat)
    {i j : Nat} (h : OccurrenceGraph.Walk d i j) :
    OccurrenceGraph.Walk (renameWiring d f) (f i) (f j) := by
  induction h with
  | refl i => exact OccurrenceGraph.Walk.refl _
  | cons i j k edge _ ih =>
      exact OccurrenceGraph.Walk.cons _ _ _
        (adjacent_rename d f edge) ih

theorem renameWiring_inverse (d : OccurrenceDiagram)
    (f : Equiv Nat Nat) :
    renameWiring (renameWiring d f) f.symm = d := by
  rw [renameWiring_comp]
  have hf : (f.symm : Nat → Nat) ∘ (f : Nat → Nat) = id := by
    funext i
    exact f.symm_apply_apply i
  rw [hf]
  exact renameWiring_id d

/-- With a bijective relabeling, graph reachability is invariant. -/
theorem walk_rename_iff (d : OccurrenceDiagram)
    (f : Equiv Nat Nat) (i j : Nat) :
    OccurrenceGraph.Walk (renameWiring d f) (f i) (f j) ↔
      OccurrenceGraph.Walk d i j := by
  constructor
  · intro h
    have hh := walk_rename (renameWiring d f) f.symm h
    simpa [renameWiring_inverse] using hh
  · exact walk_rename d f

end GraphRenaming
end TranscendentalSyntax
