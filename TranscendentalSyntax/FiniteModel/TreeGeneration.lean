import TranscendentalSyntax.FiniteModel.Generation

/-!
# Ordered spanning-tree certificates for stellar occurrences

Study 20 constructs a connected diagram by choosing a spanning tree and
introducing fresh vertices along its edges. A `TreeBranch` is independent
data: a parent port, a child source-template index, and a child ray index.

`CertifiedTree` verifies the *ordered* tree presentation (parent exists,
parent ray unused, compatible child ray) without mentioning
`StructuralStep` or `StructuralGrowth`.

We prove that every certified tree is reachable from a one-star seed by
the operational grammar, and hence has a connected occurrence graph.

The open direction is to extract such an ordering/certificate from an
arbitrary connected, valid, ray-injective graph, up to reindexing and
orientation of occurrences and links.
-/

namespace TranscendentalSyntax
namespace TreeGeneration

structure TreeBranch where
  parent : Port
  childTemplate : Nat
  childRay : Nat
  deriving Repr

/-- Independent tree representation, using a sequence of parent/child data. -/
def realize (root : Nat) (branches : List TreeBranch) : OccurrenceDiagram :=
  branches.foldl
    (fun d b => d.extendExternal b.parent b.childTemplate b.childRay)
    (Generation.seed root)

@[simp] theorem realize_nil (root : Nat) :
    realize root [] = Generation.seed root := rfl

@[simp] theorem realize_snoc (root : Nat)
    (bs : List TreeBranch) (b : TreeBranch) :
    realize root (bs ++ [b]) =
      (realize root bs).extendExternal b.parent b.childTemplate b.childRay := by
  simp [realize, List.foldl_append]

/-- A certificate only refers to its independent branch representation and
    basic template/ray lookup predicates, not to operational reachability. -/
inductive CertifiedTree {Symbol : Type}
    (templates : List (Star Symbol)) (root : Nat) :
    List TreeBranch → Prop where
  | empty : CertifiedTree templates root []
  | append {bs : List TreeBranch} (b : TreeBranch) (source : Nat)
      (previous : CertifiedTree templates root bs)
      (parentExists :
        (realize root bs).instances[b.parent.occurrence]? = some source)
      (parentFree : (realize root bs).Free b.parent)
      (compatible : TemplateCompatible templates
        ⟨source, b.parent.ray⟩ ⟨b.childTemplate, b.childRay⟩) :
      CertifiedTree templates root (bs ++ [b])

/-- Reflexive transitive closure of valid structural steps.
    Kept distinct from `StructuralGrowth`, which excludes zero steps. -/
inductive Reachable {Symbol : Type}
    (templates : List (Star Symbol)) :
    OccurrenceDiagram → OccurrenceDiagram → Prop where
  | refl (d : OccurrenceDiagram) : Reachable templates d d
  | snoc {d e f : OccurrenceDiagram}
      (previous : Reachable templates d e)
      (next : StructuralStep templates e f) : Reachable templates d f

/-- Ordered spanning-tree construction is complete for certified branch
    sequences of arbitrary finite length. -/
theorem certified_reachable {Symbol : Type}
    (templates : List (Star Symbol)) (root : Nat)
    {bs : List TreeBranch} (h : CertifiedTree templates root bs) :
    Reachable templates (Generation.seed root) (realize root bs) := by
  induction h with
  | empty =>
      exact Reachable.refl _
  | append b source previous parentExists parentFree compatible ih =>
      rw [realize_snoc]
      exact Reachable.snoc ih
        (StructuralStep.external _ b.parent ⟨b.childTemplate, b.childRay⟩
          source parentExists parentFree compatible)

/-- Reachability preserves the independent walk-based connectedness. -/
theorem reachable_connected {Symbol : Type}
    (templates : List (Star Symbol)) {d e : OccurrenceDiagram}
    (h : Reachable templates d e)
    (hc : OccurrenceGraph.Connected d) :
    OccurrenceGraph.Connected e := by
  induction h with
  | refl => exact hc
  | snoc _ next ih =>
      exact OccurrenceGraph.connected_step templates next ih

/-- Every certified tree represents a connected finite diagram, without
    defining connectedness by reference to its certificate. -/
theorem certified_connected {Symbol : Type}
    (templates : List (Star Symbol)) (root : Nat)
    {bs : List TreeBranch} (h : CertifiedTree templates root bs) :
    OccurrenceGraph.Connected (realize root bs) := by
  exact reachable_connected templates
    (certified_reachable templates root h)
    (OccurrenceGraph.connected_seed root)

end TreeGeneration
end TranscendentalSyntax
