import TranscendentalSyntax.FiniteModel.RayDiscovery

/-!
# Retaining the exact ray pairs selected by finite discovery

RayDiscovery.Growth already proves every new vertex was found through a
compatible source-diagram ray pair. This module extracts an explicit
*ordered list* of the original port pairs, with a proof that each pair
corresponds to an original link and is locally source-compatible.

The list is not a serialisation of the original entire link set:
it selects one tree edge per discovered non-root occurrence.
Its ray positions use the original occurrence indices and have
not been renamed to TreeGeneration's consecutive numbering.
-/

namespace TranscendentalSyntax
namespace RayTrace

/-- A concrete ray pair which is present (in either orientation) in the
    source diagram and locally matches its source-template rays. -/
def OriginalPair {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (p q : Port) : Prop :=
  ∃ source target,
    UndirectedSemantics.PairLinked d p q ∧
    d.instances[p.occurrence]? = some source ∧
    d.instances[q.occurrence]? = some target ∧
    TemplateCompatible catalog
      ⟨source, p.ray⟩ ⟨target, q.ray⟩

/-- Every recorded discovery step appends a concrete original ray pair. -/
inductive History {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    List Nat → List (Port × Port) → List Nat → Prop where
  | refl (xs : List Nat) : History catalog d xs [] xs
  | append {xs ys : List Nat} {chosen : List (Port × Port)}
      (previous : History catalog d xs chosen ys)
      (p q : Port)
      (hparent : p.occurrence ∈ ys)
      (hfresh : q.occurrence ∉ ys)
      (hwitness : OriginalPair catalog d p q)
      (hbound : q.occurrence < d.instances.length) :
      History catalog d xs (chosen ++ [(p,q)])
        (ys ++ [q.occurrence])

/-- Any ray-witnessed discovery proof can be reified as a finite list
    of concrete oriented (parent,child) positions from the source graph. -/
theorem extract {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat}
    (h : RayDiscovery.Growth catalog d xs ys) :
    ∃ chosen : List (Port × Port),
      History catalog d xs chosen ys := by
  induction h with
  | refl =>
      exact ⟨[], History.refl _⟩
  | append previous parent child hparent hfresh hwitness hbound ih =>
      obtain ⟨chosen, hpast⟩ := ih
      obtain ⟨p,q,source,target,heqp,heqq,hlink,hs,ht,hcompat⟩ := hwitness
      refine ⟨chosen ++ [(p,q)], ?_⟩
      have hstep := History.append hpast p q
        (by simpa [heqp] using hparent)
        (by simpa [heqq] using hfresh)
        (show OriginalPair catalog d p q from
          ⟨source,target,hlink,
            (by simpa [heqp] using hs),
            (by simpa [heqq] using ht),hcompat⟩)
        (by simpa [heqq] using hbound)
      simpa [heqq] using hstep

/-- Conversely, the explicit link list carries an ordinary ray-discovery
    history. Its witnesses cannot be invented without source-link evidence. -/
theorem forget {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : History catalog d xs chosen ys) :
    RayDiscovery.Growth catalog d xs ys := by
  induction h with
  | refl =>
      exact RayDiscovery.Growth.refl _
  | append previous p q hparent hfresh hwitness hbound ih =>
      obtain ⟨source,target,hlink,hs,ht,hcompat⟩ := hwitness
      have hmatching : RayDiscovery.CompatibleAdjacency catalog d
          p.occurrence q.occurrence :=
        ⟨p,q,source,target,rfl,rfl,hlink,hs,ht,hcompat⟩
      exact RayDiscovery.Growth.append ih p.occurrence q.occurrence
        hparent hfresh hmatching hbound

/-- Every selected pair still denotes a locally compatible original
    source-diagram link. This property rules out synthetic tree edges. -/
theorem selected_in_original {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : History catalog d xs chosen ys) :
    ∀ pair ∈ chosen, OriginalPair catalog d pair.1 pair.2 := by
  induction h with
  | refl =>
      intro pair hm
      cases hm
  | append previous p q hparent hfresh hwitness hbound ih =>
      intro pair hm
      rcases List.mem_append.mp hm with hold | hnew
      · exact ih pair hold
      · have hpair : pair = (p,q) := by simpa using hnew
        subst pair
        exact hwitness

/-- Each non-root discovery adds exactly one selected ray pair. -/
theorem chosen_count {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : History catalog d xs chosen ys) :
    chosen.length + xs.length = ys.length := by
  induction h with
  | refl => simp
  | append previous p q hparent hfresh hwitness hbound ih =>
      simp only [List.length_append, List.length_singleton]
      omega

/-- The ray-pair list records the discovery sequence exactly:
    its child indices are the suffix appended to the initial vertex list. -/
theorem chosen_children_order {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (h : History catalog d xs chosen ys) :
    ys = xs ++ chosen.map (fun pair => pair.2.occurrence) := by
  induction h with
  | refl => simp
  | append previous p q hparent hfresh hwitness hbound ih =>
      simpa [ih, List.map_append, List.append_assoc]

/-- Under local compatibility, a finite connected, index-valid source
    diagram admits an explicitly indexed list of distinct discovery-child
    ray pairs. The list has exactly one entry per non-root occurrence. -/
theorem exists_complete_trace {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hvalid : OccurrenceBounds.ValidIndices d)
    (hconnected : OccurrenceGraph.Connected d)
    (hlocal : SpanningExtraction.LocallyCompatible catalog d) :
    ∃ (order : List Nat) (chosen : List (Port × Port)),
      History catalog d [0] chosen order ∧
      order.Nodup ∧
      (∀ v ∈ order, v < d.instances.length) ∧
      (∀ v, v < d.instances.length → v ∈ order) ∧
      (chosen.map fun pair => pair.2.occurrence).Nodup ∧
      chosen.length + 1 = order.length := by
  obtain ⟨order,h,hn,hb,hc⟩ :=
    RayDiscovery.exists_complete_ray_order catalog d hvalid hconnected hlocal
  obtain ⟨chosen,ht⟩ := extract catalog d h
  have hchildren := chosen_children_order catalog d ht
  have hchildNodup : (chosen.map fun pair => pair.2.occurrence).Nodup := by
    have hfull : (([0] : List Nat) ++
        chosen.map (fun pair => pair.2.occurrence)).Nodup := by
      rw [← hchildren]
      exact hn
    exact (List.nodup_cons.mp (by simpa using hfull)).2
  exact ⟨order, chosen, ht, hn, hb, hc,
    hchildNodup, chosen_count catalog d ht⟩

end RayTrace
end TranscendentalSyntax
