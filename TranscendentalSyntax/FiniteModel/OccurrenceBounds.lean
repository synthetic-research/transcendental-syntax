import TranscendentalSyntax.FiniteModel.OccurrenceInvariants

/-!
# Valid occurrence indices and genuinely fresh external extensions

Study 20's §49.16 uses fresh star occurrences. The raw `OccurrenceDiagram`
type does not enforce index well-formedness: old link endpoints may refer to
indices not yet in the occurrence inventory. Thus the numerical index
`d.instances.length` is *not automatically unused* in a raw diagram.

We introduce an independent occurrence-index validity judgment, prove it
holds for every diagram reachable from a seed, and derive freshness of the
next occurrence index.

Ray-position validity, global ray injectivity, connectedness, and joint
unification correctness are distinct predicates.
-/

namespace TranscendentalSyntax
namespace OccurrenceBounds

def ValidIndices (d : OccurrenceDiagram) : Prop :=
  ∀ edge ∈ d.wiring,
    edge.left.occurrence < d.instances.length ∧
    edge.right.occurrence < d.instances.length

theorem lookup_in_bounds (d : OccurrenceDiagram)
    (p : Port) (source : Nat)
    (h : d.instances[p.occurrence]? = some source) :
    p.occurrence < d.instances.length := by
  by_cases hb : p.occurrence < d.instances.length
  · exact hb
  · have hn : d.instances[p.occurrence]? = none := by
      simp [List.getElem?_eq_none, hb]
    rw [hn] at h
    cases h

theorem valid_seed (source : Nat) :
    ValidIndices (Generation.seed source) := by
  intro edge he
  cases he

theorem valid_external (d : OccurrenceDiagram)
    (p : Port) (childTemplate childRay source : Nat)
    (hs : d.instances[p.occurrence]? = some source)
    (hv : ValidIndices d) :
    ValidIndices (d.extendExternal p childTemplate childRay) := by
  intro edge he
  have hmem : edge ∈ d.wiring ∨
      edge = ⟨p, ⟨d.instances.length, childRay⟩⟩ := by
    simpa [OccurrenceDiagram.extendExternal] using he
  rcases hmem with hold | heq
  · obtain ⟨hl, hr⟩ := hv edge hold
    constructor
    · simpa [OccurrenceDiagram.extendExternal] using
        (Nat.lt_succ_of_lt hl)
    · simpa [OccurrenceDiagram.extendExternal] using
        (Nat.lt_succ_of_lt hr)
  · subst edge
    constructor
    · simpa [OccurrenceDiagram.extendExternal] using
        (Nat.lt_succ_of_lt (lookup_in_bounds d p source hs))
    · simp [OccurrenceDiagram.extendExternal]

theorem valid_internal (d : OccurrenceDiagram)
    (p q : Port) (source target : Nat)
    (hp : d.instances[p.occurrence]? = some source)
    (hq : d.instances[q.occurrence]? = some target)
    (hv : ValidIndices d) :
    ValidIndices (d.extendInternal p q) := by
  intro edge he
  have hmem : edge ∈ d.wiring ∨ edge = ⟨p,q⟩ := by
    simpa [OccurrenceDiagram.extendInternal] using he
  rcases hmem with hold | heq
  · simpa [OccurrenceDiagram.extendInternal] using hv edge hold
  · subst edge
    constructor
    · exact lookup_in_bounds d p source hp
    · exact lookup_in_bounds d q target hq

theorem valid_step {Symbol : Type}
    (catalog : List (Star Symbol)) {d e : OccurrenceDiagram}
    (h : StructuralStep catalog d e) (hv : ValidIndices d) :
    ValidIndices e := by
  cases h with
  | external p partner source hs _ _ =>
      exact valid_external _ p partner.occurrence partner.ray source hs hv
  | internal p q source target hs ht _ _ _ _ =>
      exact valid_internal _ p q source target hs ht hv

theorem valid_reachable {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat)
    {d : OccurrenceDiagram}
    (h : TreeGeneration.Reachable catalog (Generation.seed source) d) :
    ValidIndices d := by
  induction h with
  | refl => exact valid_seed source
  | snoc _ step ih => exact valid_step catalog step ih

/-- With valid existing occurrence indices, no old edge can touch the
    index assigned to the next fresh occurrence. -/
theorem fresh_index_unused (d : OccurrenceDiagram)
    (hv : ValidIndices d) (ray : Nat) :
    d.Free ⟨d.instances.length, ray⟩ := by
  intro hu
  obtain ⟨edge, he, hor⟩ := hu
  obtain ⟨hl, hr⟩ := hv edge he
  rcases hor with hleft | hright
  · have hindex := congrArg Port.occurrence hleft
    simp at hindex
    omega
  · have hindex := congrArg Port.occurrence hright
    simp at hindex
    omega

end OccurrenceBounds
end TranscendentalSyntax
