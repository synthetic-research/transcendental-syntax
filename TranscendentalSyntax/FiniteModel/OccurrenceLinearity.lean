import TranscendentalSyntax.FiniteModel.OccurrenceBounds

/-!
# Occurrence-wise ray injectivity (Study 20, thesis §49.16)

The same ray occurrence may be incident to at most one link. This is
formalised independently through a Pairwise relation on the indexed
list of links, plus distinct endpoints of each link.

Preservation of this invariant under fresh-occurrence extension needs
valid occurrence indices: in an ill-formed raw diagram, the "fresh"
index `instances.length` could already be mentioned by a dangling
old link. We prove both index validity and ray injectivity for
every diagram reachable from a seed.
-/

namespace TranscendentalSyntax
namespace OccurrenceLinearity

def RayInjective (d : OccurrenceDiagram) : Prop :=
  d.wiring.Pairwise Link.Disjoint ∧
  ∀ link ∈ d.wiring, link.left ≠ link.right

private theorem pairwise_snoc
    (old : List Link) (newEdge : Link)
    (h : old.Pairwise Link.Disjoint)
    (disjoint : ∀ e ∈ old, Link.Disjoint e newEdge) :
    (old ++ [newEdge]).Pairwise Link.Disjoint := by
  induction old with
  | nil =>
      simp
  | cons first rest ih =>
      cases h with
      | cons head tail =>
          apply List.Pairwise.cons
          · intro edge he
            have hm : edge ∈ rest ∨ edge = newEdge := by
              simpa using he
            rcases hm with hr | hn
            · exact head edge hr
            · subst edge
              exact disjoint first (by simp)
          · apply ih tail
            intro edge he
            exact disjoint edge (by simp [he])

private theorem disjoint_external (d : OccurrenceDiagram)
    (hv : OccurrenceBounds.ValidIndices d)
    (p : Port) (childRay : Nat) (hp : d.Free p)
    (old : Link) (hold : old ∈ d.wiring) :
    Link.Disjoint old ⟨p, ⟨d.instances.length, childRay⟩⟩ := by
  obtain ⟨hl, hr⟩ := hv old hold
  have hleft : old.left ≠ p := by
    intro heq
    exact hp ⟨old, hold, Or.inl heq⟩
  have hright : old.right ≠ p := by
    intro heq
    exact hp ⟨old, hold, Or.inr heq⟩
  have hlnew : old.left ≠ ⟨d.instances.length, childRay⟩ := by
    intro heq
    have hi := congrArg Port.occurrence heq
    simp at hi
    omega
  have hrnew : old.right ≠ ⟨d.instances.length, childRay⟩ := by
    intro heq
    have hi := congrArg Port.occurrence heq
    simp at hi
    omega
  exact ⟨hleft, hlnew, hright, hrnew⟩

private theorem disjoint_internal (d : OccurrenceDiagram)
    (p q : Port) (hp : d.Free p) (hq : d.Free q)
    (old : Link) (hold : old ∈ d.wiring) :
    Link.Disjoint old ⟨p,q⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    exact hp ⟨old, hold, Or.inl heq⟩
  · intro heq
    exact hq ⟨old, hold, Or.inl heq⟩
  · intro heq
    exact hp ⟨old, hold, Or.inr heq⟩
  · intro heq
    exact hq ⟨old, hold, Or.inr heq⟩

theorem injective_seed (source : Nat) :
    RayInjective (Generation.seed source) := by
  constructor
  · simp [Generation.seed]
  · intro edge he
    cases he

theorem injective_external (d : OccurrenceDiagram)
    (p : Port) (childTemplate childRay source : Nat)
    (hs : d.instances[p.occurrence]? = some source)
    (hp : d.Free p)
    (hv : OccurrenceBounds.ValidIndices d)
    (hi : RayInjective d) :
    RayInjective (d.extendExternal p childTemplate childRay) := by
  obtain ⟨hpair, hneq⟩ := hi
  constructor
  · unfold OccurrenceDiagram.extendExternal
    exact pairwise_snoc d.wiring
      ⟨p, ⟨d.instances.length, childRay⟩⟩ hpair
      (disjoint_external d hv p childRay hp)
  · intro edge he
    have hm : edge ∈ d.wiring ∨
      edge = ⟨p, ⟨d.instances.length, childRay⟩⟩ := by
      simpa [OccurrenceDiagram.extendExternal] using he
    rcases hm with hold | heq
    · exact hneq edge hold
    · subst edge
      intro heq
      have hpidx := OccurrenceBounds.lookup_in_bounds d p source hs
      have hindex := congrArg Port.occurrence heq
      simp at hindex
      omega

theorem injective_internal (d : OccurrenceDiagram)
    (p q : Port) (hdiff : p.occurrence ≠ q.occurrence)
    (hp : d.Free p) (hq : d.Free q)
    (hi : RayInjective d) :
    RayInjective (d.extendInternal p q) := by
  obtain ⟨hpair, hneq⟩ := hi
  constructor
  · unfold OccurrenceDiagram.extendInternal
    exact pairwise_snoc d.wiring ⟨p,q⟩ hpair
      (disjoint_internal d p q hp hq)
  · intro edge he
    have hm : edge ∈ d.wiring ∨ edge = ⟨p,q⟩ := by
      simpa [OccurrenceDiagram.extendInternal] using he
    rcases hm with hold | heq
    · exact hneq edge hold
    · subst edge
      intro heq
      exact hdiff (congrArg Port.occurrence heq)

theorem injective_step {Symbol : Type}
    (catalog : List (Star Symbol)) {d e : OccurrenceDiagram}
    (step : StructuralStep catalog d e)
    (hv : OccurrenceBounds.ValidIndices d)
    (hi : RayInjective d) : RayInjective e := by
  cases step with
  | external p partner source hs hp _ =>
      exact injective_external _ p partner.occurrence partner.ray
        source hs hp hv hi
  | internal p q _ _ _ _ hdiff hp hq _ =>
      exact injective_internal _ p q hdiff hp hq hi

/-- Every generated diagram satisfies the thesis-style injectivity rule.
    No link may consume a ray already consumed by another link. -/
theorem injective_reachable {Symbol : Type}
    (catalog : List (Star Symbol)) (source : Nat)
    {d : OccurrenceDiagram}
    (h : TreeGeneration.Reachable catalog (Generation.seed source) d) :
    RayInjective d := by
  induction h with
  | refl => exact injective_seed source
  | snoc previous step ih =>
      exact injective_step catalog step
        (OccurrenceBounds.valid_reachable catalog source previous) ih

end OccurrenceLinearity
end TranscendentalSyntax
