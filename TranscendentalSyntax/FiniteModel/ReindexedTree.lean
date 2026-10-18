import TranscendentalSyntax.FiniteModel.ReindexedLinearity

/-!
# The reindexed source spanning tree remains ray-injective

This module constructs a concrete tree-only occurrence diagram by
reordering the source-template inventory according to the complete
discovery order and readdressing every chosen original ray pair.

The constructed graph is NOT YET accompanied by a CertifiedTree
derivation. Here we verify its key extensional invariant: if the
original diagram is ray-injective, all reindexed selected edges are
pairwise port-disjoint and each has distinct endpoints.

The proof uses (1) source ray injectivity, (2) the witness-carrying
RayTrace.History, (3) complete discovery index coverage, and (4)
injectivity of the port readdressing function. It does not assume
the target is already a generated diagram.
-/

namespace TranscendentalSyntax
namespace ReindexedTree

def translatedPort (order : List Nat) (p : Port) : Port :=
  ⟨(FiniteReindexing.position order p.occurrence).getD 0, p.ray⟩

def translatedLink (order : List Nat) (pair : Port × Port) : Link :=
  ⟨translatedPort order pair.1, translatedPort order pair.2⟩

def diagram (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port)) : OccurrenceDiagram :=
  { instances := FiniteReindexing.instancesInOrder source order,
    wiring := chosen.map (translatedLink order) }

def PortDefined (order : List Nat) (p : Port) : Prop :=
  ∃ i, FiniteReindexing.position order p.occurrence = some i

def PairDefined (order : List Nat) (pair : Port × Port) : Prop :=
  PortDefined order pair.1 ∧ PortDefined order pair.2

theorem successful_move (order : List Nat) (p : Port)
    (h : PortDefined order p) :
    FiniteReindexing.movePort order p =
      some (translatedPort order p) := by
  obtain ⟨i,hi⟩ := h
  simp [FiniteReindexing.movePort, translatedPort, hi]

/-- Complete discovery means both ray positions of every selected
    original link have defined new occurrence indices. -/
theorem trace_ports_defined {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (order : List Nat) (chosen : List (Port × Port))
    (htrace : RayTrace.History catalog d [0] chosen order)
    (hcomplete : ∀ i, i < d.instances.length → i ∈ order) :
    ∀ pair ∈ chosen, PairDefined order pair := by
  intro pair hp
  obtain ⟨src,dst,_,hs,ht,_⟩ :=
    RayTrace.selected_in_original catalog d htrace pair hp
  have hpbound := OccurrenceBounds.lookup_in_bounds d pair.1 src hs
  have hqbound := OccurrenceBounds.lookup_in_bounds d pair.2 dst ht
  constructor
  · exact FiniteReindexing.position_complete order pair.1.occurrence
      (hcomplete pair.1.occurrence hpbound)
  · exact FiniteReindexing.position_complete order pair.2.occurrence
      (hcomplete pair.2.occurrence hqbound)

/-- All four inequalities between two selected original pairs are
    maintained by translating their actual occupied ray positions. -/
theorem translate_separated (order : List Nat)
    (a b : Port × Port)
    (h : TraceLinearity.Separated a b)
    (ha : PairDefined order a) (hb : PairDefined order b) :
    Link.Disjoint (translatedLink order a) (translatedLink order b) := by
  have hs := ReindexedLinearity.separated_transport order
    a.1 a.2 b.1 b.2
    (translatedPort order a.1) (translatedPort order a.2)
    (translatedPort order b.1) (translatedPort order b.2)
    h
    (successful_move order a.1 ha.1)
    (successful_move order a.2 ha.2)
    (successful_move order b.1 hb.1)
    (successful_move order b.2 hb.2)
  exact hs

private theorem translated_pairwise (order : List Nat)
    (chosen : List (Port × Port))
    (hsep : chosen.Pairwise TraceLinearity.Separated)
    (hdefined : ∀ pair ∈ chosen, PairDefined order pair) :
    (chosen.map (translatedLink order)).Pairwise Link.Disjoint := by
  induction chosen with
  | nil => simp
  | cons first rest ih =>
      cases hsep with
      | cons head tail =>
          apply List.Pairwise.cons
          · intro image himage
            obtain ⟨pair,hpair,himageEq⟩ := List.mem_map.mp himage
            subst image
            exact translate_separated order first pair
              (head pair hpair)
              (hdefined first (by simp))
              (hdefined pair (by simp [hpair]))
          · apply ih tail
            intro pair hp
            exact hdefined pair (by simp [hp])

/-- An original source link cannot be a self-link at the ray level
    if the source diagram is ray-injective. -/
theorem original_pair_distinct {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hi : OccurrenceLinearity.RayInjective d)
    (p q : Port) (hp : RayTrace.OriginalPair catalog d p q) :
    p ≠ q := by
  obtain ⟨src,dst,hlinked,_,_,_⟩ := hp
  obtain ⟨edge,he,hor⟩ := hlinked
  have hne := hi.2 edge he
  intro heq
  rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact hne (hl.trans (heq.trans hr.symm))
  · exact hne (hl.trans (heq.symm.trans hr.symm))

/-- The reindexed tree-only diagram has fully linear incident rays.
    This proof does not construct an operational generation certificate. -/
theorem tree_ray_injective {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (order : List Nat) (chosen : List (Port × Port))
    (hi : OccurrenceLinearity.RayInjective source)
    (htrace : RayTrace.History catalog source [0] chosen order)
    (hcomplete : ∀ i, i < source.instances.length → i ∈ order) :
    OccurrenceLinearity.RayInjective (diagram source order chosen) := by
  have hdefined := trace_ports_defined catalog source order chosen
    htrace hcomplete
  constructor
  · exact translated_pairwise order chosen
      (TraceLinearity.trace_pairwise catalog source hi htrace)
      hdefined
  · intro link hlink
    have hin : link ∈ chosen.map (translatedLink order) := by
      simpa [diagram] using hlink
    obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp hin
    subst link
    have hp := hdefined pair hpair
    have hold := original_pair_distinct catalog source hi pair.1 pair.2
      (RayTrace.selected_in_original catalog source htrace pair hpair)
    intro hself
    apply hold
    exact ReindexedLinearity.movePort_injective order
      pair.1 pair.2
      (translatedPort order pair.1) (translatedPort order pair.2)
      (successful_move order pair.1 hp.1)
      (successful_move order pair.2 hp.2)
      hself

end ReindexedTree
end TranscendentalSyntax
