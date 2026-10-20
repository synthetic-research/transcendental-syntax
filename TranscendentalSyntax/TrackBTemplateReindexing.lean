import TranscendentalSyntax.TrackBPairIso
import TranscendentalSyntax.TrackBWitnessMultiplicity

/-!
# Track B1.0 — the source-template reindexing ambiguity

The negative source labels 1 and 2 carry *equal star values* but are
different indexed-family occurrences. An involution interchanging
their source labels preserves the ground raw constellation and maps
the source vertex labels of the first one-edge witness to the second.

Such a permutation is NOT part of the repository's definition of
source-labelled diagram isomorphism or independent variable
alpha-renaming. In particular, no quotient by source-index
permutations is introduced here.

This supplies a concrete regression against accidentally treating
source-template label permutation as an innocuous presentation
equivalence while still claiming two output occurrences.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Involutive permutation of the two equal-valued *source slots*. -/
def swapNegativeSource (i : Nat) : Nat :=
  if i = 1 then 2 else if i = 2 then 1 else i

theorem swapNegativeSource_involutive (i : Nat) :
    swapNegativeSource (swapNegativeSource i) = i := by
  by_cases h1 : i = 1
  · subst i
    decide
  · by_cases h2 : i = 2
    · subst i
      decide
    · simp [swapNegativeSource, h1, h2]

/-- This source permutation fixes the raw ground constellation:
    it swaps two slots carrying literally the same star. -/
theorem swapNegativeSource_preserves_phi (i : Nat) :
    Φ (swapNegativeSource i) = Φ i := by
  by_cases h1 : i = 1
  · subst i
    rfl
  · by_cases h2 : i = 2
    · subst i
      rfl
    · simp [swapNegativeSource, h1, h2]

/-- The two canonical witnesses' vertex label maps are related by
    the involution on *source labels*, not by ordinary source-labelled
    diagram isomorphism. Their graph-vertex indices agree. -/
theorem swapNegativeSource_carries_vertex_labels
    (first : Bool) (v : Fin 2) :
    swapNegativeSource ((graphMap first).vertex v) =
      (graphMap (!first)).vertex v := by
  rcases splitFinTwo v with h | h
  · subst v
    cases first <;> decide
  · subst v
    cases first <;> decide

/-- The link's source and target labels are exchanged correctly.
    All source ray positions remain the same; no new target raw
    constellation or substituted/renamed term is being constructed. -/
theorem swapNegativeSource_carries_link_labels (first : Bool) :
    swapNegativeSource ((link first).source) = (link (!first)).source ∧
    swapNegativeSource ((link first).target) = (link (!first)).target := by
  cases first <;> decide

/-- The target rays of both links have the same ground value, despite
    occupying distinct source indices. -/
theorem negative_link_values_equal :
    (link true).right.value = (link false).right.value := by
  rfl

/-- Regression: identical source-star values, and even an
    inventory-preserving source-label permutation connecting the
    witnesses, do NOT imply their equality under the *currently
    chosen source-labelled diagram quotient*. -/
theorem swap_preserves_inventory_but_not_diagram_identity :
    (∀ i, Φ (swapNegativeSource i) = Φ i) ∧
    (∀ v : Fin 2,
       swapNegativeSource ((graphMap true).vertex v) =
         (graphMap false).vertex v) ∧
    chosenDiagram true ≠ chosenDiagram false := by
  refine ⟨swapNegativeSource_preserves_phi, ?_, distinctDiagramClasses⟩
  intro v
  exact swapNegativeSource_carries_vertex_labels true v

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
