/-!
# Indexed fusion positions, independent of diagram semantics

A fusion position is a ray from the first or second star, excluding the
consumed index on that side. This is a *disjoint* sum of occurrences:
different positions can carry identical terms without being identified.

These are finite-index inventories alone. They do not assert ray-injective
diagram formation, a graph contraction, or the source-level actualisation
theorem. In particular, do not apply a two-star position sum to a selected
self-loop of one diagram occurrence: `LoopFusionPositions` is its inventory.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The unconsumed positions of two stars with distinguished consumed
indices. The sum tag records the side, and the subtype inequality
records the deletion. -/
abbrev FusionRayPositions {n m : Nat}
    (j : Fin n) (k : Fin m) :=
  {a : Fin n // a ≠ j} ⊕ {b : Fin m // b ≠ k}

/-- Both one-ray input stars lose their only index on fusion. -/
theorem fusionRayPositions_singletons_empty :
    ¬ Nonempty (FusionRayPositions
      (0 : Fin 1) (0 : Fin 1)) := by
  rintro ⟨p⟩
  rcases p with p | p
  · have h : p.val = (0 : Fin 1) := Fin.ext (by omega)
    exact p.property h
  · have h : p.val = (0 : Fin 1) := Fin.ext (by omega)
    exact p.property h

/-- Contraction of a graph self-loop uses *one* source star.
Both selected ray positions are removed from that single indexed family:
there is no disjoint union of two copies of the same occurrence. -/
abbrev LoopFusionPositions {n : Nat}
    (j k : Fin n) :=
  {a : Fin n // a ≠ j ∧ a ≠ k}

end TranscendentalSyntax.SourceStellar
