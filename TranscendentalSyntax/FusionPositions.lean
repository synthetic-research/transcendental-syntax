import TranscendentalSyntax.Indexing

/-!
# Indexed fusion positions, independent of diagram semantics

A fusion position is a ray from the first or second star, excluding the
consumed index on that side. This is a *disjoint* sum of occurrences:
different positions can carry identical terms without being identified.

The elementary equivalence below is about finite-index inventory alone.
It does not assert ray-injective diagram formation, a graph contraction,
or the source-level actualisation theorem. In particular, do not apply a
two-star position sum to a selected self-loop of one diagram occurrence.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The unconsumed positions of two stars with distinguished consumed
indices. The sum tag records the side, and the subtype inequality
records the deletion. -/
abbrev FusionRayPositions {n m : Nat}
    (j : Fin n) (k : Fin m) :=
  {a : Fin n // a ≠ j} ⊕ {b : Fin m // b ≠ k}

/-- The independent predicate on tagged *original* positions that
neither selected position survives. -/
def FusionPositionSurvives {n m : Nat}
    (j : Fin n) (k : Fin m) : Fin n ⊕ Fin m → Prop
  | .inl a => a ≠ j
  | .inr b => b ≠ k

/-- Exact equivalence between the newly indexed fused-star positions
and precisely the surviving tagged positions of the two old stars.
No diagram, connectivity, ray term, or variable substitution is involved. -/
def fusionRayPositionsEquiv {n m : Nat}
    (j : Fin n) (k : Fin m) :
    IndexBijection (FusionRayPositions j k)
      {p : Fin n ⊕ Fin m // FusionPositionSurvives j k p} where
  forward
    | .inl a => ⟨.inl a.val, a.property⟩
    | .inr b => ⟨.inr b.val, b.property⟩
  backward
    | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩
    | ⟨.inr b, hb⟩ => .inr ⟨b, hb⟩
  leftInv := by
    intro p
    cases p <;> rfl
  rightInv := by
    intro p
    rcases p with ⟨p, hp⟩
    cases p <;> rfl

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

/-- The loop case retains exactly the original ray positions other
than the two consumed positions, without ever duplicating a star. -/
def LoopPositionSurvives {n : Nat}
    (j k : Fin n) (a : Fin n) : Prop :=
  a ≠ j ∧ a ≠ k

/-- As with ordinary fusion, the loop inventory is a mathematical
subtype of the original indexed star, not a quotient by ray values. -/
def loopFusionPositionsBijection {n : Nat}
    (j k : Fin n) :
    IndexBijection (LoopFusionPositions j k)
      {a : Fin n // LoopPositionSurvives j k a} :=
  IndexBijection.identity _

end TranscendentalSyntax.SourceStellar
