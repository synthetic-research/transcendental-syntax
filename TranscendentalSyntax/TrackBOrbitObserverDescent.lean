import TranscendentalSyntax.TrackBSourceIndexOrbit
import TranscendentalSyntax.TrackBPairIso

/-!
# Track B1.0 — exactly which observers descend through a witness orbit

The hypothetical source-index orbit defined in TrackBSourceIndexOrbit
collapses two different source-labelled saturated and correct diagram
classes even though both have the same principal ground residual.

Here "context" first means an EXPLICIT observer on certified source
witnesses, NOT an arbitrary ES2022 stellar test constellation.
We prove an iff: a proposition-valued observer factors through the
orbit exactly when it is invariant under the source-label swap.

We then test two independently specified observers:
* equality of the proved principal residual with an external term:
  invariant, hence factors through the orbit;
* whether the chosen canonical source diagram actually references the
  source-star index 1: not invariant, hence CANNOT factor.

This is a source-grounded obstruction to *provenance-sensitive*
interfaces, NOT a counterexample to congruence under source-defined
stellar execution contexts. Which external tests may address source
indices is a separate source semantics decision.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- An observer is constant on the two source-index swapped
qualified witness positions. -/
def SwapInvariant (P : QualifiedGroundWitness → Prop) : Prop :=
  ∀ w, P w ↔ P (swapQualifiedWitness w)

/-- Exact factorization through the hypothetical extra source-index
orbit quotient, using a Prop-valued external observer. -/
def FactorsThroughSourceIndexOrbit
    (P : QualifiedGroundWitness → Prop) : Prop :=
  ∃ Q : SourceIndexOrbit → Prop,
    ∀ w, P w ↔ Q (sourceIndexOrbitProjection w)

/-- The quotient identifies every qualified witness with its swap;
this is a property of the *proposed* quotient, not of source-labelled
diagram isomorphisms. -/
theorem sourceIndexOrbitProjection_swap
    (w : QualifiedGroundWitness) :
    sourceIndexOrbitProjection w =
      sourceIndexOrbitProjection (swapQualifiedWitness w) := by
  apply Quotient.sound
  exact Or.inr (swapQualifiedWitness_involutive w).symm

/-- Any observer that factors through the extra quotient must
be insensitive to the distinguished negative source index. -/
theorem factorsThroughOrbit_implies_swapInvariant
    (P : QualifiedGroundWitness → Prop)
    (h : FactorsThroughSourceIndexOrbit P) :
    SwapInvariant P := by
  obtain ⟨Q, hQ⟩ := h
  intro w
  calc
    P w ↔ Q (sourceIndexOrbitProjection w) := hQ w
    _ ↔ Q (sourceIndexOrbitProjection (swapQualifiedWitness w)) := by
      rw [sourceIndexOrbitProjection_swap w]
    _ ↔ P (swapQualifiedWitness w) :=
      (hQ (swapQualifiedWitness w)).symm

/-- Converse: every swap-invariant observer is well-defined on
the orbit quotient. This establishes the precise necessary AND
sufficient condition for observational descent. -/
theorem swapInvariant_implies_factorsThroughOrbit
    (P : QualifiedGroundWitness → Prop)
    (h : SwapInvariant P) :
    FactorsThroughSourceIndexOrbit P := by
  let Q : SourceIndexOrbit → Prop :=
    fun o => Quotient.liftOn o P (by
      intro a b hab
      apply propext
      rcases hab with heq | hswap
      · rw [heq]
      · calc
          P a ↔ P (swapQualifiedWitness b) := by rw [hswap]
          _ ↔ P b := (h b).symm)
  exact ⟨Q, by intro w; rfl⟩

theorem factorThroughOrbit_iff_swapInvariant
    (P : QualifiedGroundWitness → Prop) :
    FactorsThroughSourceIndexOrbit P ↔ SwapInvariant P :=
  ⟨factorsThroughOrbit_implies_swapInvariant P,
   swapInvariant_implies_factorsThroughOrbit P⟩

/-- An external equality test on the already certified ground
residual value, in a common source variable scope. -/
def ResidualValueObserver (t : ScopedTerm σ (Fin 2))
    (w : QualifiedGroundWitness) : Prop :=
  qualifiedGroundValue w = t

/-- Every residual-value equality observer factors, because all
qualified witnesses in the fixture have the SAME ground value. -/
theorem residualValueObserver_swapInvariant
    (t : ScopedTerm σ (Fin 2)) :
    SwapInvariant (ResidualValueObserver t) := by
  intro w
  unfold ResidualValueObserver
  rw [qualifiedGroundValue_eq_a, qualifiedGroundValue_eq_a]

theorem residualValueObserver_factors
    (t : ScopedTerm σ (Fin 2)) :
    FactorsThroughSourceIndexOrbit (ResidualValueObserver t) :=
  swapInvariant_implies_factorsThroughOrbit _
    (residualValueObserver_swapInvariant t)

/-- An index-addressed observation on a complete qualified source
witness: its CANONICAL source-labelled diagram presentation contains
an occurrence with source-star index 1.

The canonical presentation is justified by witnessOfBool_bijective,
not chosen independently per observation. The property refers to
ACTUAL source-labelled graph maps, not an arbitrary Boolean token.
This is a provenance observer; no stellar-context realization is
asserted here. -/
def UsesNegativeSourceIndexOne (w : QualifiedGroundWitness) : Prop :=
  ∃ v : Fin 2,
    (graphMap (qualifiedWitnessIndex w)).vertex v = 1

theorem canonicalTrue_uses_negativeSourceOne :
    UsesNegativeSourceIndexOne (witnessOfBool true) := by
  unfold UsesNegativeSourceIndexOne
  rw [qualifiedWitnessIndex_canonical]
  exact ⟨(1 : Fin 2), rfl⟩

theorem canonicalFalse_not_uses_negativeSourceOne :
    ¬ UsesNegativeSourceIndexOne (witnessOfBool false) := by
  unfold UsesNegativeSourceIndexOne
  rw [qualifiedWitnessIndex_canonical]
  rintro ⟨v, hv⟩
  rcases splitFinTwo v with h | h
  · rw [h] at hv
    exact (by decide : (graphMap false).vertex (0 : Fin 2) ≠ 1) hv
  · rw [h] at hv
    exact (by decide : (graphMap false).vertex (1 : Fin 2) ≠ 1) hv

/-- A source-index pinned observer distinguishes the two equal-value
producing witnesses. The swap does NOT preserve that observation. -/
theorem sourceIndexOne_observer_not_swapInvariant :
    ¬ SwapInvariant UsesNegativeSourceIndexOne := by
  intro h
  have ht := (h (witnessOfBool true)).mp
    canonicalTrue_uses_negativeSourceOne
  rw [swapQualifiedWitness_canonical] at ht
  exact canonicalFalse_not_uses_negativeSourceOne ht

/-- Consequently there can be no well-defined source-index-addressed
observer on the proposed orbit quotient agreeing with this
source-provenance observation at every certified witness. -/
theorem sourceIndexOne_observer_not_factorable :
    ¬ FactorsThroughSourceIndexOrbit UsesNegativeSourceIndexOne := by
  intro h
  exact sourceIndexOne_observer_not_swapInvariant
    (factorsThroughOrbit_implies_swapInvariant _ h)

/-- Fully explicit comparison: value equality descends, source
provenance does not. Both inspect the SAME admissible source diagram
carrier; only the chosen observer differs. -/
theorem residual_observation_factors_but_provenance_does_not :
    (∀ t : ScopedTerm σ (Fin 2),
       FactorsThroughSourceIndexOrbit (ResidualValueObserver t)) ∧
    ¬ FactorsThroughSourceIndexOrbit UsesNegativeSourceIndexOne :=
  ⟨residualValueObserver_factors,
   sourceIndexOne_observer_not_factorable⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
