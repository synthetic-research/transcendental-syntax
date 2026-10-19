import TranscendentalSyntax.TrackBExactQualifiedFibre

/-!
# Track B1.0 — explicit finite output-index carrier and pushforward

This file states the selected ray-injective ground witness census as
an actual *bijection* with Bool, not merely a list of two examples.
The resulting indexed output family pushes forward to multiplicity
two at the single ground residual a.

The representation and count are source-qualified *candidate*
semantics. They do not assert that the printed ES2022 execution
comprehension uses this witness quotient, nor define unrestricted Ex.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Exactly the saturated, correct, principal ground-a source witness
    classes of the selected ray-injective diagram subtheory. -/
abbrev QualifiedGroundWitness :=
  { d : SourceDiagram (quotientOfRaw Φ) C // QualifiedGroundA d }

/-- Source-diagram quotient occurrences indexed by the chosen negative
    source template (not by principal residual values). -/
def witnessOfBool (b : Bool) : QualifiedGroundWitness :=
  ⟨chosenDiagram b, chosen_qualified_ground_a b⟩

/-- The witness fibre has exactly two occurrences: we exhibit an
    actual bijection with Bool, using the global quotient census. -/
theorem witnessOfBool_bijective :
    Function.Injective witnessOfBool ∧ Function.Surjective witnessOfBool := by
  constructor
  · intro b c heq
    exact chosen_injective (congrArg Subtype.val heq)
  · intro w
    rcases (qualified_ground_a_iff_two_classes w.val).mp w.property with h | h
    · exact ⟨true, Subtype.ext h.symm⟩
    · exact ⟨false, Subtype.ext h.symm⟩

/-- The displayed ground residual shared by all qualified witnesses.
    The original checked canonical principal solutions are used,
    not a new generic execution function on arbitrary diagrams. -/
def groundA : ScopedTerm σ (Fin 2) :=
  ScopedTerm.fromTerm (0 : Fin 2) a

theorem canonical_output_is_groundA (b : Bool) :
    value b = groundA := by
  exact value_is_a b

/-- A finite multiplicity pushforward of the selected, proven-complete
    witness carrier: count qualified witness indices yielding t.
    For this special fixture this is two explicit equality tests; it
    is *not* an unrestricted or general source execution operator. -/
noncomputable def groundMultiplicity (t : ScopedTerm σ (Fin 2)) : Nat := by
  classical
  exact (if value true = t then 1 else 0) +
    (if value false = t then 1 else 0)

/-- Two genuinely different source witness classes push forward to
    the one ground actualisation; this is multiplicity, not support. -/
theorem groundMultiplicity_at_a : groundMultiplicity groundA = 2 := by
  classical
  simp [groundMultiplicity, canonical_output_is_groundA]

/-- No other residual value has a qualifying occurrence in the
    canonical two-element source witness carrier. -/
theorem groundMultiplicity_elsewhere
    (t : ScopedTerm σ (Fin 2))
    (hne : t ≠ groundA) : groundMultiplicity t = 0 := by
  classical
  have h : groundA ≠ t := Ne.symm hne
  simp [groundMultiplicity, canonical_output_is_groundA, h]

/-- At the level of support there is exactly one *value*, a; the
    pushforward above has multiplicity two on that same value. -/
theorem groundSupport_iff (t : ScopedTerm σ (Fin 2)) :
    valueSupport t ↔ t = groundA := by
  exact value_support_iff t

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
