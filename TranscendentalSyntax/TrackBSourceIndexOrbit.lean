import TranscendentalSyntax.TrackBFinitePushforward
import TranscendentalSyntax.TrackBTemplateReindexing

/-!
# Track B1.0 — explicit source-index symmetry versus witness identity

Over Φ=[a,+c]+[-c]₁+[-c]₂, the complete qualified
2020-style ray-injective witness carrier contains exactly two
source-labelled diagram classes, both actualising to ground a.

The permutation swapping the two equally valued negative source
slots preserves the raw constellation but does NOT preserve the
source-index-labelled identity of the two diagram classes.

Here we construct a *separate, hypothetical* orbit quotient of
this complete two-witness carrier. Under that quotient the two
classes become one orbit, even though each keeps the same residual.
This demonstrates a change in the exact-one-output observation
*within one fixed diagram admissibility domain*.

The orbit quotient is NOT asserted to be part of published Ex.
The theorem is an explicit adequacy obstruction to silently
quotienting source-star indices while keeping quantitative output.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Extract the unique Bool index of the complete, certified
source-diagram witness carrier (not of an arbitrary candidate list). -/
noncomputable def qualifiedWitnessIndex (w : QualifiedGroundWitness) : Bool :=
  Classical.choose (witnessOfBool_bijective.2 w)

theorem qualifiedWitnessIndex_spec (w : QualifiedGroundWitness) :
    witnessOfBool (qualifiedWitnessIndex w) = w :=
  Classical.choose_spec (witnessOfBool_bijective.2 w)

theorem qualifiedWitnessIndex_canonical (b : Bool) :
    qualifiedWitnessIndex (witnessOfBool b) = b :=
  witnessOfBool_bijective.1 (qualifiedWitnessIndex_spec _)

/-- The two negative source occurrences are interchanged, while the
underlying raw source inventory and residual ground a are unchanged. -/
noncomputable def swapQualifiedWitness (w : QualifiedGroundWitness) :
    QualifiedGroundWitness :=
  witnessOfBool (!(qualifiedWitnessIndex w))

theorem swapQualifiedWitness_canonical (b : Bool) :
    swapQualifiedWitness (witnessOfBool b) = witnessOfBool (!b) := by
  simp [swapQualifiedWitness, qualifiedWitnessIndex_canonical]

/-- The orbit action really corresponds, on both *canonical*
one-edge witnesses, to the inventory-preserving permutation of
source star indices; it is not an ordinary graph reindexing. -/
theorem negativeSourceSwap_inventory_and_canonical_vertex_labels :
    (∀ i, Φ (swapNegativeSource i) = Φ i) ∧
    (∀ b : Bool, ∀ v : Fin 2,
      swapNegativeSource ((graphMap b).vertex v) =
        (graphMap (!b)).vertex v) := by
  refine ⟨swapNegativeSource_preserves_phi, ?_⟩
  intro b v
  exact swapNegativeSource_carries_vertex_labels b v

theorem swapQualifiedWitness_involutive (w : QualifiedGroundWitness) :
    swapQualifiedWitness (swapQualifiedWitness w) = w := by
  obtain ⟨b, rfl⟩ := witnessOfBool_bijective.2 w
  simp [swapQualifiedWitness_canonical]

theorem swapQualifiedWitness_no_fixed_point (w : QualifiedGroundWitness) :
    swapQualifiedWitness w ≠ w := by
  obtain ⟨b, rfl⟩ := witnessOfBool_bijective.2 w
  rw [swapQualifiedWitness_canonical]
  intro h
  cases b with
  | false =>
    have hf : true = false :=
      witnessOfBool_bijective.1 (by simpa using h)
    cases hf
  | true =>
    have hf : false = true :=
      witnessOfBool_bijective.1 (by simpa using h)
    cases hf

/-- This output *value* is invariant under either choice of index
or the explicit source-index symmetry. It is not a new semantics of
principal actualisation for unrestricted constellations. -/
noncomputable def qualifiedGroundValue (w : QualifiedGroundWitness) :
    ScopedTerm σ (Fin 2) := value (qualifiedWitnessIndex w)

theorem qualifiedGroundValue_eq_a (w : QualifiedGroundWitness) :
    qualifiedGroundValue w = groundA :=
  canonical_output_is_groundA _

theorem swapQualifiedWitness_preserves_value (w : QualifiedGroundWitness) :
    qualifiedGroundValue (swapQualifiedWitness w) =
      qualifiedGroundValue w := by
  rw [qualifiedGroundValue_eq_a, qualifiedGroundValue_eq_a]

/-- A deliberately *alternative* source-index orbit relation:
    identify two qualified diagram classes if they are equal, or
    if the negative-slot swap carries one to the other. -/
def SourceIndexOrbitRel (a b : QualifiedGroundWitness) : Prop :=
  a = b ∨ a = swapQualifiedWitness b

theorem sourceIndexOrbit_refl (a : QualifiedGroundWitness) :
    SourceIndexOrbitRel a a :=
  Or.inl rfl

theorem sourceIndexOrbit_symm {a b : QualifiedGroundWitness}
    (h : SourceIndexOrbitRel a b) :
    SourceIndexOrbitRel b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [h, swapQualifiedWitness_involutive]

theorem sourceIndexOrbit_trans {a b c : QualifiedGroundWitness}
    (hab : SourceIndexOrbitRel a b)
    (hbc : SourceIndexOrbitRel b c) :
    SourceIndexOrbitRel a c := by
  rcases hab with hab | hab
  · subst a
    exact hbc
  · rcases hbc with hbc | hbc
    · subst b
      exact Or.inr hab
    · left
      calc
        a = swapQualifiedWitness b := hab
        _ = swapQualifiedWitness (swapQualifiedWitness c) := by rw [hbc]
        _ = c := swapQualifiedWitness_involutive c

def sourceIndexOrbitSetoid : Setoid QualifiedGroundWitness where
  r := SourceIndexOrbitRel
  iseqv := {
    refl := sourceIndexOrbit_refl
    symm := by
      intro a b h
      exact sourceIndexOrbit_symm h
    trans := by
      intro a b c h k
      exact sourceIndexOrbit_trans h k
  }

/-- The canonical two witnesses are *not* equal in the original
source-labelled quotient. -/
theorem canonical_qualified_witnesses_distinct :
    witnessOfBool true ≠ witnessOfBool false := by
  intro h
  exact Bool.noConfusion (witnessOfBool_bijective.1 h)

/-- They nevertheless lie in a *single* orbit after adding the
source-index permutation as a new identity relation. -/
theorem qualified_witnesses_related (a b : QualifiedGroundWitness) :
    SourceIndexOrbitRel a b := by
  obtain ⟨x, rfl⟩ := witnessOfBool_bijective.2 a
  obtain ⟨y, rfl⟩ := witnessOfBool_bijective.2 b
  cases x <;> cases y
  · exact Or.inl rfl
  · exact Or.inr (by simp [swapQualifiedWitness_canonical])
  · exact Or.inr (by simp [swapQualifiedWitness_canonical])
  · exact Or.inl rfl

abbrev SourceIndexOrbit :=
  Quotient sourceIndexOrbitSetoid

def sourceIndexOrbitProjection (w : QualifiedGroundWitness) :
    SourceIndexOrbit :=
  Quotient.mk sourceIndexOrbitSetoid w

theorem sourceIndexOrbit_singleton (a b : SourceIndexOrbit) :
    a = b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      exact Quotient.sound (qualified_witnesses_related a b)

theorem sourceIndexOrbit_nonempty :
    Nonempty SourceIndexOrbit :=
  ⟨sourceIndexOrbitProjection (witnessOfBool true)⟩

/-- Exactly-one carrier defined without choosing a noncanonical
enumeration or erasing the output index family. -/
def ExactlyOneCarrier (α : Type) : Prop :=
  ∃ x : α, ∀ y : α, y = x

/-- Exact source-labelled witness counting says there is *not*
exactly one; the alternative source-index orbit quotient has exactly
one. The underlying admissibility domain is unchanged. -/
theorem qualified_index_policies_disagree_on_exactly_one :
    (¬ ExactlyOneCarrier QualifiedGroundWitness) ∧
      ExactlyOneCarrier SourceIndexOrbit := by
  constructor
  · rintro ⟨w, unique⟩
    have h := (unique (witnessOfBool true)).trans
      (unique (witnessOfBool false)).symm
    exact canonical_qualified_witnesses_distinct h
  · refine ⟨sourceIndexOrbitProjection (witnessOfBool true), ?_⟩
    intro o
    exact sourceIndexOrbit_singleton o _

/-- Both identity policies remain finite in the strong sense
that Bool surjects onto the entire respective carrier. In this
fixture, finiteness is unaffected while the exactly-one observation
changes. These are *candidate* observations, not published poles. -/
theorem both_index_policies_bool_covered :
    (∃ f : Bool → QualifiedGroundWitness, Function.Surjective f) ∧
    (∃ g : Bool → SourceIndexOrbit, Function.Surjective g) := by
  constructor
  · exact ⟨witnessOfBool, witnessOfBool_bijective.2⟩
  · refine ⟨fun _ => sourceIndexOrbitProjection (witnessOfBool true), ?_⟩
    intro q
    exact ⟨true, sourceIndexOrbit_singleton _ q⟩

/-- Two unequal witness occurrences with equal ground residuals
are collapsed by the symmetry projection. Thus that projection
cannot preserve original output occurrence identity. -/
theorem sourceIndexOrbitProjection_not_injective :
    ¬ Function.Injective sourceIndexOrbitProjection := by
  intro hi
  have h := hi (sourceIndexOrbit_singleton
    (sourceIndexOrbitProjection (witnessOfBool true))
    (sourceIndexOrbitProjection (witnessOfBool false)))
  exact canonical_qualified_witnesses_distinct h

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
