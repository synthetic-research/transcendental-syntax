import TranscendentalSyntax.FiniteModel.PermutedUnification

/-!
# Study 21 — Residual semantics under link reordering

The concrete indexed residual observes the occurrence inventory and
occupied ports, not the order of stored links. This file proves exact
list equality for every substitution under extensional link agreement.
-/

namespace TranscendentalSyntax
namespace LinkOrderResidual

/-- A port's Boolean occupancy test agrees with logical membership
    of the port in some existing link. -/
theorem portUsed_true_iff_used (d : OccurrenceDiagram) (p : Port) :
    OccurrenceResidual.portUsed d p = true ↔ d.Used p := by
  simp [OccurrenceResidual.portUsed, OccurrenceDiagram.Used,
    List.any_eq_true]

/-- SameLinks entails identical Boolean port usage, even without
    assuming the source wiring lists have equal lengths. -/
theorem portUsed_eq {d e : OccurrenceDiagram}
    (h : DiagramEquivalence.SameLinks d e) (p : Port) :
    OccurrenceResidual.portUsed d p =
      OccurrenceResidual.portUsed e p := by
  cases hd : OccurrenceResidual.portUsed d p with
  | false =>
      cases he : OccurrenceResidual.portUsed e p with
      | false => rfl
      | true =>
          have hu : e.Used p := (portUsed_true_iff_used e p).mp he
          have hu' : d.Used p := (DiagramEquivalence.used_iff h p).mpr hu
          have ht := (portUsed_true_iff_used d p).mpr hu'
          rw [hd] at ht
          cases ht
  | true =>
      cases he : OccurrenceResidual.portUsed e p with
      | false =>
          have hu : d.Used p := (portUsed_true_iff_used d p).mp hd
          have hu' : e.Used p := (DiagramEquivalence.used_iff h p).mp hu
          have ht := (portUsed_true_iff_used e p).mpr hu'
          rw [he] at ht
          cases ht
      | true => rfl

theorem residualWith_sameLinks {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : DiagramEquivalence.SameLinks d e)
    (ρ : Nat → Nat → Term Symbol) :
    OccurrenceResidual.residualWith catalog d ρ =
      OccurrenceResidual.residualWith catalog e ρ := by
  simp only [OccurrenceResidual.residualWith, h.sameInstances]
  simp only [portUsed_eq h]

end LinkOrderResidual
end TranscendentalSyntax
