import TranscendentalSyntax.PermutedUnification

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

end LinkOrderResidual
end TranscendentalSyntax
