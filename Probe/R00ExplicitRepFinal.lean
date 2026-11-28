import Probe.R00ExplicitRep
import Probe.R00GenMultiCut

/-!
# Research probe (#58, C3): K3's explicit representative, unconditionally

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

`Probe/R00ExplicitRep.lean` proves the explicit representative given the generalised multi-link
composite, and `Probe/R00GenMultiCut.lean` proves that composite (`wiredCut_genMulti`).
- For every `f : FamHom (i :: l) (j :: l')`, the one constellation `explicitRays f` is an
  admissible arrow at the root placement, and `famK3F f` is its class (`explicitRep`).
- So it is a comonoid morphism `famObj (i :: l) → famObj (j :: l')` (`explicitRepCMor`).

`generalK3` is unchanged.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **K3's explicit representative**: `famK3F f` is the class of `explicitRays f`. -/
theorem explicitRep : ExplicitRepStatement hMGU :=
  explicitRep_of hMGU (wiredCut_genMulti hMGU)

/-- **The explicit constellation is a comonoid morphism** `famObj (i :: l) → famObj (j :: l')`. -/
theorem explicitRepCMor : ExplicitRepCMorStatement hMGU :=
  explicitRepCMor_of hMGU (wiredCut_genMulti hMGU)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
