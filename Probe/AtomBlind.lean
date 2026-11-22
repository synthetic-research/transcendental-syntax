import Calibration.LocatedOneClassSoundnessExamples

/-!
Probe (study only): over #350's `atomBasis`, the one-class semantics accepts the mistyped axiom
`⊢ X₀, X₁^⊥`. The basis ignores the atom index, so the axiom realisation for index 0 is also the
realisation of a link between `X₀` and `X₁^⊥`.
-/

namespace TranscendentalSyntax.MLL.ProbeAtomBlind

open SourceStellar LocatedOneClassSoundnessExamples

/-- **The mistyped axiom `[+s_u(X), −s_v(X)]` lies in `⟦X₀⟧¹_u ⅋ ⟦X₁^⊥⟧¹_v`** over `atomBasis`. -/
theorem mistyped_placed {u v : SequentVertex} (huv : u ≠ v) :
    atomBasis.placed [(.atom 0, u), (.negAtom 1, v)] (oneLinkingVehicle [(u, v)]) := by
  have e : atomBasis.placed [(.atom 0, u), (.negAtom 1, v)] =
      atomBasis.placed [(.atom 0, u), (.negAtom 0, v)] := by
    unfold OneClassBasis.placed
    rw [placedSites_cons, placedSites_cons, placedSites_cons, placedSites_cons]
    rfl
  rw [e]
  exact atomBasis_axiomRealised 0 u v huv

/-- **At the roots: the polarised vehicle of the mistyped linking is in `⟦⊢ X₀, X₁^⊥⟧¹`.** -/
theorem mistyped_sequent :
    atomBasis.sequent [.atom 0, .negAtom 1] (oneLinkingVehicle [((0, []), (1, []))]) :=
  mistyped_placed (u := (0, [])) (v := (1, [])) (by decide)

end TranscendentalSyntax.MLL.ProbeAtomBlind

#print axioms TranscendentalSyntax.MLL.ProbeAtomBlind.mistyped_sequent
