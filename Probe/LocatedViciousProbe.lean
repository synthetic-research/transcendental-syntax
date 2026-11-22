import Calibration.LocatedDenotationalCutExamples

/-!
# Probe: the located vicious circle has infinitely many classes

A scoping probe for #58's C3 cut-adequacy study, not a library module. At the stable sites, the
axiom `[+s₀(X), +s₁(X)]` beside the cut star `[−s₀(X), −s₁(X)]` joining its own two ends (the
located shape of ES2022 Example 4.21's stuck reduct, and of `CutAdequacyProbe.doubleCut₁`) has a
cyclic dependency graph, so finitely many correct saturated classes fail (counting classes, the
library's ray-injective execution). Syntactic cut elimination is stuck on the same shape.
-/

namespace TranscendentalSyntax.MLL.LocatedViciousProbe

open SourceStellar LocatedDenotationalCutExamples AxiomRealisationExamples

/-- The axiom on `s₀, s₁` and the cut star on the same two sites. -/
def vicious : List (End × End) :=
  [((true, axiomSite 0), (true, axiomSite 1)), ((false, axiomSite 0), (false, axiomSite 1))]

theorem vicious_nodup : (ends vicious).Nodup := by decide

/-- **Cyclic**: the two stars are linked twice, at `s₀` and at `s₁`. -/
theorem vicious_not_acyclic : ¬ DependencyAcyclic (ofEnds vicious) selectStable := by
  refine not_dependencyAcyclic_of_parallel (i := 0) (j := 1) (p := 0) (q := 0) (q' := 1) (p' := 1)
    (by decide) (by rw [rayRef_ofEnds]; rfl) (by rw [rayRef_ofEnds]; rfl) ?_
    (by rw [rayRef_ofEnds]; rfl) (by rw [rayRef_ofEnds]; rfl) ?_
  · exact dual_endRay_iff.mpr rfl
  · exact dual_endRay_iff.mpr rfl

/-- **Not finitely many classes**, by #238/#292's characterisation under at most one partner. -/
theorem vicious_not_finiteClasses : ¬ (ofEnds vicious).FiniteClasses selectStable := by
  have hloc : stableLocations.LocatedAt (fun _ => True) selectStable (ofEnds vicious) :=
    locatedAt_ofEnds fun _ _ => trivial
  rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    (supportBelow_ofEnds _) (atMostOnePartner_ofEnds vicious_nodup) hloc.renamingLinked]
  exact vicious_not_acyclic

end TranscendentalSyntax.MLL.LocatedViciousProbe
