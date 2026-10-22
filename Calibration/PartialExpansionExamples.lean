import Calibration.PreExecutionCounterexample
import TranscendentalSyntax.PartialExecutionExpansion
import TranscendentalSyntax.PartialExecutionEntries

/-!
# Expanding over an execution, with nothing executed first

A calibration of `PartialExecutionExpansion` and `PartialExecutionEntries` (#135,
gate 5, core parts 4b and 4d) on #180's constellation `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`, which is
objective (`PreExecutionCounterexample.objective`), with `A = {±a}` and nothing
executed first, `B` empty:
- the hypotheses of the saturation theorem hold: separation and normalisation hold
  for the empty selection (`RawConstellation.separated_empty`,
  `RawConstellation.normalising_empty`), and `{±a}` and the empty selection are
  closed under `op` and disjoint;
- so every correct saturated diagram over `Ex_∅(Φ)` for `{±a}` expands to a correct
  saturated diagram over `Φ` (`expansion_correct_saturated`), with the same entry in
  the execution (`expansion_entry`);
- each part of the expansion is one star (`part_single`): with nothing executed,
  there is no link.

Not checked here: a concrete expansion with a part of more than one star, such as
the three-vertex path of `[+a(X), +b(Y)] + [−b(0)] + [−a(Z)]` for `A = {a}`,
`B = {b}`, which needs that example's classes for `B` and the chosen variants of
the stars of its execution.
-/

namespace TranscendentalSyntax.SourceStellar.PartialExpansionExamples

open PreExecutionCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- No link of `Φ` for the empty selection. -/
theorem no_link_empty : DependencyEdge Φ (fun _ _ => False) → False :=
  fun e => HasSelectedColour.not_empty e.dual.1

/-- **Every correct saturated diagram over `Ex_∅(Φ)` for `{±a}` expands to a
correct saturated diagram over `Φ`.** -/
theorem expansion_correct_saturated
    (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ (fun _ _ => False))
      (fun p f => SA p f ∨ False))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => SA p f ∨ False))) :
    (expandedDiagram hMGU δ hi).correct2022 ∧
      RayInjectiveSaturated (⟨sourceDiagramOf (expandedDiagram hMGU δ hi),
        expandedDiagram_rayInjective hMGU δ hi⟩ :
          RayInjectiveDiagram (quotientOfRaw Φ) (fun p f => SA p f ∨ False)) :=
  ⟨expandedDiagram_correct hMGU δ hi hc,
    expandedDiagram_saturated hMGU δ hi objective (fun _ _ h => h) opClosed_empty
      (fun _ _ _ h => h) (RawConstellation.Separated.renamesSelected (Φ.separated_empty SA)) Φ.normalising_empty hsat⟩

/-- **Every correct saturated diagram over `Ex_∅(Φ)` for `{±a}` has the entry of its
expansion** (`rayInjectiveExecution_expansion_of_fragment`). -/
theorem expansion_entry
    (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ (fun _ _ => False))
      (fun p f => SA p f ∨ False))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => SA p f ∨ False))) :
    rayInjectiveExecution hMGU (presentedClass hMGU δ hi hc hsat) =
      rayInjectiveExecution hMGU
        (expandedClass hMGU δ hi hc (expansion_correct_saturated hMGU δ hi hc hsat).2) :=
  rayInjectiveExecution_expansion_of_fragment hMGU δ hi hc hsat objective (fun _ _ h => h)
    opClosed_empty (fun _ _ _ h => h) (RawConstellation.Separated.renamesSelected (Φ.separated_empty SA)) Φ.normalising_empty

/-- **Each part of the expansion is one star**: with nothing executed, every class
for the empty selection has one vertex. -/
theorem part_single
    (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ (fun _ _ => False))
      (fun p f => SA p f ∨ False))
    (v : Fin δ.presentation.graph.vertexCount) :
    ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.graph.vertexCount = 1 :=
  DiagramOver.vertexCount_eq_one_of_unlinked no_link_empty
    ((vertexClass hMGU δ v).aligned hMGU).diagram

end TranscendentalSyntax.SourceStellar.PartialExpansionExamples
