import Calibration.LocatedDenotationalCutExamples

/-!
# A typed, admitted atomic cut over the flip-closed `oneRayBasis`

A calibration for #58 (C3, after #317's review), a reconstruction (#58's evidence label 6): the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at #294's stable sites,
in #292's linear base, counting classes, under `hMGU`. It redoes #312's `composite_mem`, which
was over #303's `posBasis`, over #310's `oneRayBasis` (`{∅, [+s(X)], [−s(X)]}^⊥⊥` at every
address), the basis that realises every atomic axiom, meets #307's atomic test condition and is
flip-closed (#317's `oneRayBasis_flipClosed`).

`cutAxioms_oneRayBasis` collects, for #312's `cutPair` (two axioms `⊢ X₀, X₀^⊥` cut along `X₀^⊥`
and `X₀`):
- the premises' vehicle is the stable vehicle of the axiom and lies in `⟦⊢ X₀, X₀^⊥⟧` over
  `oneRayBasis`, and `P`, `Q` are that vehicle relocated by index (#312's `P_eq`, `Q_eq`);
- `cutPair` is well typed with the conclusions `X₀, X₀^⊥`, and one ax/cut step reduces it to an
  axiom (#312's `cutPair_typed`, `cutPair_reduces`);
- the composite `P ⊎ K ⊎ Q` is admissible (#312's `composite_admissible`, up to presentation);
- the executed composite lies in `⟦⊢ X₀, X₀^⊥⟧` over `oneRayBasis`.

The last point is not assumed: the execution is computed, up to equivalence of presentations, to
be the axiom vehicle (#312's `composite_execution`, through `stableTriple_execution`), and that
vehicle is realised over `oneRayBasis` (`oneRayBasis_axiom`). So membership comes from the
computed normal form and the realised axiom, not from a semantic cut rule.

**What is not claimed.** No denotational cut theorem over `oneRayBasis`, nor over flip-closed
bases: the composite here is one atomic cut of two translations, and its membership is read off
its normal form. #317's transport condition and #312's sufficiency argument are not used; that
argument is proved for `Δ` empty in #322 (`LinearCutTransport.cut_mem_of_transport`, with the
one-star multi-leaf transport `MultiLeafTransport.transport_leafPremise`), and exercised on a
compound cut in `TypedCompoundCutExamples`; `Δ` non-empty stays open.
-/

namespace TranscendentalSyntax.MLL.TypedCutExamples

open SourceStellar AxiomRealisationExamples RelocationNaturalityExamples SequentTestsExamples
  LocatedStructuralCompletenessExamples LocatedCompositionExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Over `oneRayBasis`, the executed composite of two axioms cut along an atom lies in
`⟦⊢ X₀, X₀^⊥⟧`**, as the realised axiom does. -/
theorem composite_mem_oneRayBasis :
    (oneRayBasis.sequent [.atom 0, .negAtom 0]).carrier
      (rayInjectiveExecutionRaw hMGU (compose P K Q) selectStable) :=
  let ⟨e⟩ := composite_execution hMGU
  IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ e.symm
    (oneRayBasis_axiom 0)

/-- **A typed, admitted atomic cut over the flip-closed `oneRayBasis`**: the basis is flip-closed;
the premises' vehicle is the axiom's stable vehicle, a member of `⟦⊢ X₀, X₀^⊥⟧`, relocated to
`P` and `Q`; the proof-structure is well typed and reduces to an axiom; the composite is
admissible; and its execution is a member of `⟦⊢ X₀, X₀^⊥⟧`. -/
theorem cutAxioms_oneRayBasis :
    oneRayBasis.FlipClosed ∧
      (axiomStructure.stableVehicle? = some axiomVehicle ∧
        (oneRayBasis.sequent [.atom 0, .negAtom 0]).carrier axiomVehicle ∧
        (SiteRelocation.reindex (swapIndex 1 2) swapIndex_injective).relocate axiomVehicle = P ∧
        (SiteRelocation.reindex (swapIndex 0 3) swapIndex_injective).relocate axiomVehicle = Q) ∧
      (cutPair.WellTyped cutPairLabel = true ∧
        cutPair.conclusions.map cutPairLabel = [.atom 0, .negAtom 0]) ∧
      (CutStep cutPair cutPairNormal ∧ cutPairNormal.cuts = []) ∧
      (stableLocations.LinearAt selectStable
          (sitesUnion (fun ℓ => ℓ = s 0 ∨ ℓ = s 1) (fun ℓ => ℓ = s 2 ∨ ℓ = s 3))
          (stableTriple (s 0) (s 2) (s 3) (s 1)) ∧
        Consumes (stableTriple (s 0) (s 2) (s 3) (s 1)) (fun ℓ => ℓ = s 2 ∨ ℓ = s 3)) ∧
      (oneRayBasis.sequent [.atom 0, .negAtom 0]).carrier
        (rayInjectiveExecutionRaw hMGU (compose P K Q) selectStable) :=
  ⟨LocatedDenotationalCutExamples.oneRayBasis_flipClosed, ⟨P_eq.1, oneRayBasis_axiom 0, P_eq.2, Q_eq⟩, cutPair_typed,
    cutPair_reduces, composite_admissible, composite_mem_oneRayBasis hMGU⟩

end TranscendentalSyntax.MLL.TypedCutExamples
