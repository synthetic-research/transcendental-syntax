import Calibration.LocatedStructuralCompletenessExamples
import TranscendentalSyntax.EtaStructureCorrectness

/-!
# A typed proof-net that the one-ray basis accepts, and `right₆`'s own vehicle

A calibration of `EtaStructureCorrectness` (#58, C3). A reconstruction (#58's evidence label 6):
correctness is the library's Danos–Regnier criterion on ES2022 Def 4.23's switching graphs, proved
independently of the semantics; membership is in #292's linear base at the stable sites (counting
classes), on the library's ray-injective reconstruction, which ES2022 Def 2.16 does not ask for,
under #302's basis axioms.

- **One typed proof-net per formula, accepted by `R`** (`oneRayBasis_proofNet`). Over #310's
  one-ray basis `R = {∅, [+s(X)], [−s(X)]}^⊥⊥`, which realises every atomic axiom
  (`oneRayBasis_axiom`), `EtaStructure.proofNet_mem` holds outright: for every `A`,
  `etaStructure A` is well formed, well typed with the conclusions `A` and `A^⊥`, `CorrectMLL` and
  `CorrectMIX`, and its stable vehicle lies in `⟦⊢ A, A^⊥⟧`.
- **#310's correct linking of ES2022 Example 6.10, with its own vehicle** (#310's review, section
  3). `right₆`'s computed stable vehicle (`right₆_stableVehicle`), the list of its two link stars,
  presents the η-expanded raw vehicle of `X₁^⊥ ⅋ X₂^⊥`, the union of the two one-star link vehicles
  (`right₆_presentationEquivalent`, by `RawConstellation.ofListAppend`): an equivalence of
  presentations, not an equality. Since an indexed behaviour does not see presentations (#311's
  `EtaStructure.carrier_congr`), `right_mem_oneRayBasis` transfers to the structure's own vehicle:
  it lies in `⟦⊢ Γ₆⟧` over `R` (`right₆_mem_oneRayBasis`). `right₆` is also `CorrectMLL`, by
  computation (`right₆_correctMLL`). `right₆` is not `etaStructure (X₁^⊥ ⅋ X₂^⊥)`: its positions
  are numbered differently, so this is checked for it directly.

**Not claimed.** That the model accepts only correct structures: #310's wrong linking is one
rejection, and the converse is not proved. Figure 24's translation, Thm 6.7, Thm 6.11, cut.
-/

namespace TranscendentalSyntax.MLL.EtaStructureCorrectnessExamples

open SourceStellar EtaStructure LocatedStructuralCompletenessExamples

/-- **Over the one-ray basis, every `etaStructure A` is a typed proof-net that the model
accepts.** -/
theorem oneRayBasis_proofNet (A : Formula) :
    (etaStructure A).WellFormed = true ∧ (etaStructure A).WellTyped (etaLabel A) = true ∧
      (etaStructure A).conclusions.map (etaLabel A) = [A, A.dual] ∧
      (etaStructure A).CorrectMLL = true ∧ (etaStructure A).CorrectMIX = true ∧
      ∃ V, (etaStructure A).stableVehicle? = some V ∧ (oneRayBasis.sequent [A, A.dual]).carrier V :=
  proofNet_mem oneRayBasis oneRayBasis_axiom A

/-- **`right₆`'s computed stable vehicle presents the η-expanded raw vehicle**: the list of its
two link stars against the union of the two one-star link vehicles. -/
theorem right₆_presentationEquivalent :
    RawConstellation.PresentationEquivalent
      (RawConstellation.ofList
        [linkStar (1, [.left]) (0, [.left]), linkStar (1, [.right]) (0, [.right])])
      ((linkVehicle (1, [.left]) (0, [.left])).disjointUnion
        (linkVehicle (1, [.right]) (0, [.right]))) :=
  ⟨RawConstellation.ofListAppend [linkStar (1, [.left]) (0, [.left])]
    [linkStar (1, [.right]) (0, [.right])]⟩

/-- **`right₆`'s own stable vehicle lies in `⟦⊢ Γ₆⟧` over the one-ray basis.** -/
theorem right₆_mem_oneRayBasis :
    ∃ V, right₆.stableVehicle? = some V ∧ (oneRayBasis.sequent Γ₆).carrier V :=
  ⟨_, right₆_stableVehicle, (carrier_congr baseUniverse_linearBase _
    (RawConstellation.ofListAppend [linkStar (1, [.left]) (0, [.left])]
      [linkStar (1, [.right]) (0, [.right])])).mpr right_mem_oneRayBasis⟩

/-- **And `right₆` is correct for MLL**, by computation: every switching graph is a tree. -/
theorem right₆_correctMLL : right₆.CorrectMLL = true := by
  decide

end TranscendentalSyntax.MLL.EtaStructureCorrectnessExamples
