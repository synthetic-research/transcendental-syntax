import Calibration.StableLocationsExamples
import TranscendentalSyntax.AssembledStablePair

/-!
# Two copies of `⊢ X⊥ ⅋ X`, assembled into `⊢ X⊥ ⅋ X, Y⊥ ⅋ Y`

A calibration of `AssembledStablePair` on #201's `parAxiom` (`⊢ X⊥ ⅋ X`: the axiom `(0, 1)` and the
par `2 = 0 ⅋ 1`), two copies side by side (`twoPars`, `ProofStructure.juxtapose`), for either
switching of each copy. The second copy proves `⊢ Y⊥ ⅋ Y` with `Y` a second copy of `X`; the
structures carry no formulas.

- **The structure** (`links`, `wellFormed_computed`, `wellFormed_assembled`, `conclusions`, by
  `decide` and by `wellFormed_juxtapose`). On `Fin 6`, the axioms `(0, 1)` and `(3, 4)`, the pars
  `2 = 0 ⅋ 1` and `5 = 3 ⅋ 4`, no tensor and no cut, and the conclusions `2` and `5`, in that order.
- **Names and roots** (`names`, `roots`). The first copy keeps `(0, ε)`, `(0, l)`, `(0, r)`; the
  second copy's names are `(1, ε)`, `(1, l)`, `(1, r)`. So the roots of the assembled test are
  `q_(0, ε)(X)` and `q_(1, ε)(X)`. #294's `stable_context` left both at `q_(0, ε)(X)`; the full shift
  moves the second (`root_shifted`), and the second copy's conclusion star, fully shifted, is the
  assembled structure's (`conclusionStar_shifted`).
- **The assembled pair** (`assembled_exists`, `sites`, `assembled`). The stable test, for the
  switching `[b, b']`, and the stable vehicle exist; the sites used are both copies', the second's
  shifted; and the pair is a colour-separated linear pair whose union lies in #292's `𝒰_L`.

Scope: the ray-injective reconstruction; no execution is computed here.
-/

namespace TranscendentalSyntax.MLL.AssembledStablePairExamples

open SourceStellar ProofStructure SiteRelocation ProofStructureTestExecutionExamples
  TestMembershipExamples ProofStructureTestUnionExamples StableLocationsExamples

/-- **The two copies side by side**, on the positions `Fin 6`: the second copy's positions are
`3`, `4` and `5`. -/
abbrev twoPars : ProofStructure 6 := parAxiom.juxtapose parAxiom

/-- **Its links**: the axioms `(0, 1)` and `(3, 4)`, the pars `2 = 0 ⅋ 1` and `5 = 3 ⅋ 4`. -/
theorem links :
    twoPars.axioms = [(0, 1), (3, 4)] ∧ twoPars.pars = [⟨2, 0, 1⟩, ⟨5, 3, 4⟩] ∧
      twoPars.tensors = [] ∧ twoPars.cuts = [] := by
  decide

/-- **It is well formed**, computed. -/
theorem wellFormed_computed : twoPars.WellFormed = true := by
  decide

/-- **And by `wellFormed_juxtapose`.** -/
theorem wellFormed_assembled : twoPars.WellFormed = true :=
  wellFormed_juxtapose wellFormed parAxiom_cutFree wellFormed parAxiom_cutFree

/-- **Its conclusions are `2` and `5`, in that order.** -/
theorem conclusions : twoPars.conclusions = [2, 5] := by
  decide

/-- **Its names**: the first copy keeps `(0, ε)`, `(0, l)`, `(0, r)`; the second copy's are shifted
to `(1, ε)`, `(1, l)`, `(1, r)`. -/
theorem names :
    twoPars.name? 2 = some (0, []) ∧ twoPars.name? 0 = some (0, [.left]) ∧
      twoPars.name? 1 = some (0, [.right]) ∧ twoPars.name? 5 = some (1, []) ∧
      twoPars.name? 3 = some (1, [.left]) ∧ twoPars.name? 4 = some (1, [.right]) := by
  decide

/-- **The roots of the assembled test are `q_(0, ε)(X)` and `q_(1, ε)(X)`**: the conclusion stars
of `2` and `5`. -/
theorem roots :
    twoPars.stableConclusionStar 2 =
        binaryStar (stableRay false (.position (0, []))) (vertexTerm (0, []) X) ∧
      twoPars.stableConclusionStar 5 =
        binaryStar (stableRay false (.position (1, []))) (vertexTerm (1, []) X) := by
  unfold stableConclusionStar positionSite
  rw [nameOf_eq (names.1), nameOf_eq (names.2.2.2.1)]
  exact ⟨rfl, rfl⟩

/-- **The full shift moves the root, and the relocation of #294 does not**: shifted past one
conclusion, `q_(0, ε)(X)` becomes `q_(1, ε)(X)`, while `SiteRelocation.ray` keeps it. -/
theorem root_shifted :
    fullRay 1 (vertexTerm (0, []) X) = vertexTerm (1, []) X ∧
      (shift 1).ray (vertexTerm (0, []) X) = vertexTerm (0, []) X :=
  ⟨fullRay_vertexTerm 1 (0, []), ray_plain _ (.app _ _ fun _ => plainTerm_X)⟩

/-- **The second copy's conclusion star, fully shifted, is the assembled one's.** -/
theorem conclusionStar_shifted :
    RawStar.mapRays (fullRay parAxiom.conclusions.length) (parAxiom.stableConclusionStar 2) =
      twoPars.stableConclusionStar 5 :=
  (stableConclusionStar_juxtapose_right named (by decide : (2 : Fin 3) ∈ parAxiom.live)).symm

/-- **The assembled test and vehicle exist**, for either switching of each copy, and are the first
copy's pair beside the second's fully shifted, up to presentation. -/
theorem assembled_exists (b b' : Bool) :
    ∃ Θ Θ', twoPars.stableTest? [b, b'] = some Θ ∧ twoPars.stableVehicle? = some Θ' := by
  obtain ⟨Φ', hΦ'⟩ := exists_stableTest b
  obtain ⟨Χ', hΧ'⟩ := exists_stableTest b'
  obtain ⟨Ψ', hΨ'⟩ := exists_stableVehicle
  obtain ⟨Θ, hΘ, -⟩ := stableTest?_juxtapose wellFormed parAxiom_cutFree named wellFormed named
    hΦ' hΧ'
  obtain ⟨Θ', hΘ', -⟩ := stableVehicle?_juxtapose wellFormed parAxiom_cutFree named wellFormed named
    hΨ' hΨ'
  exact ⟨Θ, Θ', hΘ, hΘ'⟩

/-- **The sites the assembled structure uses are both copies'**, the second's shifted. -/
theorem sites (ℓ : StableSite) : twoPars.UsesSite ℓ ↔ AssembledSite parAxiom parAxiom ℓ :=
  usesSite_juxtapose_iff wellFormed parAxiom_cutFree named wellFormed named ℓ

/-- **The assembled pair is a colour-separated linear pair, and its union lies in `𝒰_L`**, at the
sites of both copies. -/
theorem assembled {b b' : Bool} {Θ Θ' : RawConstellation signature}
    (hΘ : twoPars.stableTest? [b, b'] = some Θ) (hΘ' : twoPars.stableVehicle? = some Θ') :
    stableLocations.LinearPair selectStable (AssembledSite parAxiom parAxiom) Θ Θ' ∧
      stableLocations.LinearAt selectStable (AssembledSite parAxiom parAxiom)
        (Θ.disjointUnion Θ') := by
  obtain ⟨Φ', hΦ'⟩ := exists_stableTest b
  obtain ⟨Χ', hΧ'⟩ := exists_stableTest b'
  obtain ⟨Ψ', hΨ'⟩ := exists_stableVehicle
  exact ⟨assembled_linearPair wellFormed parAxiom_cutFree named wellFormed parAxiom_cutFree named
      (parAxiom_test b) parAxiom_vehicle hΦ' hΨ' (parAxiom_test b') parAxiom_vehicle hΧ' hΨ'
      hΘ hΘ',
    assembled_linearAt wellFormed parAxiom_cutFree named wellFormed parAxiom_cutFree named
      (parAxiom_test b) parAxiom_vehicle hΦ' hΨ' (parAxiom_test b') parAxiom_vehicle hΧ' hΨ'
      hΘ hΘ' (forest b) (forest b')⟩

end TranscendentalSyntax.MLL.AssembledStablePairExamples
