import Calibration.EtaStructureCorrectnessExamples
import Calibration.StructureRepresentationExamples
import TranscendentalSyntax.StructureIsomorphism

/-!
# Isomorphisms of proof structures on structures built by hand: `right₆` and `etaStructure A`

A calibration of `StructureIsomorphism` (#58, C3), on the syntax alone: no constellation,
behaviour, orthogonality, stable vehicle or basis is used. The isomorphism is the library's
`ProofStructure.IsoVia`: a map of positions, injective on the live ones and onto the live ones of
the target, that carries the axioms and the cuts as unoriented pairs, and the tensor and par links,
each list up to order.

- **#310's `right₆`** (six positions listed by hand) is isomorphic to #315's
  `structureOf Γ₆ rightL` along `namePos`, labels included (`right₆_isoVia`). So the structure of
  `rightL` is `CorrectMLL`, transported from `right₆`'s computed correctness
  (`right₆_structure_correctMLL_of_iso`), and well typed by `Γ₆`'s labels, transported from
  `right₆`'s typing (`right₆_structure_wellTyped`). Reversing the order of `rightL` gives a
  structure isomorphic along the identity (`rightL_reverse_isoVia`).
- **Every `etaStructure A`** (#311) is isomorphic to the structure of its linking
  (`eta_isoVia`), so that structure is `CorrectMLL` for every `A`
  (`eta_structure_correctMLL_of_iso`), from #313's `EtaStructure.correctMLL`.
- **Well-formedness is preserved, not reflected** (`junk_isoVia`, `junk_wellFormed`): `IsoVia`
  constrains only the live positions, so a structure whose axiom has an end that is not live can
  be isomorphic to a well-formed one. This is why `IsoVia.wellFormed`, `IsoVia.correctMIX_eq` and
  `IsoVia.correctMLL_eq` assume that the source is well formed.

**Not claimed.** ES2022's Figure 24, Def 4.24 and Thms 4.25 and 4.26; ES2022's own notion of
isomorphism of proof structures, which the source does not define.
-/

namespace TranscendentalSyntax.MLL.StructureIsomorphismExamples

open ProofLikeStructure LocatedStructuralCompletenessExamples ProofLikeCompletenessExamples
  StructureRepresentationExamples

/-- **`right₆` is isomorphic to #315's `structureOf Γ₆ rightL`**, along `namePos`, with
`label₆` carried to `Γ₆`'s labels on the live positions. -/
theorem right₆_isoVia :
    ProofStructure.IsoVia (right₆.namePos Γ₆) right₆ (structureOf Γ₆ rightL) ∧
      ∀ v ∈ right₆.live, seqLabel Γ₆ (right₆.namePos Γ₆ v) = label₆ v := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact ProofStructure.isoVia_structureOf hwf hty hcut hΓ

/-- **`structureOf Γ₆ rightL` is `CorrectMLL`**, transported along the isomorphism. -/
theorem right₆_structure_correctMLL_of_iso : (structureOf Γ₆ rightL).CorrectMLL = true := by
  rw [right₆_isoVia.1.correctMLL_eq right₆_eligible.1]
  exact EtaStructureCorrectnessExamples.right₆_correctMLL

/-- **`structureOf Γ₆ rightL` is well typed by `Γ₆`'s labels**, transported from `right₆`'s typing
along the isomorphism. -/
theorem right₆_structure_wellTyped : (structureOf Γ₆ rightL).WellTyped (seqLabel Γ₆) = true := by
  rw [right₆_isoVia.1.wellTyped_eq right₆_eligible.1 right₆_isoVia.2]
  exact right₆_eligible.2.2.1

/-- **Reordering the linking gives an isomorphic structure**, along the identity. -/
theorem rightL_reverse_isoVia :
    ProofStructure.IsoVia id (structureOf Γ₆ rightL) (structureOf Γ₆ rightL.reverse) :=
  isoVia_id_of_linkEquiv ((LinkEquiv.refl rightL).perm (List.reverse_perm rightL).symm)

theorem rightL_isLinking : IsLinking Γ₆ rightL := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact ProofStructure.isLinking_linkingOf hwf hty hcut hΓ

/-- **The reordered structure is `CorrectMLL` too**, along the identity. -/
theorem rightL_reverse_correctMLL : (structureOf Γ₆ rightL.reverse).CorrectMLL = true := by
  rw [rightL_reverse_isoVia.correctMLL_eq (ProofLikeStructure.wellFormed rightL_isLinking)]
  exact right₆_structure_correctMLL_of_iso

variable (A : Formula)

/-- **`etaStructure A` is isomorphic to the structure of its linking**, for every `A`. -/
theorem eta_isoVia :
    ProofStructure.IsoVia ((etaStructure A).namePos [A, A.dual]) (etaStructure A)
      (structureOf [A, A.dual] ((etaStructure A).linkingOf (etaLabel A))) :=
  (ProofStructure.isoVia_structureOf EtaStructure.wellFormed EtaStructure.wellTyped rfl
    EtaStructure.conclusions_label).1

/-- **The structure of `etaStructure A`'s linking is `CorrectMLL`**, transported along the
isomorphism, for every `A`. -/
theorem eta_structure_correctMLL_of_iso :
    (structureOf [A, A.dual] ((etaStructure A).linkingOf (etaLabel A))).CorrectMLL = true := by
  rw [(eta_isoVia A).correctMLL_eq EtaStructure.wellFormed]
  exact EtaStructure.correctMLL

/-! ## Well-formedness is not reflected -/

/-- An axiom from a position that is not live, `2`, to the live position `1`. -/
def junk : ProofStructure 3 := ⟨[0, 1], [(2, 1)], [], [], []⟩

/-- One axiom between the two live positions. -/
def junkImage : ProofStructure 2 := ⟨[0, 1], [(0, 1)], [], [], []⟩

/-- `0` and `2` to `0`, and `1` to `1`: injective on the live positions `0` and `1`. -/
def collapse (v : Fin 3) : Fin 2 := ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩

/-- **`collapse` is an isomorphism of `junk` onto `junkImage`.** -/
theorem junk_isoVia : ProofStructure.IsoVia collapse junk junkImage :=
  ⟨by decide, by decide, ⟨_, .refl _, by decide⟩, by decide, by decide, ⟨[], .nil, .nil⟩⟩

/-- **The image is well formed and `CorrectMIX`; the source is neither.** -/
theorem junk_wellFormed : junk.WellFormed = false ∧ junkImage.WellFormed = true ∧
    junk.CorrectMIX = false ∧ junkImage.CorrectMIX = true := by
  decide

end TranscendentalSyntax.MLL.StructureIsomorphismExamples
