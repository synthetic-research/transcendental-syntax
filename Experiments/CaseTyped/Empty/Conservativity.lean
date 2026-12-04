import Experiments.CaseTyped.Empty.Targets
import Experiments.CaseTyped.GeneratedLiftProofs
import Experiments.CaseTyped.Members

/-!
# R_c⁰: conservativity on the overlap with the base, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `Empty.conservativity` of
`CaseTyped.Empty.Targets`, the first of P2's order (the R_c⁺ Lean plan, issuecomment-7284732686,
l. 650: "Each starts with its conservativity theorem on the overlap with the base"). It is a proofs
module, apart from the specification, which was committed before it.

**What it proves.**
- *The fixed typing of lifted generated types is the lift of the generated fixed typing*
  (`arrowQuotientTyping_liftGenSort`), so the base's conservativity of members, case-defined arrows
  and `≃_c` (`CaseTyped.GeneratedLiftProofs`) reads at M⁰'s hom-types.
- *M⁰ on the `0`-free types is M_c^gen* (`zeroArrow_lift_iff`, `equivC_lift_iff`): between lifted
  generated types an arrow of M⁰ is exactly a case-defined arrow of `genSignature`, since RA adds
  only `∅`, which no member of `⊢ A^⊥, B` is at the generated types (D1-a, `arrowMembersRcShaped`:
  every member is R_c-shaped, so it has a star); and `≃_c` is the same at the two locations.
- *On inhabited types* the identity is the identity star (`zeroId_of_inhabited`), and for
  case-defined arrows the composites under Ex⁰ are the composites under freezing
  (`selectedComposite_iff_of_caseArrow`): both factors are R_c-shaped, so factors of H3c's fragment,
  each with a star, where the selected executions are the executions
  (`selectedConservativeNonempty`).
- *The target* (`conservativity_holds`), with the base's three shapes at `emptyBaseSignature`
  (`conservativeVerdicts_at`, `conservativeEquivC_at`, `conservativeArrows_at`).

**Source contract.** The target's: ET's record (issuecomment-7237443079), ll. 85–93; ET's report
(evidence/judgment-P1/ET), §1.7, R13, ll. 322–341; VET's report, §1.6, ll. 265–280, with its wording
repair, l. 279.

**What is not claimed.** That M⁰ on the inhabited types is equivalent to M_c^gen (VET's repair: only
equivalent, `1 + 0 ≅ 1`), which is the plan's item 6; DT's D4, GC's C3 or D1-b on the overlap.

**Choice.** `arrowQuotientTyping_liftGenSort`, `equivC_lift_iff` and `zeroId_of_inhabited` use none.
`zeroArrow_lift_iff` and `selectedComposite_iff_of_caseArrow` use `Classical.choice`, through
`exists_occurs_of_rcShaped`, which argues by contradiction, and the latter through the composites'
relocations and executions; `conservativity_holds` inherits it.

**Ledger** (plan §4). Scope: empty. Generated, proved: `conservativity_holds` (G2.FinSet, given
S0.*, S1.wire, S2.zero, S2.RA and S2.Ex0), so the target `conservativity` is proved;
`zeroArrow_lift_iff` and `equivC_lift_iff` (G2.FinSet, given S0.*, S2.zero and S2.RA);
`selectedComposite_iff_of_caseArrow` (G2.FinSet, given S0.*, S1.wire and S2.Ex0). Support, proved:
`arrowQuotientTyping_liftGenSort` (S0.sequent) and `zeroId_of_inhabited` (G2.notest). Supplied
here: nothing.

**Imports.** `CaseTyped.Empty.Targets`, for the target, and through it the scope's definitions,
`CaseTyped.CutDischarge` (`selectedConservativeNonempty_holds`, `PlainArrowShape.of_rcShaped`) and
`CaseTyped.GeneratedLift`; `CaseTyped.GeneratedLiftProofs`, for the base's three shapes of
conservativity at every signature and `arrowLocation_liftGenAtoms`; `CaseTyped.Members`, for D1-a
(`arrowMembersRcShaped_holds`), and through it `CaseTyped.InternalCompleteness`
(`exists_occurs_of_rcShaped`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-- **The fixed typing of two lifted generated types is the lift of their fixed typing** (support;
ledger S0.sequent): at the atoms `0` and `1`, and `none` elsewhere, on both sides. No choice. -/
theorem arrowQuotientTyping_liftGenSort (A B : CaseSort genSignature.Base) :
    arrowQuotientTyping (liftGenSort emptyBaseSignature A) (liftGenSort emptyBaseSignature B) =
      liftGenAtoms emptyBaseSignature (arrowTyping A B) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **Between lifted generated types, the arrows of M⁰ are the case-defined arrows of
`genSignature`** (generated; ledger G2.FinSet, given S0.*, S2.zero and S2.RA): RA adds only `∅`,
and `∅` is no member at the generated types, every member being R_c-shaped (D1-a), with a star. -/
theorem zeroArrow_lift_iff (A B : CaseSort genSignature.Base) (f : RawConstellation signature) :
    ZeroArrow (liftGenSort emptyBaseSignature A) (liftGenSort emptyBaseSignature B) f ↔
      CaseArrow (arrowTyping A B) 0 1 f := by
  have hc := (conservativeArrows_at emptyBaseSignature) (arrowTyping A B) 0 1 f
  unfold ZeroArrow RelaxedAdmissible
  rw [arrowQuotientTyping_liftGenSort]
  constructor
  · rintro ⟨hra | hempty, hmem⟩
    · exact hc.2.mp ⟨hra, hmem⟩
    · exfalso
      have hrc := (arrowMembersRcShaped_holds (arrowTyping A B) 0 1 A B rfl rfl f
        (hc.1.mp hmem)).1
      obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hrc
      simp [Occurs, hempty k] at hk
  · intro h
    have h' := hc.2.mpr h
    exact ⟨.inl h'.1, h'.2⟩

/-- **Between lifted generated types, `≃_c` at M⁰'s location is `≃_c` at `genSignature`'s**
(generated; ledger G2.FinSet, given S0.*, S2.zero and S2.RA): the location is the lift
(`arrowLocation_liftGenAtoms`), where `≃_c` is unchanged (`conservativeEquivC_at`). No choice. -/
theorem equivC_lift_iff (A B : CaseSort genSignature.Base) (f g : RawConstellation signature) :
    EquivC (zeroLocation (liftGenSort emptyBaseSignature A) (liftGenSort emptyBaseSignature B))
        f g ↔
      EquivC (arrowLocation (arrowTyping A B) 0 1) f g := by
  unfold zeroLocation
  rw [arrowQuotientTyping_liftGenSort, arrowLocation_liftGenAtoms]
  exact conservativeEquivC_at emptyBaseSignature _ f g

/-- **At an inhabited type, M⁰'s identity is the identity star** (support; ledger G2.notest). No
choice. -/
theorem zeroId_of_inhabited {A : ZeroSort} (h : inhabited A = true) :
    zeroId A = Fixtures.idArrow := by
  unfold zeroId
  exact ite_eq_left h

/-- **For case-defined arrows, the composites under Ex⁰ are the composites under freezing**
(generated; ledger G2.FinSet, given S0.*, S1.wire and S2.Ex0): both factors are R_c-shaped, so
factors of H3c's fragment (`PlainArrowShape.of_rcShaped`) with a star
(`exists_occurs_of_rcShaped`), and there the selected composites are the composites
(`selectedConservativeNonempty_holds`). -/
theorem selectedComposite_iff_of_caseArrow {A B C : ZeroSort} {f g E : RawConstellation signature}
    (hf : CaseArrow (arrowQuotientTyping A B) 0 1 f)
    (hg : CaseArrow (arrowQuotientTyping B C) 0 1 g) :
    SelectedCompositeExecution 1 f g E ↔ CompositeExecution 1 f g E :=
  (selectedConservativeNonempty_holds 1 f g
    (PlainArrowShape.of_rcShaped (A := A) (B := B) rfl rfl hf.1.toRcShaped)
    (PlainArrowShape.of_rcShaped (A := B) (B := C) rfl rfl hg.1.toRcShaped)
    (exists_occurs_of_rcShaped hf.1.toRcShaped) (exists_occurs_of_rcShaped hg.1.toRcShaped)).2 E

/-- **Conservativity on the overlap with the base** (generated; ledger G2.FinSet, given S0.*,
S1.wire, S2.zero, S2.RA and S2.Ex0; the target `Empty.conservativity`; ET record ll. 85–93; ET
report §1.7, R13; VET report §1.6): the base's three shapes at `emptyBaseSignature`, M⁰'s arrows
and `≃_c` on the `0`-free types, its identities and composites on the inhabited types. -/
theorem conservativity_holds : conservativity :=
  ⟨⟨conservativeVerdicts_at _, conservativeEquivC_at _, conservativeArrows_at _⟩,
    zeroArrow_lift_iff, equivC_lift_iff, fun _ h => zeroId_of_inhabited h,
    fun _ _ _ _ _ _ hf hg => selectedComposite_iff_of_caseArrow hf hg⟩

end TranscendentalSyntax.MLL.CaseTyped.Empty
