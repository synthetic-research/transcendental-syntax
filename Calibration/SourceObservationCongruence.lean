import Calibration.OrthogonalityExamples
import TranscendentalSyntax.Orthogonality

/-!
# Which source observations survive a change of presentation?

This calibration compares TWO actual source observations, under the
ray-injective execution of ES2022 Def 2.27 / thesis §49.42:

1. Execution-entry sets, and hence finiteness / single-entry
   orthogonality, are preserved in ANY disjoint-union context when
   we change one side by a genuine presentation equivalence.
   The union may have links across its sides: NO NoLinkAcross
   hypothesis is used in this transport result.
2. The original Roots operation does NOT factor through the general
   quotient of raw presentations into a Constellation, even if we
   fix the bound to two. Its source-proved witness has the SAME
   constellation but two different root stars.

These results do not claim that every source-contextual observation
is congruent, that the full printed Lemma 5.2 is valid, or that
quantum amplitudes arise from the syntax. They supply a source-typed
acceptance/rejection criterion for future observation candidates.

The positive results instantiate the existing source transport and
union theorems. The negative result uses the existing, checked
Roots counterexample, without redefining the source objects.
-/

namespace TranscendentalSyntax.SourceStellar.SourceObservationCongruence

variable {σ : Signature}
  {Φ Φ' Ψ : RawConstellation σ}
  {A : Bool → Nat → Prop}

/-- **Contextual positive result (right context).** Any genuine
presentation change of the left constellation preserves the
execution's SET of distinct entries after union with any Ψ.
This follows from exact source transport, not from assuming
that the context has no links with its argument. -/
theorem entries_preserved_in_right_context
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) A =
      rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ) A :=
  rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))

/-- The same source transport result with the candidate in the RIGHT
position of the union (left context). -/
theorem entries_preserved_in_left_context
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ) A =
      rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') A :=
  rayInjectiveExecutionEntries_presentationEquiv hMGU
    ((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion e)

/-- A single distinct entry in the execution of the union is
presentation-independent in every right context. This uses the
SET-based, ES2022 reading of the cardinality, not the thesis's
multiplicity of correct saturated diagram classes. -/
theorem orthogonal_one_preserved_in_context
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    OrthogonalOne hMGU A Φ Ψ ↔ OrthogonalOne hMGU A Φ' Ψ := by
  unfold OrthogonalOne
  rw [entries_preserved_in_right_context hMGU e]

/-- Source finiteness orthogonality, also SET-based, is congruent
under the same arbitrary contextual union. -/
theorem orthogonal_fin_preserved_in_context
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    OrthogonalFin hMGU A Φ Ψ ↔ OrthogonalFin hMGU A Φ' Ψ := by
  unfold OrthogonalFin
  rw [entries_preserved_in_right_context hMGU e]

/-- The stronger *single class* reading is also invariant: the
transported classes are related by a source-proved bijection,
not collapsed into their equal entries. -/
theorem orthogonal_one_classes_preserved_in_context
    (e : Φ.PresentationEquiv Φ') :
    OrthogonalOneClasses A Φ Ψ ↔ OrthogonalOneClasses A Φ' Ψ :=
  ⟨RawConstellation.SingleClass.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)),
   RawConstellation.SingleClass.of_presentationEquiv
      (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))⟩

/-- Likewise for finite *multiplicity of diagram classes*. -/
theorem orthogonal_fin_classes_preserved_in_context
    (e : Φ.PresentationEquiv Φ') :
    OrthogonalFinClasses A Φ Ψ ↔ OrthogonalFinClasses A Φ' Ψ :=
  ⟨RawConstellation.FiniteClasses.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)),
   RawConstellation.FiniteClasses.of_presentationEquiv
      (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))⟩

/-- **Negative result, on actual source terms.** There is NO
function on the quotient type Constellation rootsσ which agrees
with the source's RawConstellation.roots 2 on EVERY raw
presentation. This is not merely a generic warning about
quotients: the premise is refuted by the source's two explicit
presentations of ONE constellation, where the across-star
variable-sharing pattern changes the raw Roots output.

The fixed bound 2 is the support bound of the concrete fixture.
This theorem does not prohibit a REPAIRED roots operation on a
restricted domain or an enriched presentation-aware interface. -/
theorem roots_no_quotient_observer :
    ¬ ∃ observe :
        Constellation OrthogonalityExamples.rootsσ →
          UnorderedAlphaStar OrthogonalityExamples.rootsσ,
      ∀ R : RawConstellation OrthogonalityExamples.rootsσ,
        observe (quotientOfRaw R) = R.roots 2 := by
  rintro ⟨observe, h⟩
  obtain ⟨heq, hne⟩ :=
    OrthogonalityExamples.roots_depends_on_presentation
  apply hne
  calc
    OrthogonalityExamples.Φsame.roots 2 =
        observe (quotientOfRaw OrthogonalityExamples.Φsame) :=
      (h _).symm
    _ = observe (quotientOfRaw OrthogonalityExamples.Φapart) :=
      congrArg observe heq
    _ = OrthogonalityExamples.Φapart.roots 2 := h _

end TranscendentalSyntax.SourceStellar.SourceObservationCongruence
