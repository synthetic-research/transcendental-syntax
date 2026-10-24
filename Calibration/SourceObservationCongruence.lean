import Calibration.ContextualSharingCensus
import Calibration.OrthogonalityExamples
import Calibration.RootsOrthogonalityExamples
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


/-!
## A fixed test separates equivalent presentations

The much stronger counterexample below uses the source's REAL
execution-based Roots orthogonality, not just the bare Roots star.
Even with one fixed test and the selected colour set, no
constellation-level predicate can agree with all raw test outcomes.
This refutes a deterministic quotient repair of the as-printed
reading, under both entry-count and diagram-class semantics.
-/

/-- Source-specific counterexample to treating the printed Roots
orthogonality against a fixed context as a predicate on the
quotient constellation. Both presentations have the same quotient,
but the very same test accepts one and rejects the other. -/
theorem roots_orthogonality_no_quotient_test
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists OneVariableExamples.σ (Fin n)) :
    ¬ ∃ accepts : Constellation OneVariableExamples.σ → Prop,
      ∀ R : RawConstellation OneVariableExamples.σ,
        accepts (quotientOfRaw R) ↔
          OrthogonalRoots hMGU OneVariableExamples.Sel
            R RootsOrthogonalityExamples.T := by
  rintro ⟨accepts, h⟩
  have ha : accepts (quotientOfRaw RootsOrthogonalityExamples.Ψa) :=
    (h _).2 (RootsOrthogonalityExamples.Ψa_orthogonalRoots hMGU)
  have hb : accepts (quotientOfRaw RootsOrthogonalityExamples.Ψb) :=
    RootsOrthogonalityExamples.Ψa_Ψb_quotient ▸ ha
  exact RootsOrthogonalityExamples.Ψb_not_orthogonalRoots hMGU ((h _).1 hb)

/-- The counterexample remains valid when the observation counts
distinct correct saturated source classes instead of just output
entries: multiplying the witnesses does not repair Roots descent. -/
theorem roots_classes_no_quotient_test
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists OneVariableExamples.σ (Fin n)) :
    ¬ ∃ accepts : Constellation OneVariableExamples.σ → Prop,
      ∀ R : RawConstellation OneVariableExamples.σ,
        accepts (quotientOfRaw R) ↔
          OrthogonalRootsClasses hMGU OneVariableExamples.Sel
            R RootsOrthogonalityExamples.T := by
  rintro ⟨accepts, h⟩
  have ha : accepts (quotientOfRaw RootsOrthogonalityExamples.Ψa) :=
    (h _).2 (RootsOrthogonalityExamples.Ψa_orthogonalRootsClasses hMGU)
  have hb : accepts (quotientOfRaw RootsOrthogonalityExamples.Ψb) :=
    RootsOrthogonalityExamples.Ψa_Ψb_quotient ▸ ha
  exact RootsOrthogonalityExamples.Ψb_not_orthogonalRootsClasses hMGU ((h _).1 hb)

/-!
## A diagnostic quotient-level completion, not a source repair

The original data support TWO canonical predicate-valued
completions, obtained by quantifying over representatives.
"May" and "must" are well-defined by construction, but they
disagree for the same concrete constellation and fixed test.
Neither is justified as the intended physical/source observation.
-/

/-- MAY: at least one presentation of this constellation passes the
source's printed, execution-based Roots test. -/
def MayOrthogonalRoots
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) (Q : Constellation σ)
    (T : RawConstellation σ) : Prop :=
  ∃ R : RawConstellation σ,
    quotientOfRaw R = Q ∧ OrthogonalRoots hMGU A R T

/-- MUST: every raw presentation of the same constellation passes
that fixed Roots test. A universal policy is different from MAY. -/
def MustOrthogonalRoots
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) (Q : Constellation σ)
    (T : RawConstellation σ) : Prop :=
  ∀ R : RawConstellation σ,
    quotientOfRaw R = Q → OrthogonalRoots hMGU A R T

/-- Both policies are quotient-level predicates, yet their values
disagree on the SOURCE example: the class represented by Ψa/Ψb
MAY pass the single fixed test T but does not MUST pass it. -/
theorem may_but_not_must_roots
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists OneVariableExamples.σ (Fin n)) :
    MayOrthogonalRoots hMGU OneVariableExamples.Sel
        (quotientOfRaw RootsOrthogonalityExamples.Ψa)
        RootsOrthogonalityExamples.T ∧
      ¬ MustOrthogonalRoots hMGU OneVariableExamples.Sel
        (quotientOfRaw RootsOrthogonalityExamples.Ψa)
        RootsOrthogonalityExamples.T := by
  constructor
  · exact ⟨_, rfl, RootsOrthogonalityExamples.Ψa_orthogonalRoots hMGU⟩
  · intro hall
    exact RootsOrthogonalityExamples.Ψb_not_orthogonalRoots hMGU
      (hall _ RootsOrthogonalityExamples.Ψa_Ψb_quotient.symm)

/-- Every source output of Roots on an arbitrary raw presentation
of Q is included in this *set-valued diagnostic*. This does NOT
choose a consistent sharing policy or reconstruct contextual
execution. -/
def RootSpectrum (Q : Constellation σ) (N : Nat)
    (s : UnorderedAlphaStar σ) : Prop :=
  ∃ R : RawConstellation σ,
    quotientOfRaw R = Q ∧ R.roots N = s

/-- The spectrum of the source fixture is NOT a singleton: the same
quotient constellation admits both shared and unshared cross-star
variable readings under the original Roots formula. -/
theorem roots_spectrum_nonunique :
    ∃ s t : UnorderedAlphaStar OrthogonalityExamples.rootsσ,
      RootSpectrum (quotientOfRaw OrthogonalityExamples.Φsame) 2 s ∧
      RootSpectrum (quotientOfRaw OrthogonalityExamples.Φsame) 2 t ∧
      s ≠ t := by
  obtain ⟨heq, hne⟩ :=
    OrthogonalityExamples.roots_depends_on_presentation
  refine ⟨OrthogonalityExamples.Φsame.roots 2,
    OrthogonalityExamples.Φapart.roots 2,
    ⟨_, rfl, rfl⟩, ⟨_, heq.symm, rfl⟩, hne⟩


/-!
## A context-indexed, source-faithful observational carrier

The carrier records the actual source execution-entry SET after
union with every possible test constellation of this signature.
Equality of this entire observation family is proved a congruence
for both sides of source union. That is stronger than comparing
isolated results, but does not establish full abstraction for all
possible source operations or any quantum interpretation.
-/

/-- The actual source execution-entry predicate in a test context. -/
def ContextualEntryObservation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) (R T : RawConstellation σ) :
    UnorderedAlphaStar σ → Prop :=
  rayInjectiveExecutionEntries hMGU (R.disjointUnion T) A

/-- A process equivalence requires equal execution-entry sets in
EVERY source disjoint-union context. This is not assumed to coincide
with source presentation equivalence or with physical equivalence. -/
def ContextuallyEntryEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) (R S : RawConstellation σ) : Prop :=
  ∀ T, ContextualEntryObservation hMGU A R T =
    ContextualEntryObservation hMGU A S T

/-- Original source presentation equivalence implies observational
indistinguishability under ALL those union contexts. -/
theorem presentation_implies_contextual_equivalence
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    ContextuallyEntryEquivalent hMGU A Φ Φ' := by
  intro T
  exact entries_preserved_in_right_context hMGU (Ψ := T) e

/-- Equivalence is established from equality of the entire family,
rather than stipulated through a new interpretation axiom. -/
def contextualEntrySetoid
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) : Setoid (RawConstellation σ) where
  r := ContextuallyEntryEquivalent hMGU A
  iseqv :=
    ⟨(fun _ _ => rfl),
      (fun h T => (h T).symm),
      (fun h k T => (h T).trans (k T))⟩

/-- Right union contexts preserve contextual observational equality.
The associator is a source presentation equivalence, not literal
equality of index interleavings. -/
theorem contextual_equivalence_union_right
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : ContextuallyEntryEquivalent hMGU A Φ Φ')
    (T : RawConstellation σ) :
    ContextuallyEntryEquivalent hMGU A
      (Φ.disjointUnion T) (Φ'.disjointUnion T) := by
  intro U
  calc
    ContextualEntryObservation hMGU A (Φ.disjointUnion T) U =
        ContextualEntryObservation hMGU A Φ (T.disjointUnion U) :=
      rayInjectiveExecutionEntries_presentationEquiv hMGU
        (RawConstellation.disjointUnion_assoc Φ T U)
    _ = ContextualEntryObservation hMGU A Φ' (T.disjointUnion U) :=
      h (T.disjointUnion U)
    _ = ContextualEntryObservation hMGU A (Φ'.disjointUnion T) U :=
      (rayInjectiveExecutionEntries_presentationEquiv hMGU
        (RawConstellation.disjointUnion_assoc Φ' T U)).symm

/-- Left union contexts also preserve equality: commute the source
union, use right congruence, then commute it back. -/
theorem contextual_equivalence_union_left
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : ContextuallyEntryEquivalent hMGU A Φ Φ')
    (T : RawConstellation σ) :
    ContextuallyEntryEquivalent hMGU A
      (T.disjointUnion Φ) (T.disjointUnion Φ') := by
  intro U
  calc
    ContextualEntryObservation hMGU A (T.disjointUnion Φ) U =
        ContextualEntryObservation hMGU A (Φ.disjointUnion T) U :=
      entries_preserved_in_right_context hMGU
        (RawConstellation.disjointUnion_comm T Φ)
    _ = ContextualEntryObservation hMGU A (Φ'.disjointUnion T) U :=
      contextual_equivalence_union_right hMGU h T U
    _ = ContextualEntryObservation hMGU A (T.disjointUnion Φ') U :=
      (entries_preserved_in_right_context hMGU
        (RawConstellation.disjointUnion_comm T Φ')).symm

/-- Congruence in both arguments of the actual source disjoint union,
including constellations whose ray colours permit linking. -/
theorem contextual_equivalence_union
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h₁ : ContextuallyEntryEquivalent hMGU A Φ Φ')
    {T T' : RawConstellation σ}
    (h₂ : ContextuallyEntryEquivalent hMGU A T T') :
    ContextuallyEntryEquivalent hMGU A
      (Φ.disjointUnion T) (Φ'.disjointUnion T') := by
  intro U
  exact (contextual_equivalence_union_right hMGU h₁ T U).trans
    (contextual_equivalence_union_left hMGU h₂ Φ' U)

/-- Observational equivalence classes of genuine source
constellations under all union tests, not a quotient that silently
chooses one representative of the printed Roots observation. -/
abbrev ContextualEntryClass
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) : Type :=
  Quotient (contextualEntrySetoid hMGU A)

/-- Source disjoint union genuinely lifts to a binary operation
on contextual observation classes, by the congruence theorem. -/
noncomputable def contextualClassUnion
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop)
    (x y : ContextualEntryClass hMGU A) :
    ContextualEntryClass hMGU A :=
  Quotient.liftOn₂ x y
    (fun R S => Quotient.mk (contextualEntrySetoid hMGU A)
      (R.disjointUnion S))
    (by
      intro R R' S S' hR hS
      apply Quotient.sound
      exact contextual_equivalence_union hMGU hR hS)

/-!
## Actual joint source-variable witness

In the upstream ContextualSharingCensus, two rays sharing X cannot
both match two different ground constants, whereas independently
scoped X and Y can. The failure/success is a fact about CORRECT
SATURATED SOURCE DIAGRAMS, not a stipulated phase interpretation.
-/

/-- Our contextual carrier distinguishes the actual source
joint-variable census: shared-variable execution is empty but the
independent-variable execution has the entry [c]. This witness
tests the carrier against the relevant sharing information. -/
theorem contextual_entries_detect_variable_sharing
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists ContextualSharingCensus.σ (Fin n)) :
    ¬ ContextuallyEntryEquivalent hMGU ContextualSharingCensus.C
        (ContextualSharingCensus.Φ true)
        (ContextualSharingCensus.Φ false) := by
  intro h
  let s : UnorderedAlphaStar ContextualSharingCensus.σ :=
    Quotient.mk _ ⟨1, fun _ => ContextualSharingCensus.c⟩
  have hWitness :
      rayInjectiveExecutionEntries hMGU
        (ContextualSharingCensus.Φ false)
        ContextualSharingCensus.C s :=
    ⟨ContextualSharingCensus.independentClass,
      ContextualSharingCensus.rayInjectiveExecution_independent
        hMGU ContextualSharingCensus.independentClass⟩
  have hF := rayInjectiveExecutionEntries_presentationEquiv
    (S := ContextualSharingCensus.C) hMGU
    (RawConstellation.disjointUnion_empty_right (ContextualSharingCensus.Φ false))
  have hT := rayInjectiveExecutionEntries_presentationEquiv
    (S := ContextualSharingCensus.C) hMGU
    (RawConstellation.disjointUnion_empty_right (ContextualSharingCensus.Φ true))
  have hJoint :
      ContextualEntryObservation hMGU ContextualSharingCensus.C
        (ContextualSharingCensus.Φ false)
        (emptyConstellation ContextualSharingCensus.σ) s := by
    change rayInjectiveExecutionEntries hMGU
      ((ContextualSharingCensus.Φ false).disjointUnion
        (emptyConstellation ContextualSharingCensus.σ))
      ContextualSharingCensus.C s
    rw [hF]
    exact hWitness
  have hEq := congrFun (h (emptyConstellation ContextualSharingCensus.σ)) s
  have hShared :
      ContextualEntryObservation hMGU ContextualSharingCensus.C
        (ContextualSharingCensus.Φ true)
        (emptyConstellation ContextualSharingCensus.σ) s := by
    rw [hEq]
    exact hJoint
  have hActual :
      rayInjectiveExecutionEntries hMGU
        (ContextualSharingCensus.Φ true) ContextualSharingCensus.C s := by
    change rayInjectiveExecutionEntries hMGU
      ((ContextualSharingCensus.Φ true).disjointUnion
        (emptyConstellation ContextualSharingCensus.σ))
      ContextualSharingCensus.C s at hShared
    rwa [hT] at hShared
  obtain ⟨d, _⟩ := hActual
  exact ContextualSharingCensus.shared_no_class d


/-!
## Sharing detected by one NONEMPTY external context

The previous census sensitivity statement compares the two already
assembled source executions at the empty context. We now genuinely
decompose the SAME original census into a subject and a fixed,
nonempty source test. The subject contains the centre star and the
q(a/b) side's existing q(b) test; the external context supplies
the p(a) test. Under the source's exact union indexing, the result
is definitionally the census input after a finite index check.
Nothing is added to, or removed from, the original source calculus.
-/

/-- Centre with the q-side test, leaving p(a) as an external probe. -/
def sharingSubject (b : Bool) : RawConstellation ContextualSharingCensus.σ :=
  fun i =>
    if i = 0 then (ContextualSharingCensus.Φ b) 0
    else if i = 1 then (ContextualSharingCensus.Φ b) 2
    else none

/-- The fixed, nonempty p-side source test. -/
def sharingProbe : RawConstellation ContextualSharingCensus.σ :=
  fun i => if i = 0 then (ContextualSharingCensus.Φ false) 1 else none

/-- This is a literal split of the actual census at its 0,1,2
indices, not an abstract analogy. Both subjects use the SAME probe. -/
theorem sharing_subject_probe_is_census (b : Bool) :
    (sharingSubject b).disjointUnion sharingProbe =
      ContextualSharingCensus.Φ b := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have h0 : k + 3 ≠ 0 := by omega
    have h1 : k + 3 ≠ 1 := by omega
    have h2 : k + 3 ≠ 2 := by omega
    by_cases he : (k + 3) % 2 = 0
    · have hd0 : (k + 3) / 2 ≠ 0 := by omega
      have hd1 : (k + 3) / 2 ≠ 1 := by omega
      simp [RawConstellation.disjointUnion, he, sharingSubject,
        hd0, hd1, ContextualSharingCensus.Φ, h0, h1, h2]
    · have hd0 : (k + 3) / 2 ≠ 0 := by omega
      simp [RawConstellation.disjointUnion, he, sharingProbe,
        hd0, ContextualSharingCensus.Φ, h0, h1, h2]

/-- A genuinely EXTERNAL fixed source test separates the same
sharing variants. The result uses the source's real
correct-saturated diagram census and its output theorem. -/
theorem fixed_probe_detects_variable_sharing
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists ContextualSharingCensus.σ (Fin n)) :
    ¬ ContextuallyEntryEquivalent hMGU ContextualSharingCensus.C
        (sharingSubject true) (sharingSubject false) := by
  intro h
  let s : UnorderedAlphaStar ContextualSharingCensus.σ :=
    Quotient.mk _ ⟨1, fun _ => ContextualSharingCensus.c⟩
  have hind :
      ContextualEntryObservation hMGU ContextualSharingCensus.C
        (sharingSubject false) sharingProbe s := by
    change rayInjectiveExecutionEntries hMGU
      ((sharingSubject false).disjointUnion sharingProbe)
      ContextualSharingCensus.C s
    rw [sharing_subject_probe_is_census]
    exact ⟨ContextualSharingCensus.independentClass,
      ContextualSharingCensus.rayInjectiveExecution_independent
        hMGU ContextualSharingCensus.independentClass⟩
  have hEq := congrFun (h sharingProbe) s
  have hshared :
      ContextualEntryObservation hMGU ContextualSharingCensus.C
        (sharingSubject true) sharingProbe s := by
    rw [hEq]
    exact hind
  have hactual :
      rayInjectiveExecutionEntries hMGU
        (ContextualSharingCensus.Φ true) ContextualSharingCensus.C s := by
    change rayInjectiveExecutionEntries hMGU
      ((sharingSubject true).disjointUnion sharingProbe)
      ContextualSharingCensus.C s at hshared
    rwa [sharing_subject_probe_is_census] at hshared
  obtain ⟨d, _⟩ := hactual
  exact ContextualSharingCensus.shared_no_class d

end TranscendentalSyntax.SourceStellar.SourceObservationCongruence
