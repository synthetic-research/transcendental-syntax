import TranscendentalSyntax.TrackBActiveSaturation
import TranscendentalSyntax.TrackBActivePairFixture

/-!
# Two distinct correct saturated active 2022 source classes with equal value

The selected nonempty colour set {c₀,c₁} gives two actually linked,
independent positive/negative source components. This theorem is a
source-level, unbounded, 2022-template-simple structural saturation
and correctness certificate, NOT an assertion about published Ex
output occurrence cardinality or published orthogonality poles.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Source class admissibility in the literal ES2022
template-indexed simple ray-link domain. -/
def ActiveTemplateClass
    (d : SourceDiagram (quotientOfRaw activeRaw) activeColours) : Prop :=
  ∃ δ : DiagramOver (quotientOfRaw activeRaw) activeColours,
    sourceDiagramOf δ = d ∧
    TemplateSimpleRayLinks δ.diagram.presentation

/-- Unbounded maximality in the chosen template-simple domain,
quantified over every source diagram class, not a candidate list. -/
def ActiveTemplateSaturated
    (d : SourceDiagram (quotientOfRaw activeRaw) activeColours) : Prop :=
  ActiveTemplateClass d ∧
    ∀ e : SourceDiagram (quotientOfRaw activeRaw) activeColours,
      ActiveTemplateClass e →
      SourceExtension d e → SourceExtension e d

/-- Both active one-link candidates are maximal among all 2022-style
template-simple source diagrams, including repetitions and arbitrary
raw alpha/graph representatives, without finite-size bounds. -/
theorem active_pair_globally_saturated (first : Bool) :
    ActiveTemplateSaturated (sourceDiagramOf (activeDiagram first)) := by
  constructor
  · exact ⟨activeDiagram first, rfl,
      activeDiagram_templateSimple first⟩
  · intro d hd hext
    obtain ⟨ε, heq, hsimple⟩ := hd
    obtain ⟨f⟩ := sourceExtension_all_presentations
      hext (activeDiagram first) ε rfl heq
    obtain ⟨iso⟩ :=
      active_oneLink_embedding_is_iso first ε f hsimple
    have hiso : sourceDiagramOf (activeDiagram first) =
        sourceDiagramOf ε :=
      sourceDiagram_eq_of_iso iso
    have hdeq : d = sourceDiagramOf (activeDiagram first) :=
      heq.symm.trans hiso.symm
    rw [hdeq]
    exact sourceExtension_refl _

/-- A complete principal whole-equation unifier exists for each
active linked diagram, establishing ES2022 correctness. -/
theorem active_pair_correct2022 (first : Bool) :
    (activeDiagram first).correct2022 :=
  ⟨(activePrincipal first).substitution,
    (activePrincipal first).solves⟩

/-- Genuine 2022-active source witness of the distinction between
two separate diagram-class output indices and identical ground
actualisation *values*. Both diagrams have one selected link.
The theorem avoids fixing any published Ex output counting policy. -/
theorem active_twoCorrectSaturatedSameOutput :
    ActiveTemplateSaturated
      (sourceDiagramOf (activeDiagram true)) ∧
    ActiveTemplateSaturated
      (sourceDiagramOf (activeDiagram false)) ∧
    (activeDiagram true).correct2022 ∧
    (activeDiagram false).correct2022 ∧
    sourceDiagramOf (activeDiagram true) ≠
      sourceDiagramOf (activeDiagram false) ∧
    (activePrincipal true).actualiseAt
      (activeNeutralWitness true) =
    (activePrincipal false).actualiseAt
      (activeNeutralWitness false) := by
  refine ⟨active_pair_globally_saturated true,
    active_pair_globally_saturated false,
    active_pair_correct2022 true,
    active_pair_correct2022 false,
    activePairSourceClassesDistinct, ?_⟩
  rw [activePrincipalActualisesNeutral true,
    activePrincipalActualisesNeutral false]

/-!
## Indexed 2022 active source outputs versus extensional value support

This is a *candidate source-class-indexed* two-element carrier and
its exact value pushforward, not a chosen interpretation of the
published execution occurrence indexing.
-/

def activeSourceIndex (b : Bool) :
    SourceDiagram (quotientOfRaw activeRaw) activeColours :=
  sourceDiagramOf (activeDiagram b)

/-- Source-class indexing keeps both actively linked components
distinct. This is not an imposed arbitrary artificial tag. -/
theorem activeSourceIndex_injective :
    Function.Injective activeSourceIndex := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact False.elim (activePairSourceClassesDistinct h.symm)
  · exact False.elim (activePairSourceClassesDistinct h)
  · rfl

def activeOutputValue (b : Bool) :
    ScopedTerm activeSignature (Fin 2) :=
  (activePrincipal b).actualiseAt (activeNeutralWitness b)

/-- The actualisation map forgets a genuine source-diagram class
distinction even though both diagrams have active selected links. -/
theorem activeOutputValue_not_injective :
    ¬ Function.Injective activeOutputValue := by
  intro hf
  have h : (true : Bool) = false := hf
    ((activePrincipalActualisesNeutral true).trans
      (activePrincipalActualisesNeutral false).symm)
  cases h

def ActiveOutputSupport (t : ScopedTerm activeSignature (Fin 2)) : Prop :=
  ∃ b : Bool, activeOutputValue b = t

/-- The extensional image of this two-class active source fibre
is exactly the one ground neutral ray a. -/
theorem activeOutputSupport_iff_singleton
    (t : ScopedTerm activeSignature (Fin 2)) :
    ActiveOutputSupport t ↔
      t = ScopedTerm.fromTerm (0 : Fin 2) activeNeutral := by
  constructor
  · rintro ⟨b, hb⟩
    exact hb.symm.trans (activePrincipalActualisesNeutral b)
  · intro ht
    exact ⟨true,
      (activePrincipalActualisesNeutral true).trans ht.symm⟩


end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
