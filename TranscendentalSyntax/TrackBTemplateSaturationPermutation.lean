import TranscendentalSyntax.TrackBRestrictedSaturationPermutation
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Track B — template-indexed source simplicity and restricted saturation

ES2022 Definition 2.16 specifies ray-link graph nodes using source
template ports (source star index, ray position). We show that
an involutive permutation of source star indices preserves and
reflects the literal TemplateSimpleRayLinks predicate because
it induces an injective map of these template-indexed ports.

The property is then transported through ALL raw representatives
of the quotient-level constellation using the reindexing action
of TrackBQuotientSourcePermutation.

This defines an explicit TEMPLATE-SIMPLE candidate saturation
domain. It does not assert that source execution Ex uses our
chosen witness quotient or that execution multiplicity is settled.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

def templatePortPermute (π : Nat → Nat)
    (p : TemplateRayPort) : TemplateRayPort :=
  ⟨π p.starIndex, p.position⟩

theorem templatePortPermute_injective
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i) :
    Function.Injective (templatePortPermute π) := by
  intro a b hab
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  have hi : π i = π k :=
    congrArg TemplateRayPort.starIndex hab
  have hj : j = l :=
    congrArg TemplateRayPort.position hab
  have hidx := congrArg π hi
  rw [hinv, hinv] at hidx
  cases hidx
  cases hj
  rfl

/-- Both template-level edge endpoints genuinely commute with
source-index relabelling, without changing graph edge identities
or the selected ray positions. -/
theorem permute_leftTemplatePort
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A)
    (e : Fin d.diagram.presentation.graph.edgeCount) :
    (DiagramOver.permuteRaw π hinv hΨ d).diagram.presentation.leftTemplatePort e =
      templatePortPermute π (d.diagram.presentation.leftTemplatePort e) := rfl

theorem permute_rightTemplatePort
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A)
    (e : Fin d.diagram.presentation.graph.edgeCount) :
    (DiagramOver.permuteRaw π hinv hΨ d).diagram.presentation.rightTemplatePort e =
      templatePortPermute π (d.diagram.presentation.rightTemplatePort e) := rfl

/-- Literal 2022-style template-simple link graphs are preserved
and reflected by a source-index involution. -/
theorem templateSimple_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A) :
    TemplateSimpleRayLinks
      (DiagramOver.permuteRaw π hinv hΨ d).diagram.presentation ↔
      TemplateSimpleRayLinks d.diagram.presentation := by
  have inj := templatePortPermute_injective π hinv
  have left := permute_leftTemplatePort π hinv hΨ d
  have right := permute_rightTemplatePort π hinv hΨ d
  constructor
  · intro hs
    constructor
    · intro e he
      apply hs.1 e
      simpa only [left, right] using
        congrArg (templatePortPermute π) he
    · intro e f hef hpair
      apply hs.2 e f hef
      rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · left
        constructor
        · have h := congrArg (templatePortPermute π) hl
          simpa only [left] using h
        · have h := congrArg (templatePortPermute π) hr
          simpa only [right] using h
      · right
        constructor
        · have h := congrArg (templatePortPermute π) hl
          simpa only [left, right] using h
        · have h := congrArg (templatePortPermute π) hr
          simpa only [right, left] using h
  · intro hs
    constructor
    · intro e he
      have h := he
      rw [left e, right e] at h
      exact hs.1 e (inj h)
    · intro e f hef hpair
      apply hs.2 e f hef
      rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · have h1 := hl
        have h2 := hr
        rw [left e, left f] at h1
        rw [right e, right f] at h2
        exact Or.inl ⟨inj h1, inj h2⟩
      · have h1 := hl
        have h2 := hr
        rw [left e, right f] at h1
        rw [right e, left f] at h2
        exact Or.inr ⟨inj h1, inj h2⟩

/-- Quotient-level candidate domain: at least one displayed diagram
of the class satisfies the literal template-index simple-link
condition. No raw representative is fixed by definition. -/
def TemplateSimpleSourceClass
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (q : SourceDiagram Ψ A) : Prop :=
  ∃ d : DiagramOver Ψ A,
    sourceDiagramOf d = q ∧
      TemplateSimpleRayLinks d.diagram.presentation

/-- Source-template simplicity descends through the FULL quotient
permutation, even though its selected raw representatives may
use independently alpha-renamed source stars. -/
theorem templateSimpleSourceClass_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    TemplateSimpleSourceClass (sourceDiagramPermute π hinv hΨ q) ↔
      TemplateSimpleSourceClass q := by
  constructor
  · rintro ⟨d, hd, hs⟩
    refine ⟨DiagramOver.permuteRaw π hinv hΨ d, ?_, ?_⟩
    · have h := congrArg (sourceDiagramPermute π hinv hΨ) hd
      exact h.trans (sourceDiagramPermute_involutive π hinv hΨ q)
    · exact (templateSimple_permute_iff π hinv hΨ d).mpr hs
  · rintro ⟨d, hd, hs⟩
    refine ⟨DiagramOver.permuteRaw π hinv hΨ d, ?_, ?_⟩
    · exact congrArg (sourceDiagramPermute π hinv hΨ) hd
    · exact (templateSimple_permute_iff π hinv hΨ d).mpr hs

/-- A general selected 2022-style saturation notion. This formula
only quantifies over classes with a template-simple witness, unlike
the degenerate unrestricted StructurallySaturated predicate. -/
def TemplateSimpleRestrictedSaturated
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (q : SourceDiagram Ψ A) : Prop :=
  RestrictedSaturation TemplateSimpleSourceClass q

theorem templateSimpleRestrictedSaturated_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    TemplateSimpleRestrictedSaturated
        (sourceDiagramPermute π hinv hΨ q) ↔
      TemplateSimpleRestrictedSaturated q :=
  restrictedSaturation_permute_iff π hinv hΨ
    TemplateSimpleSourceClass
    (templateSimpleSourceClass_permute_iff π hinv hΨ) q

/-- For any added star, the context-fixed index swap preserves
the *complete* literal template-simple restricted saturation
predicate at the source diagram quotient level. -/
theorem context_templateSimple_saturation_equivariant
    (context : RawStar σ) :
    ∃ hΨ : ∀ i,
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context))
          (swapUnderContext i) =
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) i,
      ∀ q : SourceDiagram
        (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C,
        TemplateSimpleRestrictedSaturated
          (sourceDiagramPermute swapUnderContext
            swapUnderContext_involutive hΨ q) ↔
          TemplateSimpleRestrictedSaturated q := by
  obtain ⟨hΨ, _⟩ := context_full_sourceDiagram_permutation context
  exact ⟨hΨ, templateSimpleRestrictedSaturated_permute_iff
    swapUnderContext swapUnderContext_involutive hΨ⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
