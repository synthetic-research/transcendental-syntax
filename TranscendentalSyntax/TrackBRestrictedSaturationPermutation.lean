import TranscendentalSyntax.TrackBQuotientSourcePermutation
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Track B — quotient-level admissibility-relative source saturation

The complete source-diagram quotient action established by
TrackBQuotientSourcePermutation now preserves the *restricted*
extension-maximality relation for any invariant diagram admissibility
predicate. This is a general result on all source-labelled diagram
classes, including arbitrary alpha-equivalent raw representatives.

We instantiate this theorem for the source's explicitly chosen
2020-style ray-injective diagrams. Their occurrence-indexed ray
incidence is literally unchanged by any permutation of source
template indices, so admissibility descends without a raw
representative choice.

This does not assert that the 2022 template-simple domain is the
same, nor settle the published execution output carrier.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Saturation relative to a chosen class predicate. The source
diagram class itself need not be admissible for this predicate to be
well-defined, but its intended use supplies that property separately. -/
def RestrictedSaturation
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (P : SourceDiagram Ψ A → Prop)
    (d : SourceDiagram Ψ A) : Prop :=
  ∀ e, P e → SourceExtension d e → SourceExtension e d

/-- Restricted saturation transports exactly through any
automorphism preserving the admissibility predicate and the
source-labelled global extension relation. -/
theorem restrictedSaturation_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (P : SourceDiagram Ψ A → Prop)
    (hP : ∀ d, P (sourceDiagramPermute π hinv hΨ d) ↔ P d)
    (d : SourceDiagram Ψ A) :
    RestrictedSaturation P (sourceDiagramPermute π hinv hΨ d) ↔
      RestrictedSaturation P d := by
  constructor
  · intro hs e he hde
    have hpe : P (sourceDiagramPermute π hinv hΨ e) :=
      (hP e).mpr he
    have hde' := sourceExtension_permute π hinv hΨ hde
    have hrev := hs _ hpe hde'
    have hback := sourceExtension_permute π hinv hΨ hrev
    simpa only [sourceDiagramPermute_involutive] using hback
  · intro hs e he hde
    have hde' := sourceExtension_permute π hinv hΨ hde
    have hpe : P (sourceDiagramPermute π hinv hΨ e) :=
      (hP e).mpr he
    have hback : SourceExtension d (sourceDiagramPermute π hinv hΨ e) := by
      simpa only [sourceDiagramPermute_involutive] using hde'
    have hrev := hs _ hpe hback
    have hres := sourceExtension_permute π hinv hΨ hrev
    simpa only [sourceDiagramPermute_involutive] using hres

/-- Ray-injectivity is invariant on the FULL source diagram quotient.
This is different from merely checking the two canonical ground
diagrams or one chosen raw source presentation. -/
theorem rayInjective_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : SourceDiagram Ψ A) :
    (sourceDiagramPermute π hinv hΨ d).rayInjective ↔
      d.rayInjective := by
  induction d using Quotient.inductionOn with
  | _ δ =>
    change DiagramRayInjective
      (DiagramOver.permuteRaw π hinv hΨ δ) ↔
      DiagramRayInjective δ
    exact Iff.rfl

/-- A real action on the 2020-style ray-injective source-diagram
carrier. The admissibility proof is transported, not assumed. -/
def rayInjectiveDiagramPermute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : RayInjectiveDiagram Ψ A) : RayInjectiveDiagram Ψ A :=
  ⟨sourceDiagramPermute π hinv hΨ d.val,
    (rayInjective_permute_iff π hinv hΨ d.val).mpr d.property⟩

theorem rayInjectiveDiagramPermute_involutive
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : RayInjectiveDiagram Ψ A) :
    rayInjectiveDiagramPermute π hinv hΨ
      (rayInjectiveDiagramPermute π hinv hΨ d) = d := by
  apply Subtype.ext
  exact sourceDiagramPermute_involutive π hinv hΨ d.val

/-- The source's ray-injective relative-saturation definition is
equivalent to the generic quotient-level restricted predicate. -/
theorem rayInjectiveSaturated_iff_restricted
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (d : RayInjectiveDiagram Ψ A) :
    RayInjectiveSaturated d ↔
      RestrictedSaturation SourceDiagram.rayInjective d.val := by
  constructor
  · intro hs e he hde
    exact hs ⟨e, he⟩ hde
  · intro hs e hde
    exact hs e.val e.property hde

/-- The complete 2020-style restricted saturation result, including
all possible allowed extensions and all alpha-renamed raw sources. -/
theorem rayInjectiveSaturated_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : RayInjectiveDiagram Ψ A) :
    RayInjectiveSaturated (rayInjectiveDiagramPermute π hinv hΨ d) ↔
      RayInjectiveSaturated d := by
  rw [rayInjectiveSaturated_iff_restricted,
      rayInjectiveSaturated_iff_restricted]
  exact restrictedSaturation_permute_iff π hinv hΨ
    SourceDiagram.rayInjective
    (rayInjective_permute_iff π hinv hΨ) d.val

/-- The context-fixed swap preserves ALL 2020-style ray-injective
saturated source diagram classes for arbitrary adjoined source star,
not only the two original one-edge diagrams. -/
theorem context_rayInjective_saturation_equivariant
    (context : RawStar σ) :
    ∃ hΨ : ∀ i,
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context))
          (swapUnderContext i) =
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) i,
      ∀ d : RayInjectiveDiagram
        (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C,
        RayInjectiveSaturated
          (rayInjectiveDiagramPermute swapUnderContext
            swapUnderContext_involutive hΨ d) ↔
          RayInjectiveSaturated d := by
  obtain ⟨hΨ, _⟩ := context_full_sourceDiagram_permutation context
  exact ⟨hΨ, rayInjectiveSaturated_permute_iff
    swapUnderContext swapUnderContext_involutive hΨ⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
