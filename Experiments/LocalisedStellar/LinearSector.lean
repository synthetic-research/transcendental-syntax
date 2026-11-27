import Experiments.LocalisedStellar.CompositionExecution

/-!
# The localised stellar model: the linear sector

**The classes of a member.** For a constellation `Ψ` whose rays are site rays with variables for
payloads (the erased form `E Φ` of a sign-tested member, by
`signTested_iff_variableSide_variableClasses`), a class is the set of leaves carrying one variable
in one star. Sign-tested members have classes on one atom with at most one positive leaf
(`VariableClasses`); that is not linearity, since a class may have several negative leaves.

**Linearity** (`LinClasses`): every ray of `Ψ` has, in its star, exactly one other ray with its
variable, and that ray has the opposite sign. So every class has exactly one positive and one
negative leaf. A **linear member** (`LinMember Θ Φ`) is a sign-tested member of `Θ` whose erased
form has linear classes, and a **linear G-net** (`LinNet`) is a G-net whose stars have linear
classes.

**Invariance.** Linear classes do not depend on the presentation
(`LinClasses.of_presentationEquivalent`), so linear G-nets are closed under presentation
(`linNet_of_presentationEquivalent`). Linear classes of erased forms do not see `~E`
(`LinClasses.of_erasedEquivalent`): `~E` is presentation equivalence of the erased forms
(`presentationEquivalent_erasePlain`), which have no plain ray (`erasePlain_not_plain`).

**The linear sector.** The linear members are cut out by tests in `LocalisedStellar.LinearTests`
(M2.4 in #58's research record), closed under the wired cut in `LocalisedStellar.LinearCut`
(M2.8), and a sub-`∗`-polycategory with units of the G-nets up to presentation in
`LocalisedStellar.LinearComposition`; `LocalisedStellar.LinearPairings` reads them through their
pairings, `LocalisedStellar.LinearCalculus` derives them in the calculus of linear generalised
axioms, and `LocalisedStellar.ErasedSeparation` proves that `~E` is complete on the sign-tested
sector (M2.9).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CompositionExecution` and the modules below it, through their definitions and
theorems: G-nets, the erasure of plain rays, and `~E` as presentation equivalence of constellations
with no plain ray (`CompositionExecution.presentationEquivalent_of_plainSite`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearSector.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for
these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- not ported, as no promoted result uses them: `LinClasses.mate_ne`,
  `LinMember.of_erasedEquivalent` (linear members are closed under `~E`),
  `linMember_erasePlain_iff`, `linNet_iff_linMember` and `linNet_ofSignTested`;
- the import: `LocalisedStellar.CompositionExecution`, which the module uses, where the probe
  imported `LocalisedStellar.CompositionAgreement`, of which it uses nothing;
- the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Linear classes -/

section Classes

variable {Θ : Placement} {Ψ Ψ' Φ Φ' : RawConstellation signature}

/-- **Linear classes**: every site ray of `Ψ` with a variable for payload has, in its star, exactly
one other ray with that variable, and that ray has the opposite sign. -/
def LinClasses (Ψ : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat},
    Ψ.rayRef k p = some (siteRay b ℓ (.var z)) →
      ∃ p' ℓ', Ψ.rayRef k p' = some (siteRay (!b) ℓ' (.var z)) ∧
        ∀ {q : Nat} {b' : Bool} {ℓ'' : StableSite},
          Ψ.rayRef k q = some (siteRay b' ℓ'' (.var z)) → q = p ∨ q = p'

/-- **A linear member** of `Θ`: a sign-tested member whose erased form has linear classes. -/
def LinMember (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  SignTested Θ Φ ∧ LinClasses (erasePlain Φ)

/-- **Linear classes do not depend on the presentation**: the mate of a ray of `Ψ'` is the image
of the mate of its preimage, and any ray of the star with the variable comes from the preimage's
star. -/
theorem LinClasses.of_presentationEquivalent (h : LinClasses Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : LinClasses Ψ' := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, hf, hinj, hb, -⟩ := presentationEquiv_refMap e
  intro k' p₁ b ℓ z h₁
  obtain ⟨k, q₁, rfl, rfl, hr₁⟩ := hb h₁
  have hr₁' : Ψ.rayRef k q₁ = some (siteRay b ℓ (.var ((π k).backward z))) := hr₁
  obtain ⟨p₂, ℓ₂, hr₂, huniq⟩ := h hr₁'
  have hz : (π k).forward ((π k).backward z) = z := (π k).rightInv z
  refine ⟨β k p₂, ℓ₂, ?_, fun {q b' ℓ''} hq => ?_⟩
  · have := hf hr₂
    rw [show Term.rename (π k).forward (siteRay (!b) ℓ₂ (.var ((π k).backward z))) =
      siteRay (!b) ℓ₂ (.var ((π k).forward ((π k).backward z))) from rfl, hz] at this
    exact this
  · obtain ⟨k₂, q₂, e₂, rfl, hr⟩ := hb hq
    obtain rfl := hinj (RawConstellation.isSome_of_rayRef hr)
      (RawConstellation.isSome_of_rayRef hr₁) e₂
    have hr' : Ψ.rayRef k₂ q₂ = some (siteRay b' ℓ'' (.var ((π k₂).backward z))) := hr
    rcases huniq hr' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- The erased form of a constellation has no plain ray. -/
theorem erasePlain_not_plain {k p : Nat} {x : Term signature}
    (h : (erasePlain Φ).rayRef k p = some x) : ¬ PlainTerm x :=
  (rayRef_keepRays h).1

/-- **`~E` is presentation equivalence of the erased forms.** -/
theorem presentationEquivalent_erasePlain (he : ErasedEquivalent Φ Φ') :
    (erasePlain Φ).PresentationEquivalent (erasePlain Φ') :=
  CompositionExecution.presentationEquivalent_of_plainSite he erasePlain_not_plain
    erasePlain_not_plain

/-- **Linear classes of the erased forms do not see `~E`.** -/
theorem LinClasses.of_erasedEquivalent (h : LinClasses (erasePlain Φ))
    (he : ErasedEquivalent Φ Φ') : LinClasses (erasePlain Φ') :=
  h.of_presentationEquivalent (presentationEquivalent_erasePlain he)

end Classes

/-! ## Linear G-nets -/

section Nets

variable {Θ : Placement}

/-- **A linear G-net**: its stars have linear classes. -/
def LinNet (N : GNet Θ) : Prop := LinClasses N.stars

/-- **Linear G-nets are closed under presentation.** -/
theorem linNet_of_presentationEquivalent {N N' : GNet Θ} (h : LinNet N)
    (he : N.stars.PresentationEquivalent N'.stars) : LinNet N' :=
  LinClasses.of_presentationEquivalent h he

end Nets

end TranscendentalSyntax.MLL.LocalisedStellar
