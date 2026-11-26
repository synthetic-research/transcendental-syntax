import Experiments.LocalisedStellar.CompositionAgreement

/-!
# Research probe (#58, C3): the linear sector, its definitions

**Never merged into main.** A probe of review 19's approved Lean study of the linear sector of the
localised stellar model ((V0) in #58, C3), on the research branch `research/c3-linear-sector`.

**The classes of a member.** For a constellation `Ψ` whose rays are site rays with variables for
payloads (the erased form `E Φ` of a sign-tested member, by
`signTested_iff_variableSide_variableClasses`), a class is the set of leaves carrying one variable
in one star. Sign-tested members have classes on one atom with at most one positive leaf
(`VariableClasses`); that is not linearity, since a class may have several negative leaves.

**Linearity** (`LinClasses`): every ray of `Ψ` has, in its star, exactly one other ray with its
variable, and that ray has the opposite sign. So every class has exactly one positive and one
negative leaf. A **linear member** (`LinMember Θ Φ`) is a sign-tested member of `Θ` whose erased
form has linear classes.

**Invariance.** Linear classes do not depend on the presentation
(`LinClasses.of_presentationEquivalent`), so linear members are closed under `~E`
(`LinMember.of_erasedEquivalent`): `~E` is `~ps` of the erased forms, which have no plain ray, and
there `~ps` is presentation equivalence. On G-nets, the linear ones (`LinNet`) are closed under
presentation (`linNet_of_presentationEquivalent`), and a G-net is linear exactly when its stars are
a linear member (`linNet_iff_linMember`).

The labels of the statements are those of the research notes: [Lean research] for every
declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeLinear

open SourceStellar
open LocalisedStellar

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

/-- **The mate of a ray is another ray**: it has the opposite sign. -/
theorem LinClasses.mate_ne (h : LinClasses Ψ) {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hr : Ψ.rayRef k p = some (siteRay b ℓ (.var z))) :
    ∃ p' ℓ', p' ≠ p ∧ Ψ.rayRef k p' = some (siteRay (!b) ℓ' (.var z)) := by
  obtain ⟨p', ℓ', hr', -⟩ := h hr
  refine ⟨p', ℓ', fun e => ?_, hr'⟩
  subst e
  have := (siteRay_inj (Option.some.inj (hr.symm.trans hr'))).1
  cases b <;> simp at this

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

/-- **Item 1: linear members are closed under `~E`.** -/
theorem LinMember.of_erasedEquivalent (h : LinMember Θ Φ) (he : ErasedEquivalent Φ Φ') :
    LinMember Θ Φ' :=
  ⟨⟨(placed_erasedEquivalent_iff he Θ).mp h.1.1, (orthogonal_erasedEquivalent_iff he _ _).mp h.1.2⟩,
    LinClasses.of_erasedEquivalent h.2 he⟩

/-- **Linear membership does not see the plain rays.** -/
theorem linMember_erasePlain_iff : LinMember Θ (erasePlain Φ) ↔ LinMember Θ Φ :=
  ⟨fun h => h.of_erasedEquivalent (erasedEquivalent_erasePlain Φ).symm,
    fun h => h.of_erasedEquivalent (erasedEquivalent_erasePlain Φ)⟩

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

/-- **A G-net is linear exactly when its stars are a linear member.** -/
theorem linNet_iff_linMember (hΘ : PlacedApart Θ) (N : GNet Θ) :
    LinNet N ↔ LinMember Θ N.stars := by
  unfold LinNet LinMember
  rw [N.erased]
  exact ⟨fun h => ⟨N.signTested hΘ, h⟩, fun h => h.2⟩

/-- **The G-net of a linear member is linear.** -/
theorem linNet_ofSignTested (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : LinMember Θ Φ) : LinNet (GNet.ofSignTested hΘ h.1) :=
  h.2

end Nets

end TranscendentalSyntax.MLL.ProbeLinear
