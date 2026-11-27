import Probe.ClassLinearity
import Experiments.LocalisedStellar.GNetStarPolycategory

/-!
# Research probe (#58, C3): Theorem N2, no uniform duplicator — the statements

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Agent N's Theorem N2 (#58
issuecomment-7223562759; N's final report, §§1.1–1.4).

This file states N2 in Lean, in N's two forms, and checks that the statements elaborate. It proves
no part of N2: its key lemma, CL, is `Probe.ClassLinearity` (`classLinearity_atMostOnePartner`);
the six steps of N's proof that remain are listed in the report of review 29.

**The setting** (N's §1.1).
- `a` and `b`: admissible members of `⊢ A` at `w` (main's `IsAdmissibleArrow [(A, w)]`).
- `K`: main's wiring `wiring A w w'`, a member of `⊢ A^⊥` at `w` and `A` at `w'` (`placed_wiring`).
- `d`: any constellation located at the sites of `A^⊥` at `w'` and of an output placement `Δ`, with
  `(A, w)`, `(A, w')` and `Δ` apart.
- The cut: main's executed wired cut `exWiredCut hMGU A w w' a d`: the execution of
  `U_a = a ⊎ K ⊎ d` with every stable site selected, frozen at the sites of `A` at `w` and `w'`.
- Separate copies: `ρ₁a ⊎ ρ₂a`, for relocations `ρᵢ` moving `(A, w)` onto `(A, vᵢ)`, with `v₁` and
  `v₂` apart (`DuplicatesSeparately`).

**Theorem N2** (`TheoremN2`): if `d` has at most one site ray at each site (`AtMostOneSiteRay`),
any two admissible members that `d` duplicates separately are `~E`. **The general form**
(`TheoremN2General`): the same with, in place of the hypothesis on `d`, at most one partner in
`U_a` and in `U_b`, for the selection `selectStable` of the execution.

**Two precisions** [hand: L3].
- *Both unions.* N writes "more generally I need only that `U_a := a ⊎ K ⊎ d` has
  AtMostOnePartner"; the proof uses it for both members (step 4 compares the components of `U_a`
  and `U_b`, and CL is applied to both), so the general form asks it of `U_a` and of `U_b`. For the
  special form, N's step 0 gives it for every admissible member at once.
- *Bounded support.* CL asks for bounded support, and `d` is "any constellation": nothing bounds
  its stars. In the special form the duplication hypothesis bounds them: a star of `d` that no wire
  of `K` reaches has no partner (no two rays of `d` share a site), so it is a correct saturated
  class on its own (one vertex, no port to link); finitely many classes (N's step 1) leave finitely
  many such stars, and at most one star of `d` meets each ray of `K` at `w'` (H3). N's step 1 needs
  this addition. In the general form two stars of `d` may be linked, and infinitely many components
  of `d` alone with jointly unsolvable equations give no class, so step 1 does not bound `d`; the
  general form here assumes bounded support of `d`, as CL does.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

/-- **At most one site ray at each site**, of either sign: N2's hypothesis on the duplicator. -/
def AtMostOneSiteRay (d : RawConstellation signature) : Prop :=
  ∀ {ℓ : StableSite} {k p k' p' : Nat} {b b' : Bool} {t t' : Term signature},
    d.rayRef k p = some (siteRay b ℓ t) → d.rayRef k' p' = some (siteRay b' ℓ t') →
      (k, p) = (k', p')

/-- **`d` duplicates `a` separately**: the executed wired cut of `a` and `d` is two relocated copies
of `a`, up to `~E`. -/
def DuplicatesSeparately (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (A : Formula) (w w' : SequentVertex) (ρ₁ ρ₂ : SiteRelocation)
    (d a : RawConstellation signature) : Prop :=
  ErasedEquivalent (exWiredCut hMGU A w w' a d) ((ρ₁.relocate a).disjointUnion (ρ₂.relocate a))

/-- **Theorem N2**, as N states it (§1.3, with the hypothesis of the #58 record): a duplicator with
at most one site ray at each site duplicates separately at most one admissible member, up to
`~E`. -/
def TheoremN2 : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (A : Formula) (w w' v₁ v₂ : SequentVertex) (Δ : Placement) (d : RawConstellation signature)
    (ρ₁ ρ₂ : SiteRelocation),
    PlacedApart ((A, w) :: (A, w') :: Δ) → Located (placedSites ((A.dual, w') :: Δ)) d →
    AtMostOneSiteRay d →
    MovesPlacement ρ₁ [(A, w)] [(A, v₁)] → MovesPlacement ρ₂ [(A, w)] [(A, v₂)] →
    MLL.Apart (Below v₁) (Below v₂) →
    ∀ a b : RawConstellation signature,
      IsAdmissibleArrow [(A, w)] a → IsAdmissibleArrow [(A, w)] b →
      DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
        ErasedEquivalent a b

/-- **Theorem N2, the general form**: at most one partner in `U_a` and in `U_b` in place of the
hypothesis on `d`, and bounded support of `d`, which CL needs. -/
def TheoremN2General : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (A : Formula) (w w' v₁ v₂ : SequentVertex) (Δ : Placement) (d : RawConstellation signature)
    (ρ₁ ρ₂ : SiteRelocation),
    PlacedApart ((A, w) :: (A, w') :: Δ) → Located (placedSites ((A.dual, w') :: Δ)) d →
    (∃ M, d.SupportBelow M) →
    MovesPlacement ρ₁ [(A, w)] [(A, v₁)] → MovesPlacement ρ₂ [(A, w)] [(A, v₂)] →
    MLL.Apart (Below v₁) (Below v₂) →
    ∀ a b : RawConstellation signature,
      IsAdmissibleArrow [(A, w)] a → IsAdmissibleArrow [(A, w)] b →
      (compose a (wiring A w w') d).AtMostOnePartner selectStable →
      (compose b (wiring A w w') d).AtMostOnePartner selectStable →
      DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
        ErasedEquivalent a b

end TranscendentalSyntax.MLL.R00Obstructions
