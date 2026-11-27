import Probe.ClassLinearity
import Experiments.LocalisedStellar.GNetStarPolycategory

/-!
# Research probe (#58, C3): Theorem N2, no uniform duplicator — the statements

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Agent N's Theorem N2 (#58
issuecomment-7223562759; N's final report, §§1.1–1.4).

This file states N2 in Lean, in N's two forms (the general one in two versions), and proves step 1
of N's proof
(`finiteClasses_of_duplicatesSeparately`: separate duplication forces finitely many classes in
`U_a`). Both forms are proved from `n2_core` (`Probe.UniformDuplicatorProof`), whose key lemma, CL,
is `Probe.ClassLinearity` (`classLinearity_atMostOnePartner`): the general forms as
`theoremN2GeneralOneUnion` and `theoremN2General` (`Probe.UniformDuplicatorProof`), the special
form as `theoremN2` (`Probe.UniformDuplicatorSpecial`, with N's step 0 and the bound on `d`
below).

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
(`TheoremN2GeneralOneUnion`, as N states it): the same with, in place of the hypothesis on `d`, at
most one partner in `U_a`, for the selection `selectStable` of the execution, and bounded support
of `d`. `TheoremN2General` asks at most one partner in `U_b` as well.

**Two precisions** [hand: L3].
- *One union is enough.* N writes "more generally I need only that `U_a := a ⊎ K ⊎ d` has
  AtMostOnePartner". The general form below asks it of `U_a` and of `U_b`, on the reading that
  step 4, which compares the components of `U_a` and `U_b`, applies CL to both. The proof shows that
  N is right: `n2_core` asks it of `U_a` only. CL is applied in `U_a`, and in `U_b` the twin image of
  a rigid component is closed under links by the partners of the members and of the wiring
  (`rigid_transfer`). So `TheoremN2General` keeps a hypothesis that its proof does not use. The
  general form as N states it, with one union, is `TheoremN2GeneralOneUnion`, proved as
  `theoremN2GeneralOneUnion`, and `TheoremN2General` follows from it. For the special form, N's
  step 0 gives at most one partner for every admissible member at once
  (`atMostOnePartner_of_atMostOneSiteRay`).
- *Bounded support.* CL asks for bounded support, and `d` is "any constellation": nothing bounds
  its stars. In the special form the duplication hypothesis bounds them
  (`supportBelow_of_finiteClasses`): a star of `d` that no wire of `K` reaches has no partner (no
  two rays of `d` share a site), so it is a correct saturated class on its own (one vertex, no port
  to link); finitely many classes (N's step 1) leave finitely many such stars, and at most one star
  of `d` meets each ray of `K` at `w'` (H3). N's step 1 needs this addition. In the general form two
  stars of `d` may be linked, and infinitely many components of `d` alone with jointly unsolvable
  equations give no class, so step 1 does not bound `d`; the general form here assumes bounded
  support of `d`, as CL does.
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
hypothesis on `d`, and bounded support of `d`, which CL needs. The proof (`theoremN2General`) uses
the hypothesis on `U_a` only (`TheoremN2GeneralOneUnion`). -/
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

/-- **Theorem N2, the general form as N states it**: at most one partner in `U_a` only, with
bounded support of `d`. It implies `TheoremN2General`, which also asks it of `U_b`. -/
def TheoremN2GeneralOneUnion : Prop :=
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
      DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a → DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b →
        ErasedEquivalent a b

/-! ## Step 1 of N's proof: finitely many classes

`~E` matches the stars of two constellations one to one (main's `plainSiteEquivalent_iff`), and
the stars of an execution are its classes (main's `rayInjectiveExecutionRaw_occurrences`); erasing
plain rays and freezing keep the stars. So a frozen execution that is `~E` to a constellation of
bounded support has finitely many classes. -/

section StepOne

variable {σ : Signature}

/-- **Two constellations with stars at the same indices have the same occurrences.** -/
def occurrenceBijection {Φ Ψ : RawConstellation σ} (h : ∀ i, (Ψ i).isSome = (Φ i).isSome) :
    IndexBijection Φ.Occurrence Ψ.Occurrence where
  forward o := ⟨o.val, (h o.val).trans o.property⟩
  backward o := ⟨o.val, (h o.val).symm.trans o.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

/-- **The occurrences of a constellation of bounded support lie in one list.** -/
theorem exists_list_occurrences {Φ : RawConstellation σ} {M : Nat} (h : Φ.SupportBelow M) :
    ∃ L : List Φ.Occurrence, ∀ o, o ∈ L := by
  refine ⟨(List.range M).filterMap fun i => if hi : (Φ i).isSome then some ⟨i, hi⟩ else none,
    fun o => ?_⟩
  refine List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (h o.val o.property), ?_⟩
  simp [o.property]

/-- **Step 1 of N's proof**: a frozen execution that is `~E` to a constellation of bounded support
has finitely many correct saturated classes. -/
theorem finiteClasses_of_erasedEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) {U Y : RawConstellation signature} {M : Nat} (hY : Y.SupportBelow M)
    (h : ErasedEquivalent (frozenExecution hMGU L U) Y) : U.FiniteClasses selectStable := by
  obtain ⟨b, -⟩ := plainSiteEquivalent_iff.mp h
  have hX : IndexBijection (rayInjectiveExecutionRaw hMGU U selectStable).Occurrence
      (erasePlain (frozenExecution hMGU L U)).Occurrence :=
    occurrenceBijection fun i => by
      show (((rayInjectiveExecutionRaw hMGU U selectStable).mapRays (freezeRay L) i).map _).isSome
        = _
      simp [RawConstellation.mapRays]
  have hY' : IndexBijection (erasePlain Y).Occurrence Y.Occurrence :=
    occurrenceBijection fun i => by
      show (Y i).isSome = ((Y i).map _).isSome
      simp
  have hcl := rayInjectiveExecutionRaw_occurrences hMGU (Φ := U) (A := selectStable)
  obtain ⟨LY, hLY⟩ := exists_list_occurrences hY
  refine ⟨LY.map fun o => hcl.forward (hX.backward (b.backward (hY'.backward o))), fun c => ?_⟩
  refine List.mem_map.mpr ⟨hY'.forward (b.forward (hX.forward (hcl.backward c))), hLY _, ?_⟩
  rw [hY'.leftInv, b.leftInv, hX.leftInv, hcl.rightInv]

/-- **So separate duplication forces finitely many classes**, in `U_a = a ⊎ K ⊎ d`: `a` has
bounded support, as a member. -/
theorem finiteClasses_of_duplicatesSeparately
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {w w' : SequentVertex} {ρ₁ ρ₂ : SiteRelocation} {d a : RawConstellation signature}
    (ha : IsAdmissibleArrow [(A, w)] a) (h : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a) :
    (compose a (wiring A w w') d).FiniteClasses selectStable := by
  obtain ⟨M, hM⟩ := ha.arrow.mem.1.1.1
  have hρ : ∀ ρ : SiteRelocation, (ρ.relocate a).SupportBelow M := fun ρ i hi => hM i (by
    simpa [SiteRelocation.relocate, RawConstellation.mapRays] using hi)
  exact finiteClasses_of_erasedEquivalent hMGU _
    ((hρ ρ₁).disjointUnion (hρ ρ₂)) h

end StepOne

end TranscendentalSyntax.MLL.R00Obstructions
