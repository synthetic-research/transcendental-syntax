import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the arrows' placement `⊢ A^⊥, B`, its sites, signs and location, and the arrows' shape

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds what the definitions give about the arrows'
placement `arrowPlacement a b`, the sequent `⊢ A^⊥, B` with `A^⊥` at `(0, [])` and `B` at
`(1, [])`, about its location `arrowLocation κ a b`, and about the shape of the R_c-shaped arrows
there, star by star, for the modules that use them: `CaseTyped.CopyLawExecutions` (the copy law's
executions), `CaseTyped.InternalCompleteness` (IC3 and IC6) and, through it,
`CaseTyped.ArrowRelations`, `CaseTyped.JointRelations` and `CaseTyped.CopyLaw`.

**Why a module of its own.** Both of those modules declared `arrowLocation_sites`,
`arrowLocation_sortAt_input`, `arrowLocation_sortAt_output` and `holdsPlusAt_input` in the one
namespace, so no module could import the two. The review of #482 set the rule for such sibling
collisions: "Move the … declarations to the lowest actual owner …, one definition each". So each of
the four has one definition, here, and both modules import this one: `CopyLawExecutions`' versions,
the general ones, moved here from `CaseTyped.CopyLawExecutions` with the placement lemmas they rest
on. `InternalCompleteness`' versions took `κ a = some A` and `κ b = some B` and concluded `some A`
and `some B`; its uses now compose with those hypotheses (`arrowLocation_sortAt_input.trans ha`),
and its own placement lemmas, which stated the same, give way to these.

**The arrows' shape, one owner** (the layering follow-up after D4, the reviews of #487 and #488).
`CaseTyped.CopyLawExecutions` and `CaseTyped.InternalCompleteness` each proved the shape of an
R_c-shaped arrow from the same construction, the branch of one star (`soloBranch` and
`starBranch`); `CaseTyped.ArrowRelations` added facts about the record. They have one owner here,
one set of proofs, names and statements kept:
- `CopyLawExecutions`' general proofs (no hypothesis on the output's sort), moved here: `soloBranch`
  with `soloBranch_rayRef` and `soloBranch_rayRef_ne`, `isAlternative_input`,
  `isSome_of_holdsPlusAt`, `isBranch_soloBranch`, `admissibleShaped_soloBranch`, `arrow_rays`,
  `arrow_input_exists`, `arrow_output_exists` and `arrow_ray_unique`.
- `InternalCompleteness`' thin record `ArrowShape`, which the later modules take as a hypothesis at
  any two sites, moved here unchanged, with `arrowShape_of_rcShaped`, its statement unchanged and
  its fields now the lemmas above, and `isAlternative_arrow_iff`, whose (⇐) half is now
  `isAlternative_input`. `InternalCompleteness`' own branch construction (`starBranch`,
  `starBranch_self`, `rayRef_starBranch_self`, `starBranch_eq_none`, `isBranch_starBranch`) is gone.
- `ArrowRelations`' `ArrowShape.payload_eq` and `altIn_arrow_of_ne`, moved here; the latter is the
  one owner of what `InternalCompleteness`' `altIn_arrowPair_member` stated for one test, which is
  gone, its uses now uses of it.
- `CopyLawExecutions`' `arrow_payload_inT` was `InternalCompleteness`' `inT_of_rayTyped` at the
  arrows' location; it is gone, and `inT_of_rayTyped`, about any location, moved to
  `CaseTyped.Constellations`, beside `payload_of_rayTyped`, its lowest owner.

**What it proves.**
- *The placement* (`placedSites_arrow`, `placedSign_arrow_input`, `placedSign_arrow_output`,
  `inputSite_arrow_iff`): its sites are the two roots `rootSite 0` and `rootSite 1`, its members
  carry `+` at the first and `−` at the second, and the first is its only input site.
- *The location* (`arrowLocation_sites`, `arrowLocation_sortAt_input`,
  `arrowLocation_sortAt_output`): the same two sites, at the sorts `κ a` and `κ b`, with no
  hypothesis on `κ`.
- *Every star of an R_c-shaped arrow holds a `+` ray at the input* (`holdsPlusAt_input`): one input
  leaf per star (`RcShaped.oneInput`), and the input is the first root.
- *The stars of an R_c-shaped arrow*: two stars are alternatives of the split at the input
  (`isAlternative_input`; all of them, `isAlternative_arrow_iff`); each star is a branch of the
  arrow (`isBranch_soloBranch`), so admissible-shaped (`admissibleShaped_soloBranch`): its site rays
  are `+` at the input and `−` at the output, its other rays pads (`arrow_rays`), with a ray at each
  (`arrow_input_exists`, `arrow_output_exists`) and one of each sign at each site
  (`arrow_ray_unique`).
- *The shape of a single-leaf arrow* (`ArrowShape`), which an R_c-shaped arrow has
  (`arrowShape_of_rcShaped`): a star's payload is fixed by its sign and its site
  (`ArrowShape.payload_eq`), and beside a second star a star is an alternative at the input, against
  any test (`altIn_arrow_of_ne`).

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Constellations`,
`CaseTyped.Bundles`, `CaseTyped.Behaviours` and `CaseTyped.Targets`, unchanged. `holdsPlusAt_input`
reads its star's ray with R00's `LocalisedStellar.rayRef_of_some` and `dite_eq_left`, which
`CaseTyped.RelationalInvariance`'s `rayRef_eq_rayAt` and `starRayAt_val` restate, and
`altIn_arrow_of_ne` unfolds `AltIn` where `CaseTyped.ArrowRelations` used F2's `altIn_member`, so
that this module needs no import beyond `CaseTyped.Targets`.

**What is not claimed.** Anything about the members or the tests of `⊢ A^⊥, B`: those are
`CaseTyped.Roles`, `CaseTyped.InternalCompleteness` and `CaseTyped.CopyLawExecutions`.

**Choice.** None: every declaration here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, with the rows it had
where it was first proved: the placement and location lemmas given S0.sequent and S0.interface, and
`holdsPlusAt_input` and the stars' lemmas given S0.sequent, S0.interface and S0.H3c (DT record
7236434619), the rows that `CaseTyped.CopyLawExecutions` gave them; `ArrowShape`,
`arrowShape_of_rcShaped` and `ArrowShape.payload_eq` under S0.sequent, `isAlternative_arrow_iff`
and `altIn_arrow_of_ne` under S0.H3c, the rows of `CaseTyped.InternalCompleteness` and
`CaseTyped.ArrowRelations`. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for the sites `rootSite`; through it `CaseTyped.Behaviours`
(`arrowPlacement`, `arrowLocation`), `CaseTyped.Constellations` (`InputSite`, `HoldsPlusAt`,
`IsAlternative`, `IsBranch`, `RcShaped`), `CaseTyped.Bundles` (`AltIn`), the library's
`placedSites` and `placedSign`, and R00's `LocalisedStellar.rayRef_of_some`, `siteRay_inj`,
`siteRay_not_plain` and `AdmissibleShaped`. No foundation module imports this one;
`CaseTyped.CopyLawExecutions` and `CaseTyped.InternalCompleteness` do.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The arrows' placement and its location -/

section Placement

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}

/-- **The sites of `⊢ A^⊥, B`** (support; ledger S0.sequent): the two roots. -/
theorem placedSites_arrow {ℓ : StableSite} :
    placedSites (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  simp [placedSites, arrowPlacement, rootPlacement, formulaSites, addressSite, rootSite]

/-- **Members of `⊢ A^⊥, B` carry `+` at its input** (support; ledger S0.sequent), `A^⊥` at
`(0, [])`. -/
theorem placedSign_arrow_input : placedSign (arrowPlacement a b) (rootSite 0) = true := by
  simp [placedSign, arrowPlacement, rootPlacement, leafSign, isNegativeLeaf, rootSite]

/-- **And `−` at its output** (support; ledger S0.sequent), `B` at `(1, [])`. -/
theorem placedSign_arrow_output : placedSign (arrowPlacement a b) (rootSite 1) = false := by
  simp [placedSign, arrowPlacement, rootPlacement, leafSign, isNegativeLeaf, rootSite]

/-- **The input site of `⊢ A^⊥, B` is its first root** (support; ledger S0.sequent). -/
theorem inputSite_arrow_iff {ℓ : StableSite} :
    InputSite (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 := by
  constructor
  · rintro ⟨hs, hb⟩
    rcases placedSites_arrow.mp hs with rfl | rfl
    · rfl
    · rw [placedSign_arrow_output] at hb
      cases hb
  · rintro rfl
    exact ⟨placedSites_arrow.mpr (.inl rfl), placedSign_arrow_input⟩

/-- **The sites of `⊢ A^⊥, B`'s location** (support; ledger S0.sequent): the two roots. -/
theorem arrowLocation_sites {ℓ : StableSite} :
    (arrowLocation (S := S) κ a b).sites ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, addressSite, rootSite]

/-- **The input's sort** (support; ledger S0.sequent): `κ a`. -/
theorem arrowLocation_sortAt_input :
    (arrowLocation (S := S) κ a b).sortAt (rootSite 0) = κ a := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, rootSite]

/-- **The output's sort** (support; ledger S0.sequent): `κ b`. -/
theorem arrowLocation_sortAt_output :
    (arrowLocation (S := S) κ a b).sortAt (rootSite 1) = κ b := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, rootSite]

end Placement

/-! ## The stars of an R_c-shaped arrow

One set of proofs of the arrows' shape, star by star, from `RcShaped`: each star is a branch of its
arrow (`isBranch_soloBranch`), so admissible-shaped in R00's sense, with a `+` ray at the input and a
`−` ray at the output, one of each, and pads. They were proved in `CaseTyped.CopyLawExecutions` (the
general versions, with no hypothesis on the output's sort) and moved here in the layering follow-up
after D4 (the reviews of #487 and #488); `CaseTyped.InternalCompleteness`' copies of the same
construction (`starBranch` and its lemmas, `isBranch_starBranch`) are gone. -/

/-- **The branch of one star** (support; ledger S0.sequent): the star `k` of `Φ` alone. Moved here
from `CaseTyped.CopyLawExecutions`, one definition with `CaseTyped.InternalCompleteness`'
`starBranch`, which stated the same and is gone. -/
def soloBranch (Φ : RawConstellation signature) (k : Nat) : RawConstellation signature :=
  fun j => if j = k then Φ j else none

theorem soloBranch_rayRef (Φ : RawConstellation signature) (k p : Nat) :
    (soloBranch Φ k).rayRef k p = Φ.rayRef k p := by
  unfold RawConstellation.rayRef soloBranch
  simp

theorem soloBranch_rayRef_ne (Φ : RawConstellation signature) {j k : Nat} (h : j ≠ k) (p : Nat) :
    (soloBranch Φ k).rayRef j p = none := by
  unfold RawConstellation.rayRef soloBranch
  simp [h]

section ArrowStars

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **Every star of an arrow holds a `+` ray at the input** (support; ledger S0.sequent), from one
input leaf per star. -/
theorem holdsPlusAt_input (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    (hk : (f k).isSome = true) : HoldsPlusAt f k (rootSite 0) := by
  obtain ⟨p, ⟨ℓ, t, hℓ, ht⟩, -⟩ := hf.oneInput k _ (Option.some_get hk).symm
  obtain rfl := inputSite_arrow_iff.mp hℓ
  refine ⟨p.val, t, ?_⟩
  rw [LocalisedStellar.rayRef_of_some (Option.some_get hk).symm, dite_eq_left p.isLt, ht]

/-- **Two stars of an arrow are alternatives of its split at the input** (support; ledger S0.H3c):
the input is case-typed. -/
theorem isAlternative_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} (hk : (f k).isSome = true) (hk' : (f k').isSome = true) (hne : k' ≠ k) :
    IsAlternative (placedLocation κ (arrowPlacement a b)) f k (rootSite 0) :=
  ⟨⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans hA⟩,
    holdsPlusAt_input hf hk, k', hne, holdsPlusAt_input hf hk'⟩

theorem isSome_of_holdsPlusAt {Φ : RawConstellation signature} {k : Nat} {d : StableSite}
    (h : HoldsPlusAt Φ k d) : (Φ k).isSome = true :=
  let ⟨_, _, hp⟩ := h
  RawConstellation.isSome_of_rayRef hp

/-- **One star of an arrow is a branch of it** (support; ledger S0.sequent): every other star is an
alternative of the split at the input, the only split. -/
theorem isBranch_soloBranch (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    IsBranch (placedLocation κ (arrowPlacement a b)) f (soloBranch f k) := by
  refine ⟨fun j => ?_, fun j hj => ?_, fun j d hj => ?_, fun j j' d hj hj' hb hb' => ?_⟩
  · by_cases h : j = k
    · exact .inl (by simp [soloBranch, h])
    · exact .inr (by simp [soloBranch, h])
  · by_cases h : j = k
    · simp [soloBranch, h]
    · cases hfj : f j with
      | none => simp [soloBranch, h]
      | some s =>
          exact absurd ⟨rootSite 0, isAlternative_input hA hf (by rw [hfj]; rfl) hk (Ne.symm h)⟩ hj
  · obtain ⟨-, hplus, j'', hne, hplus''⟩ := id hj
    have hfj := isSome_of_holdsPlusAt hplus
    have hfj'' := isSome_of_holdsPlusAt hplus''
    have hdi : d = rootSite 0 :=
      hf.splits.oneSplit j d (rootSite 0) hj (isAlternative_input hA hf hfj hfj'' hne)
    subst hdi
    have hkalt : IsAlternative (placedLocation κ (arrowPlacement a b)) f k (rootSite 0) := by
      by_cases hjk : j = k
      · subst hjk
        exact isAlternative_input hA hf hfj hfj'' hne
      · exact isAlternative_input hA hf hk hfj hjk
    exact ⟨k, hkalt, by simp [soloBranch]⟩
  · have key : ∀ m, IsAlternative (placedLocation κ (arrowPlacement a b)) f m d →
        soloBranch f k m = f m → m = k := fun m hm hbm => by
      refine Decidable.byContradiction fun hmk => ?_
      have hs := isSome_of_holdsPlusAt hm.2.1
      simp only [soloBranch, hmk, ite_false] at hbm
      rw [← hbm] at hs
      cases hs
    rw [key j hj hb, key j' hj' hb']

/-- **One star of an arrow is admissible-shaped** (support; ledger S0.sequent). -/
theorem admissibleShaped_soloBranch (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    LocalisedStellar.AdmissibleShaped (arrowPlacement a b) (soloBranch f k) :=
  hf.branches _ (isBranch_soloBranch hA hf hk)

/-- **The rays of an arrow** (support; ledger S0.sequent): a `+` ray at the input, a `−` ray at the
output, or a plain ray (a pad). -/
theorem arrow_rays (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {k p : Nat}
    {x : Term signature} (h : f.rayRef k p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hadm := admissibleShaped_soloBranch hA hf hk
  have h' : (soloBranch f k).rayRef k p = some x := by rw [soloBranch_rayRef]; exact h
  rcases hadm.located k p x h' with ⟨b', ℓ, t, hℓ, ht, rfl⟩ | hp
  · have hsign := hadm.sign h'
    rcases placedSites_arrow.mp hℓ with rfl | rfl
    · rw [placedSign_arrow_input] at hsign
      subst hsign
      exact .inl ⟨t, rfl, ht⟩
    · rw [placedSign_arrow_output] at hsign
      subst hsign
      exact .inr (.inl ⟨t, rfl, ht⟩)
  · exact .inr (.inr hp)

/-- **An arrow's star has a `+` ray at the input** (support; ledger S0.sequent). -/
theorem arrow_input_exists (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
  obtain ⟨k', p, t, h⟩ := (admissibleShaped_soloBranch hA hf hk).cover (rootSite 0)
    (placedSites_arrow.mpr (.inl rfl))
  rw [placedSign_arrow_input] at h
  by_cases hkk : k' = k
  · subst hkk
    rw [soloBranch_rayRef] at h
    exact ⟨p, t, h⟩
  · rw [soloBranch_rayRef_ne f hkk] at h
    cases h

/-- **An arrow's star has a `−` ray at the output** (support; ledger S0.sequent). -/
theorem arrow_output_exists (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
  obtain ⟨k', p, t, h⟩ := (admissibleShaped_soloBranch hA hf hk).cover (rootSite 1)
    (placedSites_arrow.mpr (.inr rfl))
  rw [placedSign_arrow_output] at h
  by_cases hkk : k' = k
  · subst hkk
    rw [soloBranch_rayRef] at h
    exact ⟨p, t, h⟩
  · rw [soloBranch_rayRef_ne f hkk] at h
    cases h

/-- **An arrow's star has one ray of each sign at each of its sites** (support; ledger
S0.sequent). -/
theorem arrow_ray_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p p' : Nat} {bb : Bool} {ℓ : StableSite} {t t' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay bb ℓ t')) : p = p' := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hadm := admissibleShaped_soloBranch hA hf hk
  rw [← soloBranch_rayRef f k p] at h
  rw [← soloBranch_rayRef f k p'] at h'
  have hs := hadm.sign h
  subst hs
  exact (Prod.mk.inj (hadm.uniq.eq h h')).2

end ArrowStars

/-! ## The shape of a single-leaf arrow

The thin record of the arrows' shape (`ArrowShape`), which IC6, D-1, D-2 and D1-d take as a
hypothesis at any two sites, with its facts; an R_c-shaped arrow has it
(`arrowShape_of_rcShaped`), its fields given by the lemmas above. Moved here from
`CaseTyped.InternalCompleteness` and `CaseTyped.ArrowRelations` in the layering follow-up after D4
(the reviews of #487 and #488). -/

/-- **The shape of a single-leaf arrow from `i` to `o`** (support; ledger S0.sequent; B19, as R00's
`AdmissibleShaped` gives it branch by branch): every site ray is a `+` ray at `i` or a `−` ray at
`o`, every star holds one of each, and no star holds two rays of one sign at one site. Its other
rays are pads. Moved here unchanged from `CaseTyped.InternalCompleteness`. -/
structure ArrowShape (i o : StableSite) (f : RawConstellation signature) : Prop where
  /-- The site rays: `+` at the input, `−` at the output. -/
  sign : ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature},
    f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)
  /-- An input ray in every star. -/
  input : ∀ k, Occurs f k → ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π)
  /-- An output ray in every star. -/
  output : ∀ k, Occurs f k → ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t)
  /-- One ray of each signed site in each star. -/
  uniq : ∀ {k p p' : Nat} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
    f.rayRef k p' = some (LocalisedStellar.siteRay c ℓ u') → p = p'

section Shape

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **The alternatives of an R_c-shaped arrow** (support; ledger S0.H3c): its stars, at the input,
when it has two stars or more. Moved here from `CaseTyped.InternalCompleteness`; its (⇐) half is
`isAlternative_input`, which proved the same, so it is now a use of it. -/
theorem isAlternative_arrow_iff (ha : κ a = some A) (_hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} {d : StableSite} :
    IsAlternative (arrowLocation κ a b) f k d ↔
      d = rootSite 0 ∧ Occurs f k ∧ ∃ k', k' ≠ k ∧ Occurs f k' := by
  constructor
  · intro h
    have hd := inputSite_arrow_iff.mp (hf.splitsAtInputs k d h)
    obtain ⟨-, ⟨p, u, hp⟩, k', hk', ⟨p', u', hp'⟩⟩ := h
    exact ⟨hd, RawConstellation.isSome_of_rayRef hp, k', hk', RawConstellation.isSome_of_rayRef hp'⟩
  · rintro ⟨rfl, hk, k', hk', hk'o⟩
    exact isAlternative_input ha hf hk hk'o hk'

/-- **An R_c-shaped arrow `A → B` has the shape of a single-leaf arrow** (support; ledger
S0.sequent; B19): each star is a branch (`isBranch_soloBranch`), so admissible-shaped in R00's
sense: located at the two leaves, each site ray of the members' sign there (`+` at the input, `−`
at the output), at most one at each, and one at each. Moved here from
`CaseTyped.InternalCompleteness`, its statement unchanged; its fields are now the lemmas above
(`arrow_rays`, `arrow_input_exists`, `arrow_output_exists`, `arrow_ray_unique`), which proved the
same from the same branch construction. -/
theorem arrowShape_of_rcShaped (ha : κ a = some A) (_hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) : ArrowShape (rootSite 0) (rootSite 1) f where
  sign h := by
    rcases arrow_rays ha hf h with ⟨π, he, -⟩ | ⟨t, he, -⟩ | hp
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  input _ hk := arrow_input_exists ha hf hk
  output _ hk := arrow_output_exists ha hf hk
  uniq h h' := arrow_ray_unique ha hf h h'

end Shape

section ShapeFacts

variable {S : SortSignature} {L : Location S} {i o : StableSite} {f T : RawConstellation signature}

/-- **The payload of a ray of an arrow is fixed by its sign and its site** (support; ledger
S0.sequent): one star holds one ray of each signed site. Moved here from
`CaseTyped.ArrowRelations`, beside `ArrowShape`. -/
theorem ArrowShape.payload_eq (hf : ArrowShape i o f) {k p p' : Nat} {b : Bool}
    {ℓ : StableSite} {u u' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ u))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay b ℓ u')) : u = u' := by
  have e : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ u') := by
    rw [hf.uniq h h']
    exact h'
  exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans e))).2.2

/-- **With a second star, a star of an arrow is an alternative at its input** (support; ledger
S0.H3c), against any test. Moved here from `CaseTyped.ArrowRelations`, its statement unchanged, as
the one owner of what `CaseTyped.InternalCompleteness`' `altIn_arrowPair_member` stated for the
test `[−i(x)] ⊎ G`, an instance, which is gone. Its proof here is that instance's, for any test,
since `CaseTyped.RelationalInvariance`'s `altIn_member`, which the proof in
`CaseTyped.ArrowRelations` read `AltIn` with, is not in this module's imports. -/
theorem altIn_arrow_of_ne (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) : AltIn L f T (2 * k) i := by
  refine .inl ⟨by omega, ?_⟩
  rw [show 2 * k / 2 = k by omega]
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨p', π', hp'⟩ := hf.input k' hk'
  exact ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩

end ShapeFacts

end TranscendentalSyntax.MLL.CaseTyped
