import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the arrows' placement `⊢ A^⊥, B`, its sites, signs and location

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds what the definitions give about the arrows'
placement `arrowPlacement a b`, the sequent `⊢ A^⊥, B` with `A^⊥` at `(0, [])` and `B` at
`(1, [])`, and about its location `arrowLocation κ a b`, for the two modules that use them:
`CaseTyped.CopyLawExecutions` (the copy law's executions) and `CaseTyped.InternalCompleteness`
(IC3 and IC6).

**Why a module of its own.** Both of those modules declared `arrowLocation_sites`,
`arrowLocation_sortAt_input`, `arrowLocation_sortAt_output` and `holdsPlusAt_input` in the one
namespace, so no module could import the two. The review of #482 set the rule for such sibling
collisions: "Move the … declarations to the lowest actual owner …, one definition each". So each of
the four has one definition, here, and both modules import this one: `CopyLawExecutions`' versions,
the general ones, moved here from `CaseTyped.CopyLawExecutions` with the placement lemmas they rest
on. `InternalCompleteness`' versions took `κ a = some A` and `κ b = some B` and concluded `some A`
and `some B`; its uses now compose with those hypotheses (`arrowLocation_sortAt_input.trans ha`),
and its own placement lemmas, which stated the same, give way to these.

**What it proves.**
- *The placement* (`placedSites_arrow`, `placedSign_arrow_input`, `placedSign_arrow_output`,
  `inputSite_arrow_iff`): its sites are the two roots `rootSite 0` and `rootSite 1`, its members
  carry `+` at the first and `−` at the second, and the first is its only input site.
- *The location* (`arrowLocation_sites`, `arrowLocation_sortAt_input`,
  `arrowLocation_sortAt_output`): the same two sites, at the sorts `κ a` and `κ b`, with no
  hypothesis on `κ`.
- *Every star of an R_c-shaped arrow holds a `+` ray at the input* (`holdsPlusAt_input`): one input
  leaf per star (`RcShaped.oneInput`), and the input is the first root.

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Constellations`,
`CaseTyped.Behaviours` and `CaseTyped.Targets`, unchanged. `holdsPlusAt_input` reads its star's ray
with R00's `LocalisedStellar.rayRef_of_some` and `dite_eq_left`, which
`CaseTyped.RelationalInvariance`'s `rayRef_eq_rayAt` and `starRayAt_val` restate, so that this
module needs no import beyond `CaseTyped.Targets`.

**What is not claimed.** Anything about the members or the tests of `⊢ A^⊥, B`: those are
`CaseTyped.Roles`, `CaseTyped.InternalCompleteness` and `CaseTyped.CopyLawExecutions`.

**Choice.** None: every declaration here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, under S0.sequent; the
placement and location lemmas given S0.sequent and S0.interface, and `holdsPlusAt_input` given
S0.sequent, S0.interface and S0.H3c (DT record 7236434619), the rows that
`CaseTyped.CopyLawExecutions` gave them. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for the sites `rootSite`; through it `CaseTyped.Behaviours`
(`arrowPlacement`, `arrowLocation`), `CaseTyped.Constellations` (`InputSite`, `HoldsPlusAt`,
`RcShaped`), the library's `placedSites` and `placedSign`, and R00's
`LocalisedStellar.rayRef_of_some`. No foundation module imports this one;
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

/-! ## The stars of an R_c-shaped arrow at its input -/

section ArrowStars

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {f : RawConstellation signature}

/-- **Every star of an arrow holds a `+` ray at the input** (support; ledger S0.sequent), from one
input leaf per star. -/
theorem holdsPlusAt_input (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    (hk : (f k).isSome = true) : HoldsPlusAt f k (rootSite 0) := by
  obtain ⟨p, ⟨ℓ, t, hℓ, ht⟩, -⟩ := hf.oneInput k _ (Option.some_get hk).symm
  obtain rfl := inputSite_arrow_iff.mp hℓ
  refine ⟨p.val, t, ?_⟩
  rw [LocalisedStellar.rayRef_of_some (Option.some_get hk).symm, dite_eq_left p.isLt, ht]

end ArrowStars

end TranscendentalSyntax.MLL.CaseTyped
