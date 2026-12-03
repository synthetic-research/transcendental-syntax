import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the arrows' placement `⊢ A^⊥, B`, its location, the arrows' shape, and its typing transport

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds what the definitions give about the arrows'
placement `arrowPlacement a b`, the sequent `⊢ A^⊥, B` with `A^⊥` at `(0, [])` and `B` at
`(1, [])`, about its location `arrowLocation κ a b`, and about the shape of the R_c-shaped arrows
there, star by star, for the modules that use them: `CaseTyped.CopyLawExecutions` (the copy law's
executions), `CaseTyped.InternalCompleteness` (IC3 and IC6) and, through it,
`CaseTyped.ArrowRelations`, `CaseTyped.JointRelations` and `CaseTyped.CopyLaw`; and the converse,
from the shape back to `RcShaped`, for `CaseTyped.FreshNormalisation` (`f°`),
`CaseTyped.DeterminacyCalibration` and `CaseTyped.Realisation` (D1-c's ground splits); and the
per-star class `PerStarArrow`, for `CaseTyped.Composition`'s general per-star lemmas (porter HF4);
and that the typing of `⊢ A^⊥, B` is immaterial, for the quotient of the case-defined arrows and
its two instances (`CaseTyped.ArrowQuotientProofs`, `CaseTyped.ArrowCategory`,
`CaseTyped.Naturals.Category`).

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

**The shape converse, beside the shape** (D1-c's realisation, the review of #492, §4: "Move the
genuinely general rcShaped_of_arrowShape, evenProfiles and branch-support facts next to ArrowShape
in ArrowPlacement when the next consumer needs the converse; the general theorem should not require
importing generated-sort normalization"). `CaseTyped.FreshNormalisation` proved the converse for
`f°`; `CaseTyped.Realisation` is its next consumer. So `rcShaped_of_arrowShape` moved here, with
`siteRayAt_iff_of_eq`, `ArrowShape.evenProfiles` and `exists_ne_occurs_or_eq`, and with
`InternalCompleteness`' `arrowLocation_isCaseTyped`, which it reads, a fact of the location; names
and statements kept.

**The typing transport, one proof** (the switch-over to the quotient owner; the reviews of #531,
6165264900, item 7, and of #542, 6171532939, item 3). That the typing of `⊢ A^⊥, B` is immaterial
was proved three times: at the generated types in `CaseTyped.ArrowCategory` (six lemmas, and five
on the placement alone), over any sort signature in `CaseTyped.Naturals.Category` (the same six),
and again over any sort signature in `CaseTyped.ArrowQuotientProofs`, which could import neither.
The review of #531: "The six generic congruence lemmas belong lower (ArrowPlacement / generic
category typing), not in Naturals". The review of #542: "Preserve the five placement-only lemmas in
a lower placement/typing owner. Move signature-independent typing transport below both
categories, ideally beside the existing arrow typing rather than make low-level users import the
whole quotient". So the eleven have one proof each, here, beside `placedSites_arrow` and
`inputSite_arrow_iff`, which the five on the placement rest on, and below every module that states
them: the proofs are `CaseTyped.ArrowCategory`'s, with the sort signature as a parameter. Their
names here are new, `…_transport`; the three modules keep their own names and exact statements,
each now this module's lemma in a line. A user of the transport imports this module and nothing
of the quotient.

**What it proves.**
- *The placement* (`placedSites_arrow`, `placedSign_arrow_input`, `placedSign_arrow_output`,
  `inputSite_arrow_iff`): its sites are the two roots `rootSite 0` and `rootSite 1`, its members
  carry `+` at the first and `−` at the second, and the first is its only input site.
- *The location* (`arrowLocation_sites`, `arrowLocation_sortAt_input`,
  `arrowLocation_sortAt_output`): the same two sites, at the sorts `κ a` and `κ b`, with no
  hypothesis on `κ`; both case-typed when `κ a` and `κ b` are sorts (`arrowLocation_isCaseTyped`).
- *The typing is immaterial* (the transport along the two sorts). On the placement alone, with no
  signature in the statements: the sites, the signs, the input site, the input rays and R00's
  admissible shape over `arrowPlacement a b` are those over `arrowPlacement a' b'`, for all atoms
  (`placedSites_arrow_transport`, `placedSign_arrow_transport`, `inputSite_arrow_transport`,
  `inputRayAt_arrow_transport`, `admissibleShaped_arrow_transport`). Over any sort signature, where
  `κ a = κ' a'` and `κ b = κ' b'`: the locations are equal (`arrowLocation_transport`), and
  R_c-shape, determinacy and R_c-admissibility hold of the same constellations
  (`rcShaped_arrow_transport`, `determinate_arrow_transport`, `rcAdmissible_arrow_transport`);
  and where both atoms are case-typed, at the sorts `A` and `B`, the sequents have the same members
  and the same case-defined arrows (`arrowSequent_transport`, `caseArrow_transport`).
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
- *The converse* (`rcShaped_of_arrowShape`): at the arrows' placement, an arrow-shaped, typed
  constellation with finite support, a star and pairwise non-unifiable guards is R_c-shaped. Its
  splits are at the input, with even profiles (`ArrowShape.evenProfiles`, by
  `siteRayAt_iff_of_eq`), and a branch keeps one star, found by a search below the support's bound
  (`exists_ne_occurs_or_eq`), so it is admissible-shaped.
- *The per-star arrows* (`PerStarArrow`; porter HF4, HD4e, issuecomment-7327782545): finite
  support, typing at the arrows' location and `ArrowShape`, with no split condition, the class
  that `CaseTyped.Composition`'s general per-star lemmas take. An R_c-shaped arrow is one, given
  only its input's sort (`perStarArrow_of_rcShaped`), whose shape is `arrowShape_of_rcShaped`'s;
  conversely one with a star and pairwise non-unifiable guards is R_c-shaped
  (`rcShaped_of_arrowShape`). It is bundled here, beside `ArrowShape` and the converse, its lowest
  owner: the structure is new, and `rcShaped_of_arrowShape`'s hypotheses are its fields with a star
  and the disjointness.

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Constellations`,
`CaseTyped.Bundles`, `CaseTyped.Behaviours` and `CaseTyped.Targets`, unchanged. `holdsPlusAt_input`
reads its star's ray with R00's `LocalisedStellar.rayRef_of_some` and `dite_eq_left`, which
`CaseTyped.RelationalInvariance`'s `rayRef_eq_rayAt` and `starRayAt_val` restate, and
`altIn_arrow_of_ne` unfolds `AltIn` where `CaseTyped.ArrowRelations` used F2's `altIn_member`, so
that this module needs no import beyond `CaseTyped.Targets`. The converse's proofs do the same: they
read a star's rays with `LocalisedStellar.rayRef_of_some` (where `CaseTyped.FreshNormalisation` used
F2's `rayRef_eq_rayAt`, `starRayAt_val`, `exists_of_starRayAt` and `rayRef_congr`) and a ray's sort
context with `RawConstellation.exists_ray_of_rayRef` (where it used `CaseTyped.PointTests`'
`Typed.rayTyped`).

**What is not claimed.** Anything about the members or the tests of `⊢ A^⊥, B`, but that they
read the typing at the two atoms only, through their sorts (`arrowSequent_transport`,
`caseArrow_transport`): which constellations are members is `CaseTyped.Roles`',
`CaseTyped.InternalCompleteness`' and `CaseTyped.CopyLawExecutions`'. No equality of two
placements either: what is equal is what R_c-shape, determinacy and the sequent read through them.
And nothing at an R00 atom, where R00's generators read the atom's index: `arrowSequent_transport`
and `caseArrow_transport` ask both atoms to be case-typed.

**Choice.** None: every declaration here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, with the rows it had
where it was first proved: the placement and location lemmas given S0.sequent and S0.interface, and
`holdsPlusAt_input` and the stars' lemmas given S0.sequent, S0.interface and S0.H3c (DT record
7236434619), the rows that `CaseTyped.CopyLawExecutions` gave them; `ArrowShape`,
`arrowShape_of_rcShaped` and `ArrowShape.payload_eq` under S0.sequent, `isAlternative_arrow_iff`
and `altIn_arrow_of_ne` under S0.H3c, the rows of `CaseTyped.InternalCompleteness` and
`CaseTyped.ArrowRelations`; `arrowLocation_isCaseTyped` under S0.interface, its row in
`CaseTyped.InternalCompleteness`; and the converse with its lemmas, `rcShaped_of_arrowShape` and
`exists_ne_occurs_or_eq` under S0.sequent and `siteRayAt_iff_of_eq` and `ArrowShape.evenProfiles`
under S0.H3c, their rows in `CaseTyped.FreshNormalisation`; and HF4's `PerStarArrow`, with its
fields, and `perStarArrow_of_rcShaped`, under S0.sequent, beside `ArrowShape`'s rows; and the
eleven transport lemmas under S0.sequent, the rows of the lemmas of `CaseTyped.ArrowCategory`,
`CaseTyped.Naturals.Category` and `CaseTyped.ArrowQuotientProofs` that restate them. Supplied
here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for the sites `rootSite`; through it `CaseTyped.Behaviours`
(`arrowPlacement`, `arrowLocation`, `arrowSequent`, `CaseArrow`), `CaseTyped.Constellations`
(`InputSite`, `InputRayAt`, `HoldsPlusAt`, `IsAlternative`, `IsBranch`, `RcShaped`, `Determinate`,
`RcAdmissible`), `CaseTyped.Bundles` (`AltIn`), the library's
`placedSites` and `placedSign`, the library's `RawConstellation.exists_ray_of_rayRef`, and R00's
`LocalisedStellar.rayRef_of_some`, `siteRay_inj`, `siteRay_not_plain`, `Unifiable` and
`AdmissibleShaped`. No foundation module imports this one; `CaseTyped.CopyLawExecutions` and
`CaseTyped.InternalCompleteness` do.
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

/-- **Both roots are case-typed sites of `⊢ A^⊥, B`** (support; ledger S0.interface). Moved here
from `CaseTyped.InternalCompleteness`, beside the location's sites and sorts, with the shape
converse `rcShaped_of_arrowShape` below, which reads it; statement unchanged. -/
theorem arrowLocation_isCaseTyped {A B : CaseSort S.Base} (ha : κ a = some A)
    (hb : κ b = some B) :
    (arrowLocation κ a b).IsCaseTyped (rootSite 0) ∧
      (arrowLocation κ a b).IsCaseTyped (rootSite 1) :=
  ⟨⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩,
    ⟨B, arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩⟩

end Placement

/-! ## The typing is immaterial: the transport along the two sorts

The placement of `⊢ A^⊥, B` is read through its sites, its signs and its input site, which are the
same for every pair of atoms; and its location, and the shape, the determinacy and the membership
of its arrows, read the assignment `κ` at the two atoms only, through their sorts. Each has one
proof, here, over any sort signature, and three modules restate it under a name of their own, in a
line: the quotient owner (`CaseTyped.ArrowQuotientProofs`, `arrowQuotientLocation_congr` to
`arrowQuotientCaseArrow_congr`), the generated types' category (`CaseTyped.ArrowCategory`,
`arrowLocation_congr` to `caseArrow_congr`, and the five on the placement alone,
`placedSites_arrow_congr` to `admissibleShaped_arrow_congr`) and the category at N
(`CaseTyped.Naturals.Category`, `arrowLocation_congr_at` to `caseArrow_congr_at`). Until the
switch-over to the quotient owner each of the three proved its own copy. The proofs moved here as
the reviews ask (the review of #531, 6165264900, item 7: "The six generic congruence lemmas belong
lower (ArrowPlacement / generic category typing), not in Naturals"; the review of #542,
6171532939, item 3: "Preserve the five placement-only lemmas in a lower placement/typing owner.
Move signature-independent typing transport below both categories, ideally beside the existing
arrow typing rather than make low-level users import the whole quotient"). What is transported is
each component of an arrow's shape, its determinacy and its sequent's tests, along the equality of
the two sorts; no equality of two placements is asserted. -/

section TypingTransport

variable {S : SortSignature} {κ κ' : Nat → Option (CaseSort S.Base)} {a b a' b' : Nat}

/-- **The sites of `⊢ A^⊥, B` do not depend on its atoms** (support; ledger S0.sequent): they are
the two roots (`placedSites_arrow`). An equality of predicates on sites, with no signature in it.
No choice. -/
theorem placedSites_arrow_transport :
    placedSites (arrowPlacement a b) = placedSites (arrowPlacement a' b') :=
  funext fun _ => propext (placedSites_arrow.trans placedSites_arrow.symm)

/-- **Nor do its signs** (support; ledger S0.sequent): a leaf's sign reads whether it is an atom
or a negated atom, not its index, so the two are equal by definition. No axiom. -/
theorem placedSign_arrow_transport :
    placedSign (arrowPlacement a b) = placedSign (arrowPlacement a' b') :=
  rfl

/-- **Nor its input site** (support; ledger S0.sequent): the first root (`inputSite_arrow_iff`).
No choice. -/
theorem inputSite_arrow_transport :
    InputSite (arrowPlacement a b) = InputSite (arrowPlacement a' b') :=
  funext fun _ => propext (inputSite_arrow_iff.trans inputSite_arrow_iff.symm)

/-- **Nor R00's admissible shape over it** (support; ledger S0.sequent), which reads the placement
through its sites and signs only. No choice. -/
theorem admissibleShaped_arrow_transport {Φ : RawConstellation signature} :
    LocalisedStellar.AdmissibleShaped (arrowPlacement a b) Φ ↔
      LocalisedStellar.AdmissibleShaped (arrowPlacement a' b') Φ := by
  have hs := placedSites_arrow_transport (a := a) (b := b) (a' := a') (b' := b')
  constructor
  · intro h
    exact ⟨h.support, hs ▸ h.located, h.sign, h.uniq, fun ℓ hℓ => h.cover ℓ (hs ▸ hℓ), h.holds⟩
  · intro h
    exact ⟨h.support, hs ▸ h.located, h.sign, h.uniq, fun ℓ hℓ => h.cover ℓ (hs ▸ hℓ), h.holds⟩

/-- **Nor its input rays** (support; ledger S0.sequent). No choice. -/
theorem inputRayAt_arrow_transport :
    InputRayAt (arrowPlacement a b) = InputRayAt (arrowPlacement a' b') := by
  funext s p
  unfold InputRayAt
  rw [inputSite_arrow_transport (a := a) (b := b) (a' := a') (b' := b')]

/-- **The location of `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the location is the two roots, at the sorts `κ a` and `κ b`. No choice. -/
theorem arrowLocation_transport (ha : κ a = κ' a') (hb : κ b = κ' b') :
    arrowLocation κ a b = arrowLocation κ' a' b' := by
  simp only [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation, ha, hb]

/-- **R_c-shape at `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): its location through `arrowLocation_transport`, and its placement through the
sites, the input site, the input rays and R00's admissible shape, which do not depend on the atoms
(`inputSite_arrow_transport`, `inputRayAt_arrow_transport`, `admissibleShaped_arrow_transport`).
No choice. -/
theorem rcShaped_arrow_transport (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f := by
  have hL : placedLocation κ (arrowPlacement a b) = placedLocation κ' (arrowPlacement a' b') :=
    arrowLocation_transport ha hb
  have hI := inputSite_arrow_transport (a := a) (b := b) (a' := a') (b' := b')
  have hR := inputRayAt_arrow_transport (a := a) (b := b) (a' := a') (b' := b')
  constructor
  · intro h
    refine ⟨h.support, hL ▸ h.typed, hL ▸ h.splits, ?_, fun k d hd => ?_, fun B hB => ?_⟩
    · unfold OneInputPerStar
      rw [← hR]
      exact h.oneInput
    · rw [← hI]
      exact h.splitsAtInputs k d (hL ▸ hd)
    · exact admissibleShaped_arrow_transport.mp (h.branches B (hL ▸ hB))
  · intro h
    refine ⟨h.support, hL ▸ h.typed, hL ▸ h.splits, ?_, fun k d hd => ?_, fun B hB => ?_⟩
    · unfold OneInputPerStar
      rw [hR]
      exact h.oneInput
    · rw [hI]
      exact h.splitsAtInputs k d (hL ▸ hd)
    · exact admissibleShaped_arrow_transport.mp (h.branches B (hL ▸ hB))

/-- **So does determinacy** (support; ledger S0.sequent): through the location and the input site.
No choice. -/
theorem determinate_arrow_transport (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f := by
  unfold Determinate
  rw [arrowLocation_transport ha hb,
    inputSite_arrow_transport (a := a) (b := b) (a' := a') (b' := b')]

/-- **And R_c-admissibility** (support; ledger S0.sequent). No choice. -/
theorem rcAdmissible_arrow_transport (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  ⟨fun h => ⟨(rcShaped_arrow_transport ha hb).mp h.toRcShaped,
      (determinate_arrow_transport ha hb).mp h.determinate⟩,
    fun h => ⟨(rcShaped_arrow_transport ha hb).mpr h.toRcShaped,
      (determinate_arrow_transport ha hb).mpr h.determinate⟩⟩

/-- **The members of `⊢ A^⊥, B` read `κ` at its two atoms only, through their sorts, over a sort
signature** (support; ledger S0.sequent): at a case-typed atom, the positive literal is the
co-points' orthogonal and the negative literal the type, both at the literal's location, and
neither reads the atom's index (`posLiteral`, `negLiteral`). At an R00 atom R00's generators read
the index, which is why both atoms are asked to be case-typed. An equality of the two sequents'
sets of members. No choice. -/
theorem arrowSequent_transport {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' := by
  simp only [arrowSequent, sequentC, placedC, placedTestsC, testsC, interpC, posLiteral,
    negLiteral, formulaLocation, placedLocation, literalLocation, rootPlacement, ha, hb, ha', hb']

/-- **The case-defined arrows `A → B` do not depend on the typing, over a sort signature**
(support; ledger S0.sequent): at every `κ`, `a` and `b` with `κ a = some A` and `κ b = some B`
they are the same constellations, being the R_c-admissible members
(`rcAdmissible_arrow_transport`, `arrowSequent_transport`). No choice. -/
theorem caseArrow_transport {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B)
    {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f := by
  unfold CaseArrow
  rw [rcAdmissible_arrow_transport (ha.trans ha'.symm) (hb.trans hb'.symm),
    arrowSequent_transport ha ha' hb hb']

end TypingTransport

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

section PerStar

variable {S : SortSignature}

/-- **A per-star arrow `A → B`** (support; ledger S0.sequent; HD4e, issuecomment-7327782545: "extend
#496's per-star geometry/grounding/actualisation lemmas from RcShaped factors to merely finite typed
per-star ArrowShape (plain payloads/pads), with no split disjointness"): a constellation with finite
support, typed at the arrows' location `⊢ A^⊥, B`, each of whose stars has the single-leaf arrow
shape (`ArrowShape`): one `+` ray at the input, one `−` ray at the output, every other ray a pad.
Typing makes every payload and every pad plain (`RayTyped`: a payload in `T_τ` or an R00 payload, a
pad an R00 payload), so plainness is not asked apart. No split condition: two guards may unify, or
be equal. An R_c-shaped arrow is one (`perStarArrow_of_rcShaped`), and one with a star and pairwise
non-unifiable guards is R_c-shaped (`rcShaped_of_arrowShape`, given those). The empty constellation
is one, so a star is asked apart where it is needed. -/
structure PerStarArrow (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
    (f : RawConstellation signature) : Prop where
  /-- Finite support. -/
  support : ∃ N, f.SupportBelow N
  /-- Typed at the arrows' location. -/
  typed : Typed S (arrowLocation κ a b) f
  /-- The single-leaf arrow shape, star by star. -/
  shape : ArrowShape (rootSite 0) (rootSite 1) f

end PerStar

section Shape

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **An R_c-shaped arrow `A → B` is a per-star arrow** (support; ledger S0.sequent; HD4e,
issuecomment-7327782545): its support and its typing, and the single-leaf arrow shape of its stars,
each star a branch of the arrow (`isBranch_soloBranch`), so admissible-shaped in R00's sense:
located at the two leaves, each site ray of the members' sign there, at most one at each, and one
at each (`arrow_rays`, `arrow_input_exists`, `arrow_output_exists`, `arrow_ray_unique`). Of
`RcShaped`'s fields the shape uses `oneInput`, `branches` and, of `splits`, only `oneSplit`: neither
the disjointness of guards nor `splitsAtInputs`. Only the input's sort is asked;
`arrowShape_of_rcShaped` is its shape. -/
theorem perStarArrow_of_rcShaped (ha : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) :
    PerStarArrow κ a b f where
  support := hf.support
  typed := hf.typed
  shape :=
    ⟨fun {_ _ _ _ _} h => by
        rcases arrow_rays ha hf h with ⟨π, he, -⟩ | ⟨t, he, -⟩ | hp
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩
        · exact absurd hp LocalisedStellar.siteRay_not_plain,
      fun _ hk => arrow_input_exists ha hf hk, fun _ hk => arrow_output_exists ha hf hk,
      fun {_ _ _ _ _ _ _} h h' => arrow_ray_unique ha hf h h'⟩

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
`CaseTyped.InternalCompleteness`, its statement unchanged; its fields are the lemmas above
(`arrow_rays`, `arrow_input_exists`, `arrow_output_exists`, `arrow_ray_unique`), which proved the
same from the same branch construction. Since HF4 it is the shape of the per-star arrow
(`perStarArrow_of_rcShaped`), which builds it: one construction. -/
theorem arrowShape_of_rcShaped (ha : κ a = some A) (_hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) : ArrowShape (rootSite 0) (rootSite 1) f :=
  (perStarArrow_of_rcShaped ha hf).shape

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

/-! ## The converse: an arrow-shaped, typed constellation with disjoint guards is R_c-shaped

The converse of `arrowShape_of_rcShaped` at the arrows' placement, with the facts it rests on.
Moved here from `CaseTyped.FreshNormalisation`, beside `ArrowShape`, when D1-c's realisation
(`CaseTyped.Realisation`) became its next consumer, as the review of #492 asks (§4: "Move the
genuinely general rcShaped_of_arrowShape, evenProfiles and branch-support facts next to ArrowShape
in ArrowPlacement when the next consumer needs the converse; the general theorem should not require
importing generated-sort normalization"). Names and statements are kept. The proofs read a star's
rays with R00's `LocalisedStellar.rayRef_of_some`, and a typed star's context off its typing, where
`CaseTyped.FreshNormalisation` used `CaseTyped.RelationalInvariance`'s `rayRef_eq_rayAt`,
`starRayAt_val`, `exists_of_starRayAt` and `rayRef_congr` and `CaseTyped.PointTests`'
`Typed.rayTyped`: this module imports neither. -/

section ArrowShaped

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **A site ray of a star fixes the signs and sites of its position** (support; ledger S0.H3c).
Moved here from `CaseTyped.FreshNormalisation`. -/
theorem siteRayAt_iff_of_eq {s : RawStar signature} {j : Fin s.1} {b' : Bool} {ℓ' : StableSite}
    {u' : Term signature} (h : s.2 j = LocalisedStellar.siteRay b' ℓ' u') {b : Bool}
    {ℓ : StableSite} : SiteRayAt s j b ℓ ↔ b = b' ∧ ℓ = ℓ' := by
  constructor
  · rintro ⟨u, hu⟩
    rw [h] at hu
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨u', h⟩

/-- **Two stars of the single-leaf arrow shape have even profiles** (support; ledger S0.H3c; B10's
even split): each has one site ray at the input and one at the output, matched with each other. No
choice: the matching is decided by the input's position. Moved here from
`CaseTyped.FreshNormalisation`. -/
theorem ArrowShape.evenProfiles {i o : StableSite} (hf : ArrowShape i o f) {k k' : Nat}
    {s s' : RawStar signature} (hs : f k = some s) (hs' : f k' = some s') : EvenProfiles s s' := by
  have pos : ∀ {kk : Nat} {st : RawStar signature}, f kk = some st →
      (∃ (ji jo : Fin st.1) (π t : Term signature),
        st.2 ji = LocalisedStellar.siteRay true i π ∧
          st.2 jo = LocalisedStellar.siteRay false o t) ∧
      (∀ (j : Fin st.1) c ℓ u, st.2 j = LocalisedStellar.siteRay c ℓ u →
        (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)) ∧
      (∀ (j j' : Fin st.1) c ℓ u u', st.2 j = LocalisedStellar.siteRay c ℓ u →
        st.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j') := by
    intro kk st hst
    have hk : Occurs f kk := by
      unfold Occurs
      rw [hst]
      rfl
    -- the star's rays, read through `rayRef`
    have hat : ∀ j : Fin st.1, f.rayRef kk j.val = some (st.2 j) := fun j => by
      rw [LocalisedStellar.rayRef_of_some hst, dite_eq_left j.isLt]
    have hpos : ∀ {p : Nat} {r : Term signature}, f.rayRef kk p = some r →
        ∃ j : Fin st.1, st.2 j = r := fun {p r} h => by
      rw [LocalisedStellar.rayRef_of_some hst] at h
      by_cases hp : p < st.1
      · rw [dite_eq_left hp] at h
        exact ⟨⟨p, hp⟩, Option.some.inj h⟩
      · rw [dite_eq_right hp] at h
        cases h
    obtain ⟨pi, π, hpi⟩ := hf.input kk hk
    obtain ⟨po, t, hpo⟩ := hf.output kk hk
    obtain ⟨ji, hji⟩ := hpos hpi
    obtain ⟨jo, hjo⟩ := hpos hpo
    refine ⟨⟨ji, jo, π, t, hji, hjo⟩, fun j c ℓ u h => hf.sign (k := kk) (p := j.val) (u := u)
      (by rw [hat, h]), fun j j' c ℓ u u' h h' => ?_⟩
    exact Fin.ext (hf.uniq (k := kk) (u := u) (u' := u') (by rw [hat, h]) (by rw [hat, h']))
  obtain ⟨⟨ji, jo, π, t, hji, hjo⟩, hsg, hun⟩ := pos hs
  obtain ⟨⟨ji', jo', π', t', hji', hjo'⟩, hsg', hun'⟩ := pos hs'
  have hio : jo ≠ ji := fun e => by
    rw [e, hji] at hjo
    exact absurd (LocalisedStellar.siteRay_inj hjo).1 (by decide)
  have hio' : jo' ≠ ji' := fun e => by
    rw [e, hji'] at hjo'
    exact absurd (LocalisedStellar.siteRay_inj hjo').1 (by decide)
  -- a site-ray position is the input's or the output's
  have two : ∀ {st : RawStar signature} {ji jo : Fin st.1} {π t : Term signature},
      st.2 ji = LocalisedStellar.siteRay true i π → st.2 jo = LocalisedStellar.siteRay false o t →
      (∀ (j : Fin st.1) c ℓ u, st.2 j = LocalisedStellar.siteRay c ℓ u →
        (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)) →
      (∀ (j j' : Fin st.1) c ℓ u u', st.2 j = LocalisedStellar.siteRay c ℓ u →
        st.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j') →
      ∀ q : {p : Fin st.1 // IsSiteRayPos st p}, q.1 ≠ ji → q.1 = jo := by
    intro st ji jo π t hji hjo hsg hun q hq
    obtain ⟨c, ℓ, u, hu⟩ := q.2
    rcases hsg _ c ℓ u hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hun _ _ _ _ _ _ hu hji) hq
    · exact hun _ _ _ _ _ _ hu hjo
  let F : {p : Fin s.1 // IsSiteRayPos s p} → {p : Fin s'.1 // IsSiteRayPos s' p} := fun q =>
    if q.1 = ji then ⟨ji', true, i, π', hji'⟩ else ⟨jo', false, o, t', hjo'⟩
  let G : {p : Fin s'.1 // IsSiteRayPos s' p} → {p : Fin s.1 // IsSiteRayPos s p} := fun q =>
    if q.1 = ji' then ⟨ji, true, i, π, hji⟩ else ⟨jo, false, o, t, hjo⟩
  refine ⟨⟨F, G, fun q => ?_, fun q => ?_⟩, fun q c ℓ => ?_⟩
  · by_cases hq : q.1 = ji
    · show G (if q.1 = ji then _ else _) = q
      rw [ite_eq_left hq]
      show (if ji' = ji' then _ else _) = q
      rw [ite_eq_left rfl]
      exact Subtype.ext hq.symm
    · show G (if q.1 = ji then _ else _) = q
      rw [ite_eq_right hq]
      show (if jo' = ji' then _ else _) = q
      rw [ite_eq_right hio']
      exact Subtype.ext (two hji hjo hsg hun q hq).symm
  · by_cases hq : q.1 = ji'
    · show F (if q.1 = ji' then _ else _) = q
      rw [ite_eq_left hq]
      show (if ji = ji then _ else _) = q
      rw [ite_eq_left rfl]
      exact Subtype.ext hq.symm
    · show F (if q.1 = ji' then _ else _) = q
      rw [ite_eq_right hq]
      show (if jo = ji then _ else _) = q
      rw [ite_eq_right hio]
      exact Subtype.ext (two hji' hjo' hsg' hun' q hq).symm
  · show SiteRayAt s q.1 c ℓ ↔ SiteRayAt s' (F q).1 c ℓ
    simp only [F]
    split
    · rename_i hq
      rw [hq, siteRayAt_iff_of_eq hji]
      exact (siteRayAt_iff_of_eq hji').symm
    · rename_i hq
      rw [two hji hjo hsg hun q hq, siteRayAt_iff_of_eq hjo]
      exact (siteRayAt_iff_of_eq hjo').symm

/-- **A constellation with finite support has a second star or only one** (support; ledger
S0.sequent), decided by a search below its bound, with no choice. -/
theorem exists_ne_occurs_or_eq {N : Nat} (hN : f.SupportBelow N) (k : Nat) :
    (∃ k', k' ≠ k ∧ Occurs f k') ∨ ∀ k', Occurs f k' → k' = k := by
  cases h : (List.range N).any (fun k' => k' != k && (f k').isSome) with
  | true =>
      obtain ⟨k', -, hk'⟩ := List.any_eq_true.mp h
      obtain ⟨hne, hsome⟩ := Bool.and_eq_true_iff.mp hk'
      exact .inl ⟨k', bne_iff_ne.mp hne, hsome⟩
  | false =>
      refine .inr fun k' hk' => Decidable.byContradiction fun hne => ?_
      have hany : (List.range N).any (fun k' => k' != k && (f k').isSome) = true :=
        List.any_eq_true.mpr ⟨k', List.mem_range.mpr (hN k' hk'),
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne, hk'⟩⟩
      rw [h] at hany
      cases hany

/-- **An arrow-shaped, typed constellation with a star and disjoint guards is R_c-shaped** (support;
ledger S0.sequent; B19, the converse of IC6's `arrowShape_of_rcShaped`): its splits are at the
input, with one guard per alternative, disjoint guards and even profiles
(`ArrowShape.evenProfiles`); each star holds the one input ray; and a branch keeps at most one star,
two stars of it being alternatives of the input's split, and at least one, so it is
admissible-shaped. No choice: the branch's star is found by a search below the support's bound
(`exists_ne_occurs_or_eq`). Moved here from `CaseTyped.FreshNormalisation`, its statement unchanged;
its consumers are `CaseTyped.FreshNormalisation` (`rcShaped_freshNormal`),
`CaseTyped.DeterminacyCalibration` (`rcShaped_calOneStar`) and `CaseTyped.Realisation`
(`rcShaped_groundSplit`). -/
theorem rcShaped_of_arrowShape (ha : κ a = some A) (hb : κ b = some B)
    (hf : ArrowShape (rootSite 0) (rootSite 1) f) (hT : Typed S (arrowLocation κ a b) f)
    (hsupp : ∃ N, f.SupportBelow N) (hne : ∃ k, Occurs f k)
    (hdisj : ∀ {k k' p p' : Nat} {π π' : Term signature}, k ≠ k' →
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') →
      ¬ LocalisedStellar.Unifiable π π') :
    RcShaped κ (arrowPlacement a b) f := by
  have hplus : ∀ {k : Nat} {d : StableSite}, HoldsPlusAt f k d → d = rootSite 0 := by
    rintro k d ⟨p, t, hp⟩
    rcases hf.sign hp with ⟨-, rfl⟩ | ⟨h, -⟩
    · rfl
    · cases h
  have hcti := (arrowLocation_isCaseTyped ha hb).1
  have halt : ∀ {k k' : Nat}, Occurs f k → Occurs f k' → k' ≠ k →
      IsAlternative (arrowLocation κ a b) f k (rootSite 0) := fun {k k'} hk hk' hne => by
    obtain ⟨p, π, hp⟩ := hf.input k hk
    obtain ⟨p', π', hp'⟩ := hf.input k' hk'
    exact ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩
  refine ⟨hsupp, hT, ⟨fun k d _ p p' g g' hg hg' => hf.uniq hg hg', ?_, fun k d d' hd hd' =>
    (hplus hd.2.1).trans (hplus hd'.2.1).symm, fun k k' d s s' _ _ hs hs' =>
    hf.evenProfiles hs hs'⟩, fun k s hs => ?_, fun k d hd => inputSite_arrow_iff.mpr
    (hplus hd.2.1), fun Bc hB => ?_⟩
  · intro k k' d hk hk' hne p p' g g' hg hg'
    obtain rfl := hplus hk.2.1
    exact hdisj hne hg hg'
  · have hk : Occurs f k := by
      unfold Occurs
      rw [hs]
      rfl
    -- the star's rays, read through `rayRef`
    have hat : ∀ j : Fin s.1, f.rayRef k j.val = some (s.2 j) := fun j => by
      rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left j.isLt]
    obtain ⟨p, π, hp⟩ := hf.input k hk
    obtain ⟨j, hj⟩ : ∃ j : Fin s.1, s.2 j = LocalisedStellar.siteRay true (rootSite 0) π := by
      rw [LocalisedStellar.rayRef_of_some hs] at hp
      by_cases hpl : p < s.1
      · rw [dite_eq_left hpl] at hp
        exact ⟨⟨p, hpl⟩, Option.some.inj hp⟩
      · rw [dite_eq_right hpl] at hp
        cases hp
    refine ⟨j, ⟨rootSite 0, π, inputSite_arrow_iff.mpr rfl, hj⟩, fun q ⟨ℓ, t, hℓ, hq⟩ => ?_⟩
    obtain rfl := inputSite_arrow_iff.mp hℓ
    exact Fin.ext (hf.uniq (by rw [hat, hq]) (by rw [hat, hj]))
  · obtain ⟨hsub, hkeep, hone, hat⟩ := hB
    -- the branch's stars are stars of `f`, and its rays rays of `f`
    have hBf : ∀ {k : Nat}, (Bc k).isSome → Bc k = f k := fun {k} hk =>
      (hsub k).resolve_right fun e => by rw [e] at hk; cases hk
    have hrayB : ∀ {k : Nat} (p : Nat), (Bc k).isSome → Bc.rayRef k p = f.rayRef k p :=
      fun {k} p hk => by
        unfold RawConstellation.rayRef
        rw [hBf hk]
    have hray : ∀ {k p : Nat} {x : Term signature}, Bc.rayRef k p = some x →
        f.rayRef k p = some x := fun {k p x} h => by
      rw [← hrayB p (RawConstellation.isSome_of_rayRef h)]
      exact h
    obtain ⟨N, hN⟩ := hsupp
    -- a star of the branch
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Bc k₀).isSome := by
      obtain ⟨k, hk⟩ := hne
      rcases exists_ne_occurs_or_eq hN k with ⟨k', hne', hk'⟩ | huniq
      · obtain ⟨k₀, hk₀, he⟩ := hone k (rootSite 0) (halt hk hk' hne')
        refine ⟨k₀, ?_⟩
        rw [he]
        obtain ⟨-, ⟨p, t, hp⟩, -⟩ := hk₀
        exact RawConstellation.isSome_of_rayRef hp
      · refine ⟨k, ?_⟩
        rw [hkeep k fun ⟨d, hd⟩ => by
          obtain ⟨-, -, k', hk'ne, p, t, hp⟩ := hd
          exact hk'ne (huniq k' (RawConstellation.isSome_of_rayRef hp))]
        exact hk
    refine ⟨⟨N, fun k hk => hN k (by rw [← hBf hk]; exact hk)⟩, fun k p x hx => ?_,
      fun {k p c ℓ t} h => ?_, ⟨fun {ℓ k p k' p' t t'} h h' => ?_⟩, fun ℓ hℓ => ?_,
      fun k hk => ?_⟩
    · -- located: the ray is typed, under the sort context of its star
      obtain ⟨Γ, hΓ⟩ : ∃ Γ, RayTyped S (arrowLocation κ a b) Γ x := by
        obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef (hray hx)
        obtain ⟨Γ, hΓ⟩ := hT k ⟨r.count, r.star⟩ r.found
        exact ⟨Γ, hΓ r.index⟩
      rcases hΓ with ⟨c, ℓ, t, rfl, hℓ, ⟨τ, -, ht⟩ | ⟨-, ht⟩⟩ | hpad
      · exact .inl ⟨c, ℓ, t, placedSites_arrow.mpr (arrowLocation_sites.mp hℓ), ht.plainTerm, rfl⟩
      · exact .inl ⟨c, ℓ, t, placedSites_arrow.mpr (arrowLocation_sites.mp hℓ), ht.1, rfl⟩
      · exact .inr hpad.1
    · -- sign
      rcases hf.sign (hray h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact placedSign_arrow_input.symm
      · exact placedSign_arrow_output.symm
    · -- at most one ray at each site
      by_cases hkk : k = k'
      · subst hkk
        rw [hf.uniq (hray h) (hray h')]
      · have hk : Occurs f k := RawConstellation.isSome_of_rayRef (hray h)
        have hk' : Occurs f k' := RawConstellation.isSome_of_rayRef (hray h')
        exact absurd (hat k k' (rootSite 0) (halt hk hk' (Ne.symm hkk)) (halt hk' hk hkk)
          (hBf (RawConstellation.isSome_of_rayRef h)) (hBf (RawConstellation.isSome_of_rayRef h')))
          hkk
    · -- every leaf is covered, by the branch's star
      have hk₀f : Occurs f k₀ := by
        unfold Occurs
        rw [← hBf hk₀]
        exact hk₀
      rcases placedSites_arrow.mp hℓ with rfl | rfl
      · obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀f
        exact ⟨k₀, p, π, by rw [hrayB p hk₀, placedSign_arrow_input]; exact hp⟩
      · obtain ⟨p, t, hp⟩ := hf.output k₀ hk₀f
        exact ⟨k₀, p, t, by rw [hrayB p hk₀, placedSign_arrow_output]; exact hp⟩
    · -- every star holds a site ray
      have hkf : Occurs f k := by
        unfold Occurs
        rw [← hBf hk]
        exact hk
      obtain ⟨p, π, hp⟩ := hf.input k hkf
      exact ⟨rootSite 0, p, π, by rw [hrayB p hk, placedSign_arrow_input]; exact hp⟩

end ArrowShaped

end TranscendentalSyntax.MLL.CaseTyped
