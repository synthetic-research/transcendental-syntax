import Experiments.CaseTyped.Patterns
import Experiments.LocalisedStellar.Core
import Experiments.LocalisedStellar.AdmissibleShape

/-!
# R_c⁺: locations, typed constellations, points, consumers and arrows

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries B3 on constellations, B5–B8 and B19 of the
plan (issuecomment-7284732686, §1.1), with the one-constellation half of B10 (splits are per side,
so a split is a property of one constellation). Definitions, and the lemmas on them that the later
modules share (below).

**What it defines.**
- *Locations* (B5): `Location S`, a set of stable sites with a sort at each case-typed one;
  case-typed sites and R00 sites coexist (H report §1.11). `Location.single`, `Location.union`, and
  the location of a formula or a placement under an assignment `κ` of sorts to atom indices
  (`formulaLocation`, `placedLocation`).
- *Typing* (B3 on rays, stars and constellations): `RayTyped L Γ r` (a site ray at a site of `L`,
  its payload in `T_τ` at a case-typed site and an R00 payload at an R00 site, or a pad, which is an
  R00 position: `pads_are_r00 = True`, vh l. 186, plan §1.4 A7); `StarTyped` (one sort context for
  the star); `Typed`.
- *Rays and stars* (B6–B8): the blank star `[]` (`blankStar`, tfsorts `test`, ll. 294–296), points
  `[−ℓ(t)]` and consumers `[+ℓ(g)]`, one or one per guard of a family (`familyConsumers`) (tfsorts
  `point`, `test`, ll. 290–296; TFa brief ll. 14–28), the basis `Bas_τ` of closed points
  (`basisPoints`). Values carry `−` and consumers `+`, after R00's negative literals (H report
  l. 152). `NoMinusRayAt ℓ Φ`: `Φ` has no `−` ray at `ℓ`, the restriction of Lemma B to the tests
  of its normal form (TFa record 7230024791 §1, as corrected after the review of #474).
- *Splits of one constellation* (B10): `IsAlternative` (the stars holding a `+` ray at a case-typed
  site, when there are at least two; H report ll. 154–159, repair R6; vh `splits`, ll. 236–266) and
  the shape `SplitsWellShaped` (one guard per alternative, pairwise non-unifiable guards, one split
  per star, even profiles, `EvenProfiles`).
- *Arrows* (B19): `RcShaped` (DT's R_c-shaped candidates: typed, one input leaf per star, splits
  only at case-typed inputs, every branch admissible-shaped in R00's sense) and `RcAdmissible`
  (with determinacy), over a placement; the relation `ArrowRel` of a single-leaf candidate (DT's
  `R_f`, its closed-point graph) and `ExhaustiveAt`.

**What it proves.** Lemmas on these definitions, moved here, their lowest owner, in the layering
follow-up after D4:
- *The payload of a typed site ray* (`payload_of_rayTyped`): in `T_τ` at a site of sort `τ`, an R00
  payload at an R00 site. Moved here from F1's `CaseTyped.Grounding` (the review of #481, §4), so
  that F3 need not import F1. Its case-typed half, at a given sort (`inT_of_rayTyped`), moved here
  from `CaseTyped.InternalCompleteness` (the review of #487), one definition with
  `CaseTyped.CopyLawExecutions`' `arrow_payload_inT`, its instance at the arrows' location, which is
  gone.
- *Blank stars are typed*, at every location (`typed_blanks`, with `blanks_apply`, the star at each
  index). Moved here from `CaseTyped.CoPoints` (the review of #485), to the owner of `blanks`; the
  copy `Fixtures.typed_blanks` of `CaseTyped.ErasureCalibration` is gone.

**Choices made here, where the sources leave them open.**
- *A star is typed when one sort context types all its rays* (`StarTyped`). The sources annotate
  every variable occurrence (vh `Var`); a star of the sources is typed exactly when the context its
  annotations define types it, and the context is a function of the name, so a name with two sorts
  is rejected per occurrence (`GTerm.exists_sortedBy_iff`). A variable that occurs only at R00
  positions is read as an R00 variable; the executors would reject it if it carried a case sort
  (vh `typed`, ll. 204–208). No record result depends on that case.
- *Generated constructors are kept out of R00 positions and pads* (plan §1.4, after tfsorts
  `sorted_ctors`); base constructors are not (tfsorts `GEN_CTORS`), as in VH's A3 (VH report
  ll. 67–70), whose refinement carries `â` at an R00 site.
- *The split shape is part of R_c-shapedness*: "typed as in 𝒰_c" (H report l. 192) is read as typing
  together with B11(i) for the arrow's own splits.
- *Branches* are related, not chosen (`IsBranch`): every non-alternative star kept, and exactly one
  alternative of each split. No choice function is used.
- *A lone star with two `+` rays at one case-typed site is no split* (plan §1.5, item 6): it is an
  alternative only beside a second holder, as the text says (H report l. 155) and `vh` computes
  (ll. 241–258); `rc` flags it (ll. 339–355). H3_c's clause (iii) rejects it once it has a partner.
- *R_c-admissibility has no exhaustiveness clause*: the brief (TFa ll. 72–76) and H (ll. 191–196)
  list none, VH notes it (report l. 141: "§1.2's R_c-admissibility does not require
  exhaustiveness"), and (TS-H4) would be trivial otherwise. The plan's B19 says that DT's candidates
  "drop determinacy and exhaustiveness"; this reads its second half as DT's "partial coverage
  allowed" (DT report l. 12), which admissibility allows too. A reading choice, listed in the
  report.
- *The empty constellation, and the setting of the targets.* Over a placement with a leaf, as the
  arrows' `⊢ A^⊥, B` with its two, `∅` is not R_c-shaped: its one branch, `∅`, covers no leaf
  (`AdmissibleShaped.cover`), as ET's RA = R_c-admissible ∪ {∅} presupposes for arrows. That is no
  claim about every placement: over the empty placement, which has no leaf, `∅` is R_c-shaped,
  vacuously, a case that no target uses. (A blank star is R_c-shaped at no placement, since each
  star needs an input ray.) The targets that use candidates (`equivCIffRel`, `copyLaw`,
  `copyLawExecutions`) work in the nonempty single-leaf setting: the arrows' placement, single-leaf
  types, and the explicit hypothesis that the candidate has a star, as DT's statements do. DT
  counts `∅` among its candidates (DT report §1.8 (f)); that hypothesis excludes it.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That R_c-admissibility, the split shape or typing is cut out by tests:
they are supplied (TFa §4; DT, VDT), and DT's D1-a and D4 are targets to come. Nothing here is
about pairs, diagrams or verdicts.

**Ledger** (plan §4). Scope: base. Supplied here: S0.universe (B3 on constellations: `RayTyped`,
`StarTyped`, `Typed`, `R00Payload`; TFa brief ll. 85, 90–95; H report ll. 170–173; vh `typed`,
ll. 186–209; tfsorts `typed`, ll. 124–135; gvh `typed`, ll. 289–316), S0.H3c (B10 on one
constellation; H report ll. 154–159; vh `splits`, ll. 236–266; rc `splits`, ll. 334–359),
S0.interface (B5, B6; TFa brief ll. 7, 97; H report §1.11), S0.pres (B8; tfsorts ll. 290–296), and
S0.sequent's arrow shapes (B19; TFa brief ll. 72–76; H report ll. 191–196; B4 synthesis ll. 21–25;
R00's `AdmissibleShaped`; DT report ll. 12–16 for candidates and `R_f`). Support: `NoMinusRayAt`
(G0.lemmaB; TFa record 7230024791 §1, as corrected). Support, proved: `payload_of_rayTyped`,
`inT_of_rayTyped` and `typed_blanks` (S0.universe) and `blanks_apply` (S0.interface), with the rows
they had in `CaseTyped.Grounding`, `CaseTyped.InternalCompleteness` and `CaseTyped.CoPoints`.
Generated here: nothing.

**Imports.** `CaseTyped.Patterns`; `LocalisedStellar.Core`, for `siteRay`, `oneRay`, `Unifiable`,
and `siteRay_inj` and `siteRay_not_plain`, which `payload_of_rayTyped` uses;
`LocalisedStellar.AdmissibleShape`, for `AdmissibleShaped`, applied branch by branch.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Locations (B5) -/

/-- **A location** (B5; ledger S0.interface): its sites, and the sort of each case-typed one; a site
with no sort is an R00 site (vh `dual`, `typed`, the `TY` map; TFa brief ll. 7, 97). -/
structure Location (S : SortSignature) where
  /-- The sites of the location. -/
  sites : StableSite → Prop
  /-- The sort of each case-typed site; `none` at an R00 site. -/
  sortAt : StableSite → Option (CaseSort S.Base)

namespace Location

variable {S : SortSignature} (L : Location S)

/-- **`ℓ` is a case-typed site of `L`, of sort `τ`** (ledger S0.interface; B5). -/
def CaseTypedAt (ℓ : StableSite) (τ : CaseSort S.Base) : Prop := L.sites ℓ ∧ L.sortAt ℓ = some τ

/-- **`ℓ` is a case-typed site of `L`** (ledger S0.interface; B5, B9). -/
def IsCaseTyped (ℓ : StableSite) : Prop := ∃ τ, L.CaseTypedAt ℓ τ

/-- **The location `{ℓ : τ}`** (ledger S0.interface), one case-typed site (TFa brief l. 7: a type at
its own site). -/
def single (ℓ : StableSite) (τ : CaseSort S.Base) : Location S where
  sites := (· = ℓ)
  sortAt := fun ℓ' => if ℓ' = ℓ then some τ else none

/-- **The union of two locations** (ledger S0.interface): the sorts of the first first. -/
def union (L₁ L₂ : Location S) : Location S where
  sites := fun ℓ => L₁.sites ℓ ∨ L₂.sites ℓ
  sortAt := fun ℓ => (L₁.sortAt ℓ).or (L₂.sortAt ℓ)

/-- **The empty location** (ledger S0.interface). -/
def empty : Location S := ⟨fun _ => False, fun _ => none⟩

/-- **The location `{ℓ}` of one R00 site** (ledger S0.interface; B5, H report §1.11). -/
def r00 (ℓ : StableSite) : Location S := ⟨(· = ℓ), fun _ => none⟩

end Location

variable {S : SortSignature}

/-- **The location of a formula at an address** (B5, B18; ledger S0.sequent): its leaf sites
(`formulaSites`), each leaf of atom index `i` with the sort `κ i`, or an R00 site when `κ i` is
`none`. -/
def formulaLocation (κ : Nat → Option (CaseSort S.Base)) : Formula → SequentVertex → Location S
  | .atom i, w => ⟨addressSite w, fun ℓ => if ℓ = .address w then κ i else none⟩
  | .negAtom i, w => ⟨addressSite w, fun ℓ => if ℓ = .address w then κ i else none⟩
  | .tensor a b, w =>
      (formulaLocation κ a (child w .left)).union (formulaLocation κ b (child w .right))
  | .par a b, w =>
      (formulaLocation κ a (child w .left)).union (formulaLocation κ b (child w .right))

/-- **The location of a placement** (B5, B18; ledger S0.sequent). -/
def placedLocation (κ : Nat → Option (CaseSort S.Base)) : Placement → Location S
  | [] => .empty
  | (C, w) :: Θ => (formulaLocation κ C w).union (placedLocation κ Θ)

/-! ## Typing (B3 on rays, stars and constellations) -/

section Typing

variable (S)

/-- **A payload at an R00 position** (B3; ledger S0.universe): plain, with no sorted variable and no
generated constructor (H report ll. 172–173; tfsorts `sorted_ctors`, ll. 118–135). -/
def R00Payload (Γ : SortCtx S) (t : Term signature) : Prop :=
  PlainTerm t ∧ (∀ x, t.HasVar x → Γ x = none) ∧ NoGenCtor t

/-- **A ray typed at `L` under the sort context `Γ`** (B3, B5; ledger S0.universe): a site ray at a
site of `L`, with its payload in `T_τ` at a site of sort `τ` and an R00 payload at an R00 site; or a
pad, an R00 position (`pads_are_r00 = True`, vh l. 186; plan §1.4, A7). -/
def RayTyped (L : Location S) (Γ : SortCtx S) (r : Term signature) : Prop :=
  (∃ (b : Bool) (ℓ : StableSite) (t : Term signature), r = LocalisedStellar.siteRay b ℓ t ∧
      L.sites ℓ ∧ ((∃ τ, L.sortAt ℓ = some τ ∧ InT S Γ τ t) ∨
        (L.sortAt ℓ = none ∧ R00Payload S Γ t))) ∨
    R00Payload S Γ r

/-- **A typed star** (B3; ledger S0.universe): one sort context types all its rays. -/
def StarTyped (L : Location S) (s : RawStar signature) : Prop :=
  ∃ Γ : SortCtx S, ∀ i, RayTyped S L Γ (s.2 i)

/-- **A typed constellation** (B3; ledger S0.universe): every star typed (vh `typed`, ll. 186–209).
-/
def Typed (L : Location S) (Φ : RawConstellation signature) : Prop :=
  ∀ k s, Φ k = some s → StarTyped S L s

end Typing

/-! ## The payloads of typed site rays -/

/-- **The payload of a typed site ray** (support; ledger S0.universe): in `T_τ` at a site of sort
`τ`, an R00 payload at an R00 site. Moved here from `CaseTyped.Grounding` (F1) in the layering
follow-up after D4 (the review of #481, §4), to the owner of `RayTyped`: F3 and most later modules
read typed payloads with it, and F3 does not need F1. -/
theorem payload_of_rayTyped {L : Location S} {Γ : SortCtx S} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (h : RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t)) :
    (∃ τ, L.sortAt ℓ = some τ ∧ InT S Γ τ t) ∨ (L.sortAt ℓ = none ∧ R00Payload S Γ t) := by
  rcases h with ⟨b', ℓ', t', he, -, hsort⟩ | hpad
  · obtain ⟨-, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hsort
  · exact absurd hpad.1 LocalisedStellar.siteRay_not_plain

/-- **The payload of a ray at a case-typed site of sort `τ` is in `T_τ`** (support; ledger
S0.universe), under the context that types its star. Moved here, beside `payload_of_rayTyped`,
from `CaseTyped.InternalCompleteness` in the layering follow-up after D4 (the review of #487): one
definition with `CaseTyped.CopyLawExecutions`' `arrow_payload_inT`, its instance at the arrows'
location, which is gone, its uses taking this with the two hypotheses swapped. -/
theorem inT_of_rayTyped {L : Location S} {Γ : SortCtx S} {c : Bool} {ℓ : StableSite}
    {τ : CaseSort S.Base} {u : Term signature} (hℓ : L.sortAt ℓ = some τ)
    (h : RayTyped S L Γ (LocalisedStellar.siteRay c ℓ u)) : InT S Γ τ u := by
  rcases payload_of_rayTyped h with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
  · rw [hℓ] at hτ'
    cases hτ'
    exact hin
  · rw [hℓ] at hn
    cases hn

/-! ## Rays and stars (B6–B8) -/

section Stars

/-- **The blank star `[]`** (B6; ledger S0.interface): the star with no ray (TFa brief l. 97;
tfsorts `test`, l. 296). -/
def blankStar : RawStar signature := ⟨0, Fin.elim0⟩

/-- **`k` blank stars** (B6, B17; ledger S0.interface). -/
def blanks (k : Nat) : RawConstellation signature :=
  RawConstellation.ofList (List.replicate k blankStar)

/-- **The point `[−ℓ(t)]`** (B8; ledger S0.pres): a value carries `−` (H report l. 152; tfsorts
`point`, ll. 290–291). -/
abbrev point (ℓ : StableSite) (t : Term signature) : RawConstellation signature :=
  LocalisedStellar.oneRay false ℓ t

/-- **The consumer `[+ℓ(g)]`** (B8; ledger S0.pres; tfsorts `test`, l. 295). -/
abbrev consumer (ℓ : StableSite) (g : Term signature) : RawConstellation signature :=
  LocalisedStellar.oneRay true ℓ g

/-- **The consumers `[+ℓ(g)]`, one star for each guard of `G`** (B8, B17; ledger S0.pres; tfsorts
`test`, ll. 294–296). -/
def consumers (ℓ : StableSite) (G : List (Term signature)) : RawConstellation signature :=
  RawConstellation.ofList (G.map fun g => unaryStar (LocalisedStellar.siteRay true ℓ g))

/-- **The consumers of a guard family** at `ℓ` (B8, B17; ledger S0.pres): `[+ℓ(g)]` for each guard,
the shape `G` of Lemma B's tests (TFa record 7230024791 §1). -/
def familyConsumers (ℓ : StableSite) (G : GuardFamily S) : RawConstellation signature :=
  consumers ℓ (G.map Prod.snd)

/-- **No `−` ray at `ℓ`** (support; ledger G0.lemmaB; TFa record 7230024791 §1, as corrected on
30 November 2026 after the review of #474, issuecomment-7288615250): `Φ` has no site ray `−ℓ(t)`,
whatever its payload (R00's `HasSiteRay`, with the sign `false`). Lemma B's normal form is for the
tests at `{o : τ}` with no `−` ray at `o` (`lemmaB`); a test with one is the other branch
(`negativeTestRejection`, in `CaseTyped.Targets`). -/
def NoMinusRayAt (ℓ : StableSite) (Φ : RawConstellation signature) : Prop :=
  ¬ LocalisedStellar.HasSiteRay Φ false ℓ

variable (S)

/-- **The basis `Bas_τ` at `ℓ`** (B8, B16; ledger S0.pres): the closed points `[−ℓ(v)]`, `v ∈ V_τ`
(TFa brief l. 14). -/
def basisPoints (τ : CaseSort S.Base) (ℓ : StableSite) : PreBehaviour signature :=
  fun Φ => ∃ v, IsValue S τ v ∧ Φ = point ℓ v

end Stars

/-! ## Blank stars are typed -/

/-- **The star at `j` of `k` blank stars** (support; ledger S0.interface). Moved here from
`CaseTyped.CoPoints` in the layering follow-up after D4, with `typed_blanks`, whose proof reads it.
-/
theorem blanks_apply (k j : Nat) :
    blanks k j = if j < k then some blankStar else none := by
  show (List.replicate k blankStar)[j]? = _
  exact List.getElem?_replicate

/-- **Blank stars are typed** (support; ledger S0.universe), at every location: they have no ray.
Moved here from `CaseTyped.CoPoints` in the layering follow-up after D4 (the review of #485), to
the owner of `blanks`; the copy `Fixtures.typed_blanks` of `CaseTyped.ErasureCalibration`, which
took the location explicitly and went through a list of stars, is gone, its uses adapted. -/
theorem typed_blanks {L : Location S} (k : Nat) : Typed S L (blanks k) := by
  intro j s hs
  rw [blanks_apply] at hs
  split at hs
  · cases hs
    exact ⟨fun _ => none, fun i => i.elim0⟩
  · cases hs

/-! ## Splits of one constellation (B10) -/

section Splits

/-- **Star `k` holds a `+` ray at `d`** (ledger S0.H3c; B10). -/
def HoldsPlusAt (Φ : RawConstellation signature) (k : Nat) (d : StableSite) : Prop :=
  ∃ p t, Φ.rayRef k p = some (LocalisedStellar.siteRay true d t)

/-- **The guard `g` of star `k` at `d`, at position `p`** (ledger S0.H3c): a `+` ray at `d` with
payload `g`. -/
def GuardAt (Φ : RawConstellation signature) (k : Nat) (d : StableSite) (p : Nat)
    (g : Term signature) : Prop :=
  Φ.rayRef k p = some (LocalisedStellar.siteRay true d g)

/-- **Star `k` is an alternative of `Φ`'s split at `d`** (B10; ledger S0.H3c): `d` is case-typed,
and at least two stars of `Φ`, `k` among them, hold a `+` ray at `d` (H report ll. 154–155; vh
`splits`, ll. 236–248). Splits are taken per side: `Φ` is one side. -/
def IsAlternative (L : Location S) (Φ : RawConstellation signature) (k : Nat) (d : StableSite) :
    Prop :=
  L.IsCaseTyped d ∧ HoldsPlusAt Φ k d ∧ ∃ k', k' ≠ k ∧ HoldsPlusAt Φ k' d

/-- **Position `p` of `s` is a site ray of sign `b` at `ℓ`** (ledger S0.H3c). -/
def SiteRayAt (s : RawStar signature) (p : Fin s.1) (b : Bool) (ℓ : StableSite) : Prop :=
  ∃ t, s.2 p = LocalisedStellar.siteRay b ℓ t

/-- **Position `p` of `s` is a site ray** (ledger S0.H3c), not a pad. -/
def IsSiteRayPos (s : RawStar signature) (p : Fin s.1) : Prop := ∃ b ℓ, SiteRayAt s p b ℓ

/-- **The even split** (B10; ledger S0.H3c): two stars have the same multiset of `(site, sign)` over
their site rays, pads excluded, given as a bijection of their site rays that keeps sign and site
(H report l. 159; vh `splits`, l. 263; plan §1.4, A1 (b)). -/
def EvenProfiles (s s' : RawStar signature) : Prop :=
  ∃ e : IndexBijection {p : Fin s.1 // IsSiteRayPos s p} {p : Fin s'.1 // IsSiteRayPos s' p},
    ∀ q b ℓ, SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' (e.forward q).1 b ℓ

/-- **The splits of one side are well-shaped** (B10, B11(i); ledger S0.H3c): each alternative has
exactly one guard, the guards of a split are pairwise non-unifiable, each star is an alternative of
at most one split, and the alternatives of a split have even profiles (H report ll. 156–159; vh
`splits`, ll. 249–266; plan §1.4, A1 (d), (e)). -/
structure SplitsWellShaped (L : Location S) (Φ : RawConstellation signature) : Prop where
  /-- One `+` ray at `d` in each alternative. -/
  oneGuard : ∀ k d, IsAlternative L Φ k d → ∀ p p' g g', GuardAt Φ k d p g → GuardAt Φ k d p' g' →
    p = p'
  /-- Pairwise non-unifiable guards. -/
  disjoint : ∀ k k' d, IsAlternative L Φ k d → IsAlternative L Φ k' d → k ≠ k' →
    ∀ p p' g g', GuardAt Φ k d p g → GuardAt Φ k' d p' g' → ¬ LocalisedStellar.Unifiable g g'
  /-- One split per star. -/
  oneSplit : ∀ k d d', IsAlternative L Φ k d → IsAlternative L Φ k d' → d = d'
  /-- Even profiles. -/
  even : ∀ k k' d s s', IsAlternative L Φ k d → IsAlternative L Φ k' d → Φ k = some s →
    Φ k' = some s' → EvenProfiles s s'

end Splits

/-! ## Arrows (B19) -/

section Arrows

/-- **An input site of a placement** (B7; ledger S0.sequent): a leaf where members carry `+`, the
consumers' sign (`placedSign`). -/
def InputSite (Θ : Placement) (ℓ : StableSite) : Prop := placedSites Θ ℓ ∧ placedSign Θ ℓ = true

/-- **Position `p` of `s` is a ray at an input site** (ledger S0.sequent), with the input sign `+`.
-/
def InputRayAt (Θ : Placement) (s : RawStar signature) (p : Fin s.1) : Prop :=
  ∃ ℓ t, InputSite Θ ℓ ∧ s.2 p = LocalisedStellar.siteRay true ℓ t

/-- **One input leaf per star** (B19; ledger S0.sequent; H report l. 194). -/
def OneInputPerStar (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  ∀ k s, Φ k = some s → ∃ p, InputRayAt Θ s p ∧ ∀ q, InputRayAt Θ s q → q = p

/-- **Determinacy** (B19; ledger S0.sequent): every case-typed variable of a star occurs in its
input payload (TFa brief l. 74; H report l. 196). -/
def Determinate (L : Location S) (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  ∀ k s, Φ k = some s → ∀ Γ : SortCtx S, (∀ i, RayTyped S L Γ (s.2 i)) →
    ∀ x τ i, Γ x = some τ → (s.2 i).HasVar x →
      ∃ p ℓ t, InputSite Θ ℓ ∧ s.2 p = LocalisedStellar.siteRay true ℓ t ∧ t.HasVar x

/-- **`B` is a branch of `Φ`** (B19; ledger S0.sequent): every star that is no alternative kept, and
exactly one alternative of each split kept (H report l. 193, "every branch (one alternative per
split)"). -/
def IsBranch (L : Location S) (Φ B : RawConstellation signature) : Prop :=
  (∀ k, B k = Φ k ∨ B k = none) ∧
    (∀ k, (¬ ∃ d, IsAlternative L Φ k d) → B k = Φ k) ∧
    (∀ k d, IsAlternative L Φ k d → ∃ k', IsAlternative L Φ k' d ∧ B k' = Φ k') ∧
    (∀ k k' d, IsAlternative L Φ k d → IsAlternative L Φ k' d → B k = Φ k → B k' = Φ k' → k = k')

/-- **An R_c-shaped constellation over the placement `Θ`** (B19; ledger S0.sequent): DT's candidates
(DT report l. 12), R_c-admissibility without determinacy. Typed at the placement's location, with
well-shaped splits, one input leaf per star, splits only at case-typed inputs, and every branch
admissible-shaped in R00's sense (`AdmissibleShaped`), branch by branch (TFa brief l. 76; plan
§1.5, item 13: the brief, not `AdmissibleAt`). Whether `∅` is R_c-shaped depends on `Θ`: not over a
placement with a leaf, as the arrows', and vacuously yes over the empty placement; the targets fix
the arrows' placement and ask a candidate with a star. -/
structure RcShaped (κ : Nat → Option (CaseSort S.Base)) (Θ : Placement)
    (Φ : RawConstellation signature) : Prop where
  /-- Finite support. -/
  support : ∃ N, Φ.SupportBelow N
  /-- Typed at the placement's location. -/
  typed : Typed S (placedLocation κ Θ) Φ
  /-- Its splits are well-shaped. -/
  splits : SplitsWellShaped (placedLocation κ Θ) Φ
  /-- One input leaf per star. -/
  oneInput : OneInputPerStar Θ Φ
  /-- Splits only at case-typed inputs. -/
  splitsAtInputs : ∀ k d, IsAlternative (placedLocation κ Θ) Φ k d → InputSite Θ d
  /-- Every branch is admissible-shaped. -/
  branches : ∀ B, IsBranch (placedLocation κ Θ) Φ B → LocalisedStellar.AdmissibleShaped Θ B

/-- **An R_c-admissible arrow over `Θ`** (B19; ledger S0.sequent): R_c-shaped and determinate (TFa
brief ll. 72–76; H report ll. 191–196, repair R2; B4 synthesis ll. 21–25). -/
structure RcAdmissible (κ : Nat → Option (CaseSort S.Base)) (Θ : Placement)
    (Φ : RawConstellation signature) : Prop extends RcShaped κ Θ Φ where
  /-- Determinate. -/
  determinate : Determinate (placedLocation κ Θ) Θ Φ

variable (S)

/-- **The relation of a single-leaf candidate** at `{i, o}` (DT's `R_f`, its closed-point graph,
DT report ll. 14–15; ledger S0.sequent): `(a, b)` when some star `[+i(π), −o(t), …]` and some closed
sorted substitution send `π` to `a` and `t` to `b`. -/
def ArrowRel (L : Location S) (i o : StableSite) (Φ : RawConstellation signature)
    (a b : Term signature) : Prop :=
  ∃ k s Γ, Φ k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    ∃ p q π t, s.2 p = LocalisedStellar.siteRay true i π ∧
      s.2 q = LocalisedStellar.siteRay false o t ∧
      ∃ σ, ClosedSorted S Γ σ ∧ Term.subst σ π = a ∧ Term.subst σ t = b

/-- **Exhaustive at the input `i` of sort `τ`** (B19; ledger S0.sequent; H report l. 60, "every
ground point meets exactly one alternative", and ll. 474–475): every closed value of `τ` is an
instance of some star's guard at `i`. -/
def ExhaustiveAt (L : Location S) (i : StableSite) (τ : CaseSort S.Base)
    (Φ : RawConstellation signature) : Prop :=
  ∀ a, IsValue S τ a → ∃ k s Γ p π, Φ k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    s.2 p = LocalisedStellar.siteRay true i π ∧ InstanceSet S Γ π a

end Arrows

end TranscendentalSyntax.MLL.CaseTyped
