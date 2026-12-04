import Experiments.CaseTyped.ArrowPlacement

/-!
# E-rec: private case-typed internal sites, the location `{i : A, o : B; K}`, and a composite's

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module opens the
recursion extension E-rec, P4 of the R_c⁺ Lean plan (issuecomment-7284732686, the row E-rec,
l. 136: "Private case-typed internal sites"), statement first, as agent FS's specification lays it
out (#58 record 7411227784; FS's spec, §9.4, `evidence/recursion-FS/spec.md` on the evidence
branch at 63c0243b): the internal sites, the location they extend, and where a composite puts
them. The extension is the scope `recursion` (`Experiments/CaseTyped/Recursion/`): it imports the
base, the naturals and the shared input equality, and no module of those imports it.

**What it defines.**
- *Internal sites* (`InternalSites`): a list of stable sites, each with its case sort, the `K` of
  RE's location `{i : A, o : B; K}`; `IsInternal K ℓ`, "`ℓ` is a site of `K`".
- *Their location* (`internalLocation`), and *E-rec's location* `recLocation κ a b K`, the arrows'
  location `{i : A, o : B}` (`arrowLocation`) extended by the internal sites, case-typed.
- *Two apartness conditions.* `OffInterface K`: no site of `K` is the input `(0, [])` or the output
  `(1, [])`, so the sites are private, as RE's location presupposes; `B_rec` asks it of every
  member (`BRec`, `CaseTyped.Recursion.Class`). `InternalApart K`, FS's condition (spec §9.4 and
  D8): the sites are distinct and off the roots `0` to `3`, the arrows' and the cut's; asked of the
  relocated internal sites of a composite's factors (`RecCompositeRelocations`), not of a member,
  since a composite's own internal sites include the cut sites `(2, [])` and `(3, [])`.
- *A composite's internal sites* (FS's D8 and D9): the factors' internal sites, relocated
  (`InternalSites.relocate`), and the two cut sites, of the cut type (`compositeSites`); the
  relocations of a composite that keep the factors' internal sites apart and off the roots `0` to
  `3` (`RecCompositeRelocations`).

**What it proves** (support, the internal-site sanity facts of FS's §9.3): `recLocation` keeps the
arrows' location's sites and sorts (`recLocation_extends_arrow`) and the internal sites' own
(`recLocation_extends_internal`), when the internal sites are off the interface. These are the
hypothesis of `Typed.mono` (`CaseTyped.InternalCompleteness`), so typing at either smaller location
carries over to `recLocation`; with `lookup_eq_none_of_not_isInternal` and
`arrowLocation_sortAt_of_ne`, on which they rest.

**Source contract.**
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761), l. 5: "Location: L = (i : A,
  o : B; K), where K is a finite set of internal case-typed sites"; l. 6: "Tests: typed and located
  at {i, o} (the interface convention)"; l. 206: the cut-union "lies in B_rec with internal sites
  K_f ⊔ K_g ⊔ {c, d}".
- VR's record (issuecomment-7240128805), l. 10: "single-leaf locations {i : A, o : B; K}, where K is
  a set of private, case-typed internal sites"; RJ's record (issuecomment-7239353499), l. 11:
  "members may have private internal sites, which tests never use".
- The plan, l. 136 (E-rec's supplied items) and §1.8 of FS's spec, item 1: internal sites are
  case-typed, as RE, VR and the plan say (RJ's report, l. 3, also allows untyped ones).
- FS's spec §9.4 (`InternalSites`, `recLocation`, `InternalApart`) and §9.7, D8 (".address (n, [])
  with n ≥ 4, InternalApart, and RecCompositeRelocations (CompositeRelocations and the factors'
  internal sites mapped apart, off roots 0–3)"), and D9 (the cut sites of a composite internal).

**What is not claimed.** That internal sites are generated: they are supplied (S4.int). Nothing
about members, verdicts or runs: these are locations.

**Choices made here, where the sources leave them open.**
- *A list, not a set*, as FS's sketch (`abbrev InternalSites S := List (StableSite × CaseSort
  S.Base)`). A site's sort in the location is its first entry's (`List.lookup`); the predicates of
  the regime read `IsInternal K`, the sites themselves.
- *Private means off the interface* (`OffInterface`). FS's `InternalApart` asks the sites to be off
  the roots `0` to `3` and distinct; a composite's internal sites contain the cut sites `(2, [])`
  and `(3, [])` (FS's D9), so a composite is never `InternalApart`. So `B_rec` asks only what RE's
  location presupposes, the sites off `i` and `o`, and `InternalApart` is asked where FS's D8 needs
  it: of the factors' relocated sites, which the composite's cut must not meet, and of the members'
  sites in the calibrations' statements.
- *Relocated internal sites keep their sorts* (`InternalSites.relocate`): a relocation moves sites,
  not sorts, as `SiteRelocation.relocate` moves a ray's site and keeps its payload.

**Choice.** No `Classical.choice` (the axiom probe): every definition and lemma here is choice-free.
`InternalSites.relocate` reads the relocation's map of sites only, not `SiteRelocation.relocate`,
which renames colours by choice.

**Ledger** (plan §4). Scope: recursion. Supplied here: S4.int, `InternalSites`, `IsInternal`,
`internalLocation`, `recLocation`, `OffInterface` and `InternalApart` (RE report l. 5; VR record
l. 10; RJ record l. 11; the plan, l. 136; FS's spec §9.4, D8). Support: S4.comp,
`InternalSites.relocate`, `compositeSites` and `RecCompositeRelocations` (RE report l. 206; FS's
spec D8, D9). Support, proved: `lookup_eq_none_of_not_isInternal`, `arrowLocation_sortAt_of_ne`,
`recLocation_extends_arrow` and `recLocation_extends_internal` (S4.int). Generated here: nothing.

**Imports.** `CaseTyped.ArrowPlacement`, the base's lemmas on the arrows' placement, for
`arrowLocation_sites`; through it `CaseTyped.Targets` (`rootSite`, `CompositeRelocations`),
`CaseTyped.Behaviours` (`arrowLocation`) and `CaseTyped.Constellations` (`Location`,
`Location.union`). No calibration module, and no module that proves a target.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar

variable {S : SortSignature}

/-! ## Internal sites and E-rec's location -/

/-- **Private case-typed internal sites** (S4.int; supplied; ledger S4.int; RE report l. 5, "K is a
finite set of internal case-typed sites"; VR record 7240128805, l. 10; the plan, l. 136; FS's spec
§9.4): a finite list of stable sites, each with its case sort. No choice. -/
abbrev InternalSites (S : SortSignature) : Type := List (StableSite × CaseSort S.Base)

/-- **`ℓ` is an internal site of `K`** (S4.int; supplied; ledger S4.int): `K` lists it, with some
sort. No choice. -/
def IsInternal (K : InternalSites S) (ℓ : StableSite) : Prop := ∃ τ, (ℓ, τ) ∈ K

/-- **The location of the internal sites** (S4.int; supplied; ledger S4.int; RE report l. 5): the
sites of `K`, each case-typed by its first entry in `K`. No choice. -/
def internalLocation (K : InternalSites S) : Location S where
  sites := IsInternal K
  sortAt := fun ℓ => List.lookup ℓ K

/-- **E-rec's location `{i : A, o : B; K}`** (S4.int; supplied; ledger S4.int; RE report l. 5; VR
record l. 10; FS's spec §9.4): the arrows' location `{i : A, o : B}` at the typing `κ`
(`arrowLocation`, the input at `(0, [])`, the output at `(1, [])`), extended by the internal sites
of `K`, case-typed. The arrows' sorts come first (`Location.union`). No choice. -/
def recLocation (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S) :
    Location S :=
  (arrowLocation κ a b).union (internalLocation K)

/-- **The internal sites are private: off the interface** (S4.int; supplied; ledger S4.int; RE
report l. 5, "internal case-typed sites", and l. 6, tests "located at {i, o}"; RJ record
7239353499, l. 11, "private internal sites, which tests never use"): no site of `K` is the input
`(0, [])` or the output `(1, [])`. `B_rec` asks it of every member. No choice. -/
def OffInterface (K : InternalSites S) : Prop :=
  ∀ ℓ, IsInternal K ℓ → ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1

/-- **The internal sites are distinct and off the roots `0` to `3`** (S4.int; supplied; ledger
S4.int; FS's spec §9.4, "The internal sites are distinct and off the roots 0–3 (the arrows' and the
cut's)", and D8): asked of the relocated internal sites of a composite's factors
(`RecCompositeRelocations`), which the cut at `(2, [])` and `(3, [])` must not meet, and of the
members' sites in the calibrations' statements. A composite's own internal sites include the cut
sites, so they are not apart in this sense. No choice. -/
def InternalApart (K : InternalSites S) : Prop :=
  (K.map Prod.fst).Nodup ∧ ∀ ℓ, IsInternal K ℓ → ∀ n, n < 4 → ℓ ≠ rootSite n

/-! ## The internal sites of a composite -/

/-- **Internal sites, relocated** (support; ledger S4.comp; FS's spec D8): each site moved by the
relocation's map, its sort kept. No choice: only `ρ.map` is read. -/
def InternalSites.relocate (ρ : SiteRelocation) (K : InternalSites S) : InternalSites S :=
  K.map fun p => (ρ.map p.1, p.2)

/-- **A composite's internal sites** (support; ledger S4.comp; RE report l. 206, "with internal
sites K_f ⊔ K_g ⊔ {c, d}"; FS's spec D9, "its cut sites internal"): the first factor's internal
sites relocated by `ρ₀`, the second's by `ρ₁`, and the cut sites `(2, [])` and `(3, [])`, both of
the cut type `C`. No choice. -/
def compositeSites (ρ₀ ρ₁ : SiteRelocation) (K₀ K₁ : InternalSites S) (C : CaseSort S.Base) :
    InternalSites S :=
  InternalSites.relocate ρ₀ K₀ ++ InternalSites.relocate ρ₁ K₁ ++
    [(rootSite 2, C), (rootSite 3, C)]

/-- **The relocations of a composite of factors with internal sites** (support; ledger S4.comp;
FS's spec D8: "CompositeRelocations and the factors' internal sites mapped apart, off roots 0–3.
SiteRelocation is injective, but CompositeRelocations leaves non-root sites free, so a factor's k
could land on rootSite 1 without this"): the base's relocations of a composite
(`CompositeRelocations`), such that the factors' relocated internal sites are distinct and off the
roots `0` to `3` (`InternalApart`). No choice. -/
def RecCompositeRelocations (ρ₀ ρ₁ : SiteRelocation) (K₀ K₁ : InternalSites S) : Prop :=
  CompositeRelocations ρ₀ ρ₁ ∧
    InternalApart (InternalSites.relocate ρ₀ K₀ ++ InternalSites.relocate ρ₁ K₁)

/-! ## Sanity facts: `recLocation` keeps the smaller locations' sites and sorts -/

/-- **A site that is not internal has no sort in `K`** (support; ledger S4.int). No choice. -/
theorem lookup_eq_none_of_not_isInternal :
    ∀ {K : InternalSites S} {ℓ : StableSite}, ¬ IsInternal K ℓ → List.lookup ℓ K = none
  | [], _, _ => rfl
  | (ℓ', τ) :: K, ℓ, h => by
    have hne : ℓ ≠ ℓ' := fun e => h ⟨τ, e ▸ List.mem_cons_self⟩
    have hK : ¬ IsInternal K ℓ := fun ⟨τ', hτ'⟩ => h ⟨τ', List.mem_cons_of_mem _ hτ'⟩
    simp only [List.lookup, beq_eq_false_iff_ne.mpr hne]
    exact lookup_eq_none_of_not_isInternal hK

/-- **The arrows' location gives no sort off its two roots** (support; ledger S4.int). No choice. -/
theorem arrowLocation_sortAt_of_ne {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {ℓ : StableSite} (h₀ : ℓ ≠ rootSite 0) (h₁ : ℓ ≠ rootSite 1) :
    (arrowLocation κ a b).sortAt ℓ = none := by
  simp only [rootSite] at h₀ h₁
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, h₀, h₁]

/-- **`recLocation` keeps the arrows' sites and sorts** (support; ledger S4.int; FS's spec §9.3,
"typing at a smaller location carries over to recLocation"), when the internal sites are off the
interface: the hypothesis of `Typed.mono`, so a constellation typed at `{i : A, o : B}` is typed at
`{i : A, o : B; K}`. No choice. -/
theorem recLocation_extends_arrow {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {K : InternalSites S} (hK : OffInterface K) :
    ∀ ℓ, (arrowLocation κ a b).sites ℓ →
      (recLocation κ a b K).sites ℓ ∧
        (recLocation κ a b K).sortAt ℓ = (arrowLocation κ a b).sortAt ℓ := by
  intro ℓ hℓ
  refine ⟨.inl hℓ, ?_⟩
  have hnot : ¬ IsInternal K ℓ := fun hi => by
    rcases arrowLocation_sites.mp hℓ with rfl | rfl
    · exact (hK _ hi).1 rfl
    · exact (hK _ hi).2 rfl
  show ((arrowLocation κ a b).sortAt ℓ).or (List.lookup ℓ K) = _
  rw [lookup_eq_none_of_not_isInternal hnot, Option.or_none]

/-- **`recLocation` keeps the internal sites and their sorts** (support; ledger S4.int; FS's spec
§9.3), when they are off the interface: the hypothesis of `Typed.mono`, so a constellation typed at
the internal sites' location is typed at `{i : A, o : B; K}`. No choice. -/
theorem recLocation_extends_internal {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {K : InternalSites S} (hK : OffInterface K) :
    ∀ ℓ, (internalLocation K).sites ℓ →
      (recLocation κ a b K).sites ℓ ∧
        (recLocation κ a b K).sortAt ℓ = (internalLocation K).sortAt ℓ := by
  intro ℓ hℓ
  refine ⟨.inr hℓ, ?_⟩
  show ((arrowLocation κ a b).sortAt ℓ).or (List.lookup ℓ K) = List.lookup ℓ K
  rw [arrowLocation_sortAt_of_ne (hK ℓ hℓ).1 (hK ℓ hℓ).2, Option.none_or]

end TranscendentalSyntax.MLL.CaseTyped.Recursion
