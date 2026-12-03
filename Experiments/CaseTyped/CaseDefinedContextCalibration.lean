import Experiments.CaseTyped.CaseArrowContextProofs
import Experiments.CaseTyped.CaseDefinedContextProofs
import Experiments.CaseTyped.ContextualCongruenceProofs
import Experiments.CaseTyped.CoproductEtaProofs
import Experiments.CaseTyped.HubChains
import Experiments.CaseTyped.Realisation

/-!
# R_c⁺: the contexts whose fixed arrows are case-defined, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two fixtures of
`CaseTyped.CaseDefinedContexts`, after the review of #550 (review 6175160045), item 5: "demonstrate
with the constant/split example". **Both are proved as stated.** Nothing imports this module. Every
declaration is in the namespace `CaseDefinedContexts`.

**What it proves.** At every typing with an atom `a` of sort `2` and an atom `t` of a generated
type `T`, for every closed value `v` of `T`, on #546's constant `x ↦ v` and its split:
- `fixtureConstantSplitRestricted_holds`: no restricted context separates them, every context of
  #550's grammar that does has a fixed arrow that is not case-defined, and under `HMGU` some
  context of #550's grammar does. The first is (b) (`restrictedEquivC_holds`) at the two arrows,
  case-defined and `≃_c` (#546's `constantSplitApart_holds`, clause 1); the third is #546's
  separation (`constantSplitApart_holds`, clause 3) through #550's adequacy, clause 2.
- `fixtureFreshSeparator_holds`: a separating context of one former, `compLeft` with
  `freshPair = [+i(x), −o(y)] : 2 → 2` in front of the hole. `freshPair` is a per-star arrow,
  R_c-shaped (one star, `rcShaped_of_no_overlap`), a member (it relates every value of `2` to
  every value, so it is exhaustive: IC6 on R_c-shaped arrows), and not determinate (its output
  variable `y` does not occur in its input `x`): of `CaseArrow`'s clauses, determinacy alone fails.
  Every selected composite of `freshPair` then the constant has one star, so is R_c-shaped with a
  star; every selected composite of `freshPair` then the split has two stars that relate one input,
  the keys `(0, 0)` and `(0, 1)` of #534's keyed join (`keyedJoin_of_selected`), so its splits are
  ill-shaped (`not_splitsWellShaped_of_starRelates`); and an R_c-shaped arrow with a star is `≃_c`
  to no ill-split constellation (`not_equivC_of_rcShaped_of_not_splitsWellShaped`). Under `HMGU`
  both composites exist (`exists_selected_perStar`).

**Source contract.** The fixtures are `CaseTyped.CaseDefinedContexts`'; the review of #550
(review 6175160045), item 5, and the brief of this step (porter C6, wave 6 of #58's C3
programme), item 3: "#546's constantSplitApart separates them by a context whose fixed arrow is
not case-defined. Say which fixed arrow it uses, and why it is not case-defined: which clause of
CaseArrow fails. State in Lean, if it is short, that no restricted context separates them." The
library facts used: #546's `CoproductEta.constantSplitApart_holds` (`CaseTyped.CoproductEtaProofs`,
l. 889); #550's `CaseArrowContexts.copairContextAdequacy_holds`
(`CaseTyped.CaseArrowContextProofs`, l. 522); `restrictedEquivC_holds`
(`CaseTyped.CaseDefinedContextProofs`); `keyedJoin_of_selected`, `exists_selected_perStar`,
`perStarArrow_groundSplit`, `starRelates_groundSplit_iff`, `rayTyped_patternStar`,
`rcShaped_of_no_overlap`, `not_splitsWellShaped_of_starRelates`,
`not_equivC_of_rcShaped_of_not_splitsWellShaped`, `exists_starRelates_of_occurs` and
`arrowRel_iff_exists_starRelates` (`CaseTyped.ContextualCongruenceProofs`, ll. 754, 1084, 1758,
1773, 1232, 853, 833, 1676, 698 and 651); `groundSplit_eq_some` and `occurs_groundSplit`
(`CaseTyped.Realisation`, ll. 178 and 184); `twoRayStar_isSome` (`CaseTyped.HubChains`, l. 1232);
`arrowSequent_iff_exhaustiveAt` (`CaseTyped.DeterminacyCriterion`, l. 182);
`exhaustiveAt_iff_arrowRel` (`CaseTyped.ArrowRelations`, l. 1225); `inputSite_arrow_iff`
(`CaseTyped.ArrowPlacement`, l. 191); `hasVar_siteRay` and `ground_of_isValue`
(`CaseTyped.Grounding`, ll. 925 and 561).

**What is not claimed.**
- That `fixtureFreshSeparator`'s context is #546's: #546's separation goes through #537's closed
  endpoints (`hittingSeparationClosedEndpoints_holds`), a two-sided context whose window is chosen
  classically. By hand, for this pair the window's pattern of sort `2` is hit twice by the split
  only, so it has both values of `2` for instances and is a variable of sort `2`, and its fixed
  arrow in front, `[+i(c), −o(y)]` with `c` a closed value of `2`, is not determinate either (and
  not exhaustive). That is a hand reading of a classical choice, not a statement here.
- That the restricted grammar is B1.5's class of external tests, or that B1.5 needs the
  excluded ones: the fixtures are about #550's grammar and the relations `≃_c`,
  `RestrictedContextEquiv` and `CopairContextEquiv`.
- A category, an identity type, univalence, a context with several holes, or anything at N.

**Choices made here.**
- *`freshPair`'s typing context* gives every variable the sort `2` (`fun _ => some Fixtures.two`),
  so a closed sorted substitution is a value of `2` at every variable; the one that sends `x` and
  `y` to two values reads the variable `0` and sends every other variable to the second.
- *The constant's one star* is read off `twoRayStar_isSome`, and the constant's and the split's
  case-definedness off #546's `constantSplitApart_holds`, clause 1, rather than restated.

**Choice.** After a probe (`#print axioms`), five of the ten theorems here use
`Classical.choice`: the two fixtures' theorems, `freshPair_const_rcShaped` and
`freshPair_split_not_splitsWellShaped`, which read selected composites and the pole's verdicts,
and `freshPair_arrowSequent`, through IC6 (`arrowSequent_iff_exhaustiveAt`). The other five,
`perStarArrow_freshPair`, `occurs_freshPair`, `starRelates_freshPair`, `freshPair_rcShaped` and
`not_determinate_freshPair`, depend on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Calibration, proved: the two fixtures' `_holds` theorems, with
their statements' items and given ids; `perStarArrow_freshPair`, `occurs_freshPair`,
`starRelates_freshPair`, `freshPair_rcShaped`, `freshPair_arrowSequent` and
`not_determinate_freshPair` (G1.comp, given S0.*); `freshPair_const_rcShaped` and
`freshPair_split_not_splitsWellShaped` (G1.comp, given S0.* and S1.wire).

**Imports.** `CaseTyped.CaseDefinedContextProofs`, for (b); `CaseTyped.CaseArrowContextProofs`, for
#550's adequacy; `CaseTyped.CoproductEtaProofs`, for #546's `constantSplitApart_holds`;
`CaseTyped.ContextualCongruenceProofs`, for the keyed join, the per-star arrows' lemmas and the
pole's verdicts on ill-split arrows; `CaseTyped.Realisation`, for the ground split's stars; and
`CaseTyped.HubChains`, for `twoRayStar_isSome`. Neither `CaseTyped.ConstantArrowsAt` nor
`CaseTyped.ArrowQuotientNoInitial`, and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseDefinedContexts

/-! ## No restricted context separates the constant from its split -/

/-- **The constant and its split, proved** (calibration; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; the fixture `fixtureConstantSplitRestricted`):
1. the two arrows are case-defined and `≃_c` (#546's `constantSplitApart_holds`, clause 1), so
   (b) (`restrictedEquivC_holds`) makes every result of a restricted context on the one `≃_c` to
   every result of it on the other;
2. so a context whose results on the two are not `≃_c` is not restricted;
3. under `HMGU` they are not `PairingContextEquiv` (`constantSplitApart_holds`, clause 3), which
   `CopairContextEquiv` would give (#550's `copairContextAdequacy_holds`, clause 2). -/
theorem fixtureConstantSplitRestricted_holds : fixtureConstantSplitRestricted := by
  intro κ a t T v ha ht hv
  obtain ⟨⟨hc, hs, heq⟩, -, hsep⟩ := CoproductEta.constantSplitApart_holds κ a t T v ha ht hv
  have hR : RestrictedContextEquiv κ a t (CoproductContexts.constArrow v)
      (groundSplit (genValues Fixtures.two) fun _ => v) :=
    fun a' b' C hC E E' hE hE' =>
      restrictedEquivC_holds κ a t _ T ha ht _ _ hc hs heq a' b' C hC E E' hE hE'
  refine ⟨hR, fun a' b' C E E' hE hE' hne hC => hne (hR a' b' C hC E E' hE hE'),
    fun hMGU hCE => (hsep hMGU).2 ?_⟩
  exact (CaseArrowContexts.copairContextAdequacy_holds κ a t _ T ha ht _ _
    (perStarArrow_of_rcShaped ha hc.1.toRcShaped)
    (perStarArrow_of_rcShaped ha hs.1.toRcShaped)).2.1 hCE

/-! ## The fresh separator: `[+i(x), −o(y)] : 2 → 2` in front -/

section Fresh

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a t : Nat}
  {T : CaseSort genSignature.Base} {v : Term signature}

/-- **`freshPair` is a per-star arrow `2 → 2`** (calibration; ledger G1.comp, given S0.*): the
ground split of one guard, typed under the context that gives every variable the sort `2`
(`perStarArrow_groundSplit`). -/
theorem perStarArrow_freshPair (ha : κ a = some Fixtures.two) : PerStarArrow κ a a freshPair :=
  perStarArrow_groundSplit ha ha fun c hc => by
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨fun _ => some Fixtures.two, .var ⟨rfl, sortInhabited_gen _⟩,
      .var ⟨rfl, sortInhabited_gen _⟩⟩

/-- **`freshPair` has one star, at `0`** (calibration; ledger G1.comp, given S0.*):
`occurs_groundSplit`, its domain having one element. No choice. -/
theorem occurs_freshPair {k : Nat} (h : Occurs freshPair k) : k = 0 :=
  Nat.lt_one_iff.mp (occurs_groundSplit.mp h)

/-- **`freshPair`'s star relates every value of `2` to every value of `2`** (calibration; ledger
G1.comp, given S0.*): the closed sorted substitution that sends `x` to the first and every other
variable to the second (`starRelates_groundSplit_iff`). -/
theorem starRelates_freshPair (ha : κ a = some Fixtures.two) {x y : Term signature}
    (hx : IsValue genSignature Fixtures.two x) (hy : IsValue genSignature Fixtures.two y) :
    StarRelates κ a a freshPair 0 x y := by
  refine (starRelates_groundSplit_iff (dom := [X]) (u := fun _ => Fixtures.varY) (k := 0) ha ha
    rfl (Γ := fun _ => some Fixtures.two) (.var ⟨rfl, sortInhabited_gen _⟩)
    (.var ⟨rfl, sortInhabited_gen _⟩) x y).mpr
    ⟨fun n => if n = 0 then x else y, fun n τ hn => ?_, rfl, rfl⟩
  obtain rfl : Fixtures.two = τ := Option.some.inj hn
  show IsValue genSignature Fixtures.two (if n = 0 then x else y)
  by_cases h : n = 0
  · rw [ite_eq_left h]
    exact hx
  · rw [ite_eq_right h]
    exact hy

/-- **`freshPair` is R_c-shaped** (calibration; ledger G1.comp, given S0.*): a per-star arrow
with one star (`rcShaped_of_no_overlap`). -/
theorem freshPair_rcShaped (ha : κ a = some Fixtures.two) :
    RcShaped κ (arrowPlacement a a) freshPair :=
  rcShaped_of_no_overlap ha ha (perStarArrow_freshPair ha)
    ⟨0, occurs_groundSplit.mpr Nat.zero_lt_one⟩ fun _ _ _ _ _ hne h₁ h₂ =>
      hne ((occurs_freshPair h₁.occurs).trans (occurs_freshPair h₂.occurs).symm)

/-- **`freshPair` is a member of `⊢ 2^⊥, 2`** (calibration; ledger G1.comp, given S0.*): it
relates every value of `2` to itself (`starRelates_freshPair`), so it is exhaustive, and an
R_c-shaped exhaustive arrow is a member (IC6 on R_c-shaped arrows,
`arrowSequent_iff_exhaustiveAt`). -/
theorem freshPair_arrowSequent (ha : κ a = some Fixtures.two) : arrowSequent κ a a freshPair := by
  have hrc := freshPair_rcShaped (κ := κ) ha
  exact (arrowSequent_iff_exhaustiveAt ha ha hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha ha hrc)).mpr fun x hx =>
      ⟨x, (arrowRel_iff_exists_starRelates (perStarArrow_freshPair ha).shape).mpr
        ⟨0, starRelates_freshPair ha hx hx⟩⟩)

/-- **`freshPair` is not determinate** (calibration; ledger G1.comp, given S0.*): under the
context that types its star, its output variable `y` is sorted and occurs in the output ray,
and the only input ray's payload is `x`, in which `y` does not occur. So of `CaseArrow`'s
clauses it fails `RcAdmissible`'s determinacy. No choice. -/
theorem not_determinate_freshPair (ha : κ a = some Fixtures.two) :
    ¬ Determinate (arrowLocation κ a a) (arrowPlacement a a) freshPair := by
  intro hdet
  obtain ⟨p, ℓ, t', hℓ, hp, ht'⟩ := hdet 0 (groundStar X Fixtures.varY)
    (groundSplit_eq_some.mpr ⟨X, rfl, rfl⟩) (fun _ => some Fixtures.two)
    (rayTyped_patternStar ha ha (.var ⟨rfl, sortInhabited_gen _⟩)
      (.var ⟨rfl, sortInhabited_gen _⟩)) 1 Fixtures.two ⟨1, Nat.one_lt_two⟩ rfl
    (hasVar_siteRay (show (Term.var 1 : Term signature).HasVar 1 from rfl))
  obtain rfl := inputSite_arrow_iff.mp hℓ
  match p, hp with
  | ⟨0, _⟩, hp =>
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hp
      exact absurd (show (0 : Nat) = 1 from ht') (by decide)
  | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)

/-- **Every selected composite of `freshPair` then the constant is R_c-shaped, with a star**
(calibration; ledger G1.comp, given S0.* and S1.wire): it is a per-star arrow and the keyed join
of the two (`keyedJoin_of_selected`); each factor has one star (`occurs_freshPair`,
`twoRayStar_isSome`), so every star of the composite has the key `(0, 0)` and, keys being
injective, there is one; it exists, `freshPair` relating the input of a pair of the constant's
star to itself. One star: R_c-shaped (`rcShaped_of_no_overlap`). -/
theorem freshPair_const_rcShaped (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a freshPair (CoproductContexts.constArrow v) E) :
    RcShaped κ (arrowPlacement a t) E ∧ ∃ k, Occurs E k := by
  have hp := perStarArrow_freshPair (κ := κ) ha
  have hcc := (CoproductEta.constantSplitApart_holds κ a t T v ha ht hv).1.1
  have hc := perStarArrow_of_rcShaped ha hcc.1.toRcShaped
  obtain ⟨hEp, key, hrel, hinj, honto⟩ := keyedJoin_of_selected ha ha ht hp hc hE
  obtain ⟨j, hj⟩ := exists_occurs_of_rcShaped hcc.1.toRcShaped
  obtain ⟨y, z, hyz⟩ := exists_starRelates_of_occurs hc hj
  have hy := (hyz.isValue ha ht hc.shape).1
  obtain ⟨o, ho, -⟩ := honto 0 j y y z (starRelates_freshPair ha hy hy) hyz
  have hkey : ∀ o', Occurs E o' → key o' = (0, 0) := by
    intro o' ho'
    obtain ⟨x', z', hr⟩ := exists_starRelates_of_occurs hEp ho'
    obtain ⟨y', h₁, h₂⟩ := (hrel o' ho' x' z').mp hr
    exact Prod.ext (occurs_freshPair h₁.occurs) (twoRayStar_isSome h₂.occurs)
  exact ⟨rcShaped_of_no_overlap ha ht hEp ⟨o, ho⟩ fun k₁ k₂ _ _ _ hne h₁ h₂ =>
    hne (hinj k₁ k₂ h₁.occurs h₂.occurs ((hkey k₁ h₁.occurs).trans (hkey k₂ h₂.occurs).symm)),
    o, ho⟩

/-- **Every selected composite of `freshPair` then the split is ill-split** (calibration; ledger
G1.comp, given S0.* and S1.wire): the split's star `0` relates `inl ⋆` to `v` and its star `1`
relates `inr ⋆` to `v` (`starRelates_groundSplit_iff`), and `freshPair` relates `inl ⋆` to both;
so the keyed join (`keyedJoin_of_selected`) has a star with the key `(0, 0)` and one with the key
`(0, 1)`, distinct, both relating `inl ⋆` to `v`; two stars that relate one input break the
splits' disjointness (`not_splitsWellShaped_of_starRelates`). -/
theorem freshPair_split_not_splitsWellShaped (ha : κ a = some Fixtures.two) (ht : κ t = some T)
    (hv : IsValue genSignature T v) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a freshPair (groundSplit (genValues Fixtures.two) fun _ => v)
      E) :
    ¬ SplitsWellShaped (arrowLocation κ a t) E := by
  have hp := perStarArrow_freshPair (κ := κ) ha
  have hsc := (CoproductEta.constantSplitApart_holds κ a t T v ha ht hv).1.2.1
  have hs := perStarArrow_of_rcShaped ha hsc.1.toRcShaped
  obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected ha ha ht hp hs hE
  have hQ : InT genSignature (fun _ => none) T v := isValue_iff_inT_none.mp hv
  have star : ∀ {k : Nat} {c : Term signature}, (genValues Fixtures.two)[k]? = some c →
      IsValue genSignature Fixtures.two c →
      StarRelates κ a t (groundSplit (genValues Fixtures.two) fun _ => v) k c v :=
    fun hk hcv => (starRelates_groundSplit_iff ha ht hk (isValue_iff_inT_none.mp hcv) hQ _ _).mpr
      ⟨fun y => .var y, (fun _ _ h => by cases h),
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hcv) _,
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) _⟩
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have s₀ := star (k := 0) rfl hl
  have s₁ := star (k := 1) rfl hr
  have p₀ := starRelates_freshPair (κ := κ) ha hl hl
  have p₁ := starRelates_freshPair (κ := κ) ha hl hr
  obtain ⟨o₀, ho₀, hk₀⟩ := honto 0 0 _ _ _ p₀ s₀
  obtain ⟨o₁, ho₁, hk₁⟩ := honto 0 1 _ _ _ p₁ s₁
  have hne : o₀ ≠ o₁ := fun e => by
    rw [e, hk₁] at hk₀
    exact absurd (Prod.mk.inj hk₀).2 (by decide)
  have r₀ : StarRelates κ a t E o₀ (inlTerm unitTerm) v :=
    (hrel o₀ ho₀ _ _).mpr ⟨inlTerm unitTerm, by rw [hk₀]; exact p₀, by rw [hk₀]; exact s₀⟩
  have r₁ : StarRelates κ a t E o₁ (inlTerm unitTerm) v :=
    (hrel o₁ ho₁ _ _).mpr ⟨inrTerm unitTerm, by rw [hk₁]; exact p₁, by rw [hk₁]; exact s₁⟩
  exact not_splitsWellShaped_of_starRelates ha hEp hne r₀ r₁

end Fresh

/-- **The fresh separator, proved** (calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU;
the fixture `fixtureFreshSeparator`):
1. `freshPair` is a per-star arrow, R_c-shaped and a member, and not determinate
   (`perStarArrow_freshPair`, `freshPair_rcShaped`, `freshPair_arrowSequent`,
   `not_determinate_freshPair`), so not case-defined;
2. the context `compLeft` with `freshPair` in front of the hole is not restricted, its fixed arrow
   not being case-defined; its results on the constant are R_c-shaped with a star
   (`freshPair_const_rcShaped`) and its results on the split ill-split
   (`freshPair_split_not_splitsWellShaped`), and no two such are `≃_c`
   (`not_equivC_of_rcShaped_of_not_splitsWellShaped`);
3. under `HMGU` both results exist (`exists_selected_perStar`). -/
theorem fixtureFreshSeparator_holds : fixtureFreshSeparator := by
  intro κ a t T v ha ht hv
  have hnd := not_determinate_freshPair (κ := κ) ha
  refine ⟨⟨perStarArrow_freshPair ha, freshPair_rcShaped ha, freshPair_arrowSequent ha, hnd,
    fun h => hnd h.1.determinate⟩, fun hp => ⟨fun h => hnd h.1.1.determinate, ?_, ?_⟩⟩
  · rintro E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
    have e₁ : E₁ = CoproductContexts.constArrow v := h₁
    have e₁' : E₁' = groundSplit (genValues Fixtures.two) fun _ => v := h₁'
    subst e₁ e₁'
    obtain ⟨hrc, hne⟩ := freshPair_const_rcShaped ha ht hv hE
    exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha ht hrc hne
      (freshPair_split_not_splitsWellShaped ha ht hv hE')
  · intro hMGU
    have hcc := (CoproductEta.constantSplitApart_holds κ a t T v ha ht hv).1
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha ha ht hp
      (perStarArrow_of_rcShaped ha hcc.1.1.toRcShaped)
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha ha ht hp
      (perStarArrow_of_rcShaped ha hcc.2.1.1.toRcShaped)
    exact ⟨E, E', ⟨_, rfl, hE⟩, ⟨_, rfl, hE'⟩⟩

end CaseDefinedContexts

end TranscendentalSyntax.MLL.CaseTyped
