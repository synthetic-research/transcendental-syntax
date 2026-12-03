import Experiments.CaseTyped.CoproductContextProofs

/-!
# R_c⁺: the copairing under the contextual congruence, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the fixture that
`CaseTyped.CoproductContexts` states, (d), at `2 → 1`: the one that the review of #529 proposes in
its item 7, "at B=C=1, h:2→1 the single generic terminal star x↦⋆. The copairing of its two
restrictions has two tagged singleton branches l↦⋆, r↦⋆. They are EquivC by the present eta
theorem, but the generic input rectangle × unit output hits one versus two stars". No module
imports this one but `CaseTyped.CoproductJointContextCalibration`, a calibration module that joins
its fixture with the contexts with pairing.

**What it proves.** Let `h = toUnitArrow`, the arrow `2 → 1`, `E₁` and `E₂` be any selected
composites of `ι₁` and of `ι₂` then `h`, and `F` be any copairing of `E₁` and `E₂`.
- *The operands, star by star* (`perStarArrow_toUnitArrow`, `starRelates_toUnitArrow`,
  `perStarArrow_injArrow_unit`, `starRelates_injArrow_unit`, `perStarArrow_genericPoint`,
  `starRelates_genericPoint`): the arrow `A → 1`, the injections `1 → 2` and the generic point
  `[+i(⋆), −o(x)] : 1 → A` are per-star arrows with one star, at `0`, whose relation is written
  out. `keyedJoin_single`: a keyed join of two such arrows whose stars meet has exactly one star.
  `selectedCompositeExecution_cutAtom`: the atom of a cut is immaterial to its selected
  composites.
- *The restrictions and their copairing* (`restriction_star`, `perStarArrow_restriction`,
  `copair_restrictions_stars`, `caseArrow_copair_restrictions`): `E₁` and `E₂` have one star each,
  `⋆ ↦ ⋆`; `F` has exactly two, `inl ⋆ ↦ ⋆` and `inr ⋆ ↦ ⋆`, and is a case-defined arrow `≃_c` to
  `h`, by #529's η.
- *`fixtureGenericRestrictions_holds`*: `h` and `F` are case-defined, `≃_c`, with one relation;
  the window of the variable of `2` and of `⋆` is hit by one star of `h` and by two of `F`; so
  they have neither the same capped hitting function nor the same guards. No `HMGU`.
- *`fixtureGenericRestrictions_separated_holds`*: with the generic point of `2` in front, every
  selected composite with `h` is a member of `⊢ 1^⊥, 1` with exactly one star, and every selected
  composite with `F` has exactly two stars, both relating `⋆` to `⋆`, and fails every test; this
  is T3's separation at `inl ⋆` and `inr ⋆` (`GuardSeparatedAt`); and under `HMGU`, by T4, `h` and
  `F` are not context-equivalent.
- *`fixtureGenericRestrictions_mediators_holds`*: the composites of each injection with `F` and
  with `h` cover each other, so have the same capped hitting function and are context-equivalent.
  No `HMGU`.
- *`fixtureGenericRestrictions_exist_holds`*: under `HMGU`, every composite named above exists.
- *`copairEtaNotContextual_holds`* and *`copairMediatorNotUnique_holds`*: so, under `HMGU`, η and
  terminal uniqueness, which hold up to `≃_c`, fail for `ContextEquiv` at the arrow `2 → 1`; and
  two case-defined arrows `2 → 1` whose composites with each injection are context-equivalent are
  not context-equivalent.

**Where it stands.** The statement "`F ≃_c h`" uses #529's η (`copairOf_eta`), through the
selected composites being the composites by execution when both factors have a star
(`selectedConservativeNonempty_holds`); terminal uniqueness (`equivC_toUnitArrow`) gives the same.
The statement "not `ContextEquiv`" uses #526's T4 (`contextCharacterisationShaped_holds`), both
arrows being R_c-shaped with a star, one relation and different guards; #526's iff with the
capped hitting function gives the same, the output atom having the sort `1`. The context that
separates them is exhibited twice: written out, with the numbers of stars of its composites, and
as T3's `GuardSeparatedAt`, whose pattern is an anti-unifier of `inl ⋆` and `inr ⋆`. The atom `u`
of sort `1` that the contexts start from may be the output atom: at the bundled category's fixed
typing `arrowTyping 2 1` every statement here holds with `u = 1`. So the class of `F` in #498's
hom-type `CaseHom 2 1` is that of the arrow `2 → 1` (`CaseHom.eq_toUnit`), while the two
representatives are not context-equivalent at that typing, under `HMGU`.

**Source contract.** The review of #529 (6164738061), item 7, quoted above and in
`CaseTyped.CoproductContexts`, whose source contract is this module's. The review of #526
(6164129859), item 4, for T3 and T4: "guardSeparation_core … uses actual keyed joins to get
precisely one occurrence versus overlapping distinct occurrences. At unit input the former is
exhaustive/member, latter fails every test."

**What is not claimed.**
- Anything beyond this instance at `2 → 1`: no universal property, coproduct or terminal object
  up to `ContextEquiv`, no category up to it, and no statement that η or uniqueness fails at
  every sum. (b) and (c), which hold, are `CaseTyped.CoproductContextProofs`'.
- A count of shadow classes, an anchored probe, or any observation but the pole: the numbers
  stated are numbers of stars of a constellation, as #529's fixtures state them.
- That the two arrows differ as constellations only up to this: they are `≃_c`, and the fixture
  shows what `≃_c` does not see.
- Anything about pairing or products, an identity type, or univalence.

**Choices made here.**
- *Stars are given by their relations* (`StarRelates`), and counted by their indices: a composite
  is fixed up to variants only, so its literal stars are not stated.
- *The restrictions are read at a typing of the cut*, `cutTyping 1 2 1`, and carried to the fixed
  typing, where #529's copairing and η are stated, and from there to the fixture's typing.
- *The fixture's lemmas on its operands are stated for any generated type `A`* where they hold
  for one, and kept here: none has a second consumer.
- *Namespace.* Every declaration here is in `CoproductContexts`. Candidates to move, none with a
  second consumer yet: `perStarArrow_toUnitArrow` and `starRelates_toUnitArrow`, beside
  `arrowRel_toUnitArrow` in `CaseTyped.TerminalObject`; `keyedJoin_single` and
  `selectedCompositeExecution_cutAtom`, beside `keyedJoin_of_selected` and
  `SelectedCompositeExecution`.

**Choice.** `Classical.choice` enters through `SelectedCompositeExecution`, #526's toolkit
(`keyedJoin_of_selected`, `contextEquiv_of_pointCover`, T3 and T4), IC6 and D1-b. Its users here:
`selectedCompositeExecution_cutAtom`, `restriction_star`, `perStarArrow_restriction`,
`copair_restrictions_stars`, `caseArrow_copair_restrictions` and the six statement theorems. The
six lemmas on the operands' stars and `keyedJoin_single` use `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved: the six statement
theorems (G1.comp; `fixtureGenericRestrictions_holds` and
`fixtureGenericRestrictions_mediators_holds` given S0.*, S1.syntax and S1.wire, the other four
with L.hMGU too); `restriction_star`, `copair_restrictions_stars` and
`caseArrow_copair_restrictions` (G1.comp, given S0.*, S1.syntax and S1.wire). Support, proved: the
six lemmas on the operands' stars and `perStarArrow_restriction` (S0.sequent); `keyedJoin_single`
and `selectedCompositeExecution_cutAtom` (S0.exec).

**Imports.** `CaseTyped.CoproductContextProofs`, for (c)'s covering (`pointCover_copairBeta`), the
tagged sum (`taggedJoin_of_copairOf`), the transport of typings, `perStarArrow_twoRayStar`,
`cutTyping` and `copairBetaExists_holds`; through it `CaseTyped.CoproductContexts` (the
statements), `CaseTyped.ContextualCongruenceProofs` (#526's toolkit, T3 and T4),
`CaseTyped.Coproducts` (`copairOf_eta`, `copairOf_caseArrow`, `copairOf_perStarArrow`) and
`CaseTyped.TerminalObject`. No module imports this one but the calibration
`CaseTyped.CoproductJointContextCalibration`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductContexts

/-! ## The arrow `A → 1`, the injections `1 → 2` and the generic point, star by star -/

section Stars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b c : Nat}
  {A : CaseSort genSignature.Base}

/-- **The arrow `A → 1` is a per-star arrow, at every typing** (support; ledger S0.sequent): a
one-star arrow of typed patterns (`perStarArrow_twoRayStar`). No choice. -/
theorem perStarArrow_toUnitArrow (ha : κ a = some A) (hb : κ b = some .one) :
    PerStarArrow κ a b toUnitArrow :=
  perStarArrow_twoRayStar ha hb (inT_genericPoint (sortInhabited_gen A)) InTWith.unit

/-- **The relation of the star of the arrow `A → 1`** (support; ledger S0.sequent): it has one
star, at `0`, which relates every closed value of `A` to `⋆`, and nothing else:
`arrowRel_toUnitArrow`, read on the star, at every typing. No choice. -/
theorem starRelates_toUnitArrow (ha : κ a = some A) (hb : κ b = some .one) {k : Nat}
    (x z : Term signature) :
    StarRelates κ a b toUnitArrow k x z ↔
      k = 0 ∧ IsValue genSignature A x ∧ z = unitTerm := by
  have hsh : ArrowShape (rootSite 0) (rootSite 1) toUnitArrow := arrowShape_twoRayStar
  rw [starRelates_typing (κ' := arrowTyping A .one) (a' := 0) (b' := 1) ha hb]
  constructor
  · intro h
    exact ⟨twoRayStar_isSome h.occurs,
      (arrowRel_toUnitArrow x z).mp ((arrowRel_iff_exists_starRelates hsh).mpr ⟨k, h⟩)⟩
  · rintro ⟨rfl, hx, rfl⟩
    obtain ⟨j, hj⟩ := (arrowRel_iff_exists_starRelates hsh).mp
      ((arrowRel_toUnitArrow (A := A) x unitTerm).mpr ⟨hx, rfl⟩)
    obtain rfl : j = 0 := twoRayStar_isSome hj.occurs
    exact hj

/-- **An injection `1 → 2` is a per-star arrow, at every typing** (support; ledger S0.sequent):
`ι₁ = [+i(x), −o(inl x)]` and `ι₂ = [+i(x), −o(inr x)]`, with `x` of sort `1`
(`perStarArrow_twoRayStar`). No choice. -/
theorem perStarArrow_injArrow_unit (c₀ : Bool) (hu : κ u = some .one)
    (ha : κ a = some Fixtures.two) : PerStarArrow κ u a (injArrow c₀) := by
  refine perStarArrow_twoRayStar hu ha (inT_genericPoint (sortInhabited_gen .one)) ?_
  cases c₀
  · exact .inl (inT_genericPoint (sortInhabited_gen .one))
  · exact .inr (inT_genericPoint (sortInhabited_gen .one))

/-- **The relation of the star of an injection `1 → 2`** (support; ledger S0.sequent): one star, at
`0`, which relates `⋆` to `inl ⋆`, or `inr ⋆`, and nothing else (`starRelates_injArrow`, `1` having
the one value `⋆`). No choice. -/
theorem starRelates_injArrow_unit (c₀ : Bool) (hu : κ u = some .one)
    (ha : κ a = some Fixtures.two) {j : Nat} (x y : Term signature) :
    StarRelates κ u a (injArrow c₀) j x y ↔
      j = 0 ∧ x = unitTerm ∧ y = injTerm c₀ unitTerm := by
  have key : StarRelates κ u a (injArrow c₀) j x y ↔
      j = 0 ∧ IsValue genSignature .one x ∧ y = injTerm c₀ x := by
    cases c₀
    · exact (starRelates_typing (κ' := arrowTyping .one (.sum .one .one)) (a' := 0) (b' := 1)
        hu ha j x y).trans (starRelates_injArrow (B := .one) (C := .one) false x y)
    · exact (starRelates_typing (κ' := arrowTyping .one (.sum .one .one)) (a' := 0) (b' := 1)
        hu ha j x y).trans (starRelates_injArrow (B := .one) (C := .one) true x y)
  rw [key]
  constructor
  · rintro ⟨rfl, hx, rfl⟩
    obtain rfl := eq_unitTerm_of_isValue_one hx
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, InTWith.unit, rfl⟩

/-- **The generic point of `A`, as a one-star arrow `1 → A`, is a per-star arrow** (support; ledger
S0.sequent): `[+i(⋆), −o(x)]`, #526's `oneStarArrow unitTerm X`, with `x` of sort `A`
(`perStarArrow_oneStarArrow`). No choice. -/
theorem perStarArrow_genericPoint (hu : κ u = some .one) (ha : κ a = some A) :
    PerStarArrow κ u a (oneStarArrow unitTerm X) :=
  perStarArrow_oneStarArrow hu ha InTWith.unit (inT_genericPoint (sortInhabited_gen A))

/-- **The relation of the generic point's star** (support; ledger S0.sequent): one star, at `0`,
which relates `⋆` to every closed value of `A`, and nothing else
(`starRelates_oneStarArrow_iff`, `instanceSet_genericPoint_iff`). No choice. -/
theorem starRelates_genericPoint (hu : κ u = some .one) (ha : κ a = some A) {k : Nat}
    (x y : Term signature) :
    StarRelates κ u a (oneStarArrow unitTerm X) k x y ↔
      k = 0 ∧ x = unitTerm ∧ IsValue genSignature A y := by
  refine (starRelates_oneStarArrow_iff (π := unitTerm) (t := X) hu ha (Γ := genericCtx A)
    InTWith.unit (inT_genericPoint (sortInhabited_gen A)) x y).trans ⟨?_, ?_⟩
  · rintro ⟨rfl, σ, hσ, rfl, rfl⟩
    exact ⟨rfl, subst_unitTerm σ,
      (instanceSet_genericPoint_iff (sortInhabited_gen A) _).mp ⟨σ, hσ, rfl⟩⟩
  · rintro ⟨rfl, rfl, hy⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen A) y).mpr hy
    exact ⟨rfl, σ, hσ, subst_unitTerm σ, rfl⟩

/-- **A keyed join of two arrows with one star each has exactly one star, when their stars meet**
(support; ledger S0.exec): if every star of `f` and of `g` that relates a pair is at the index `0`,
and those two stars meet at some value, then a per-star keyed join `E` of `f` and `g` has exactly
one star, which relates `x` to `z` exactly when the two stars meet over `x` and `z`. Every star of
`E` relates a pair, so it is keyed by `(0, 0)`, and keys are distinct (`KeyedJoin`). No choice. -/
theorem keyedJoin_single {f g E : RawConstellation signature} {key : Nat → Nat × Nat}
    (hE : PerStarArrow κ a c E) (hk : KeyedJoin κ a b c f g E key)
    (hf : ∀ k x y, StarRelates κ a b f k x y → k = 0)
    (hg : ∀ j y z, StarRelates κ b c g j y z → j = 0) {x₀ y₀ z₀ : Term signature}
    (h₁ : StarRelates κ a b f 0 x₀ y₀) (h₂ : StarRelates κ b c g 0 y₀ z₀) :
    ∃ o, (∀ o', Occurs E o' ↔ o' = o) ∧ ∀ x z, StarRelates κ a c E o x z ↔
      ∃ y, StarRelates κ a b f 0 x y ∧ StarRelates κ b c g 0 y z := by
  obtain ⟨hrel, hinj, honto⟩ := hk
  have hkey : ∀ o', Occurs E o' → key o' = (0, 0) := fun o' ho' => by
    obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hE ho'
    obtain ⟨y, hxy, hyz⟩ := (hrel o' ho' x z).mp hr
    exact Prod.ext (hf _ _ _ hxy) (hg _ _ _ hyz)
  obtain ⟨o, ho, hko⟩ := honto 0 0 x₀ y₀ z₀ h₁ h₂
  refine ⟨o, fun o' => ⟨fun ho' => hinj o' o ho' ho ((hkey o' ho').trans hko.symm),
    fun e => e ▸ ho⟩, fun x z => ?_⟩
  have h := hrel o ho x z
  rw [hko] at h
  exact h

/-- **The atom of a cut is immaterial to its selected composites** (support; ledger S0.exec): the
cut's sites and the cut union read the cut formula's leaves, not its atom's index, so the two are
equal by definition, as for `CompositeExecution` (`compositeExecution_cutAtom`). The statement
mentions `SelectedCompositeExecution`, so it uses `Classical.choice`. -/
theorem selectedCompositeExecution_cutAtom (s s' : Nat) (f g E : RawConstellation signature) :
    SelectedCompositeExecution s f g E ↔ SelectedCompositeExecution s' f g E :=
  Iff.rfl

end Stars

/-! ## The two restrictions of the arrow `2 → 1`, and their copairing -/

section Restrictions

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b s : Nat}
  {E E₁ E₂ F : RawConstellation signature}

/-- **A restriction of the arrow `2 → 1` has one star, `⋆ ↦ ⋆`** (calibration; ledger G1.comp,
given S0.*, S1.syntax and S1.wire): every selected composite of `ι₁`, or `ι₂`, then the arrow
`2 → 1` is a per-star arrow `1 → 1` with exactly one star, which relates `⋆` to `⋆` and nothing
else. The composite is a keyed join (`keyedJoin_of_selected`) of two arrows with one star each,
which meet at `inl ⋆`, or `inr ⋆` (`keyedJoin_single`). For every selected execution; no `HMGU`. -/
theorem restriction_star (c₀ : Bool) (hu : κ u = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) (hE : SelectedCompositeExecution a (injArrow c₀) toUnitArrow E) :
    PerStarArrow κ u b E ∧ ∃ o, (∀ o', Occurs E o' ↔ o' = o) ∧
      ∀ x z, StarRelates κ u b E o x z ↔ x = unitTerm ∧ z = unitTerm := by
  obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected hu ha hb (perStarArrow_injArrow_unit c₀ hu ha)
    (perStarArrow_toUnitArrow ha hb) hE
  have hv : IsValue genSignature Fixtures.two (injTerm c₀ unitTerm) := by
    cases c₀
    · exact .inl .unit
    · exact .inr .unit
  have hι : StarRelates κ u a (injArrow c₀) 0 unitTerm (injTerm c₀ unitTerm) :=
    (starRelates_injArrow_unit c₀ hu ha _ _).mpr ⟨rfl, rfl, rfl⟩
  have hh : StarRelates κ a b toUnitArrow 0 (injTerm c₀ unitTerm) unitTerm :=
    (starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hv, rfl⟩
  obtain ⟨o, hocc, hrel⟩ := keyedJoin_single hEp hk
    (fun k x y h => ((starRelates_injArrow_unit c₀ hu ha x y).mp h).1)
    (fun j y z h => ((starRelates_toUnitArrow ha hb y z).mp h).1) hι hh
  refine ⟨hEp, o, hocc, fun x z => (hrel x z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨((starRelates_injArrow_unit c₀ hu ha x y).mp hxy).2.1,
      ((starRelates_toUnitArrow ha hb y z).mp hyz).2.2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, hι, hh⟩

/-- **A restriction of the arrow `2 → 1` is a per-star arrow `1 → 1`, at the fixed typing**
(support; ledger S0.sequent): `restriction_star`, read at a typing of the cut and carried to
`arrowTyping 1 1`, where #529's copairing is stated. The cut's atom is immaterial. -/
theorem perStarArrow_restriction (c₀ : Bool)
    (hE : SelectedCompositeExecution s (injArrow c₀) toUnitArrow E) :
    PerStarArrow (arrowTyping .one .one) 0 1 E :=
  (perStarArrow_typing (κ := cutTyping .one Fixtures.two .one) (a := 0) (b := 2)
    (κ' := arrowTyping .one .one) (a' := 0) (b' := 1) rfl rfl).mp
    (restriction_star (κ := cutTyping .one Fixtures.two .one) (u := 0) (a := 1) (b := 2) c₀ rfl
      rfl rfl hE).1

/-- **A copairing of the two restrictions of the arrow `2 → 1` has exactly two stars, `inl ⋆ ↦ ⋆`
and `inr ⋆ ↦ ⋆`** (calibration; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of
#529, item 7: "The copairing of its two restrictions has two tagged singleton branches l↦⋆, r↦⋆"):
for selected composites `E₁` of `ι₁` and `E₂` of `ι₂` then the arrow `2 → 1`, every copairing of
`E₁` and `E₂` is a per-star arrow `2 → 1` with exactly two stars, one relating `inl ⋆` to `⋆` and
nothing else, the other `inr ⋆` to `⋆` and nothing else. It is the tagged sum
(`taggedJoin_of_copairOf`) of two arrows with one star each (`restriction_star`). At the fixed
typing. For every selected execution and every copairing; no `HMGU`. -/
theorem copair_restrictions_stars
    (h₁ : SelectedCompositeExecution s (injArrow false) toUnitArrow E₁)
    (h₂ : SelectedCompositeExecution s (injArrow true) toUnitArrow E₂)
    (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    PerStarArrow (arrowTyping Fixtures.two .one) 0 1 F ∧
      ∃ n₁ n₂, n₁ ≠ n₂ ∧ (∀ n, Occurs F n ↔ n = n₁ ∨ n = n₂) ∧
        (∀ x z, StarRelates (arrowTyping Fixtures.two .one) 0 1 F n₁ x z ↔
          x = inlTerm unitTerm ∧ z = unitTerm) ∧
        ∀ x z, StarRelates (arrowTyping Fixtures.two .one) 0 1 F n₂ x z ↔
          x = inrTerm unitTerm ∧ z = unitTerm := by
  have hE₁ := perStarArrow_restriction false h₁
  have hE₂ := perStarArrow_restriction true h₂
  -- the one star of each restriction, read at the fixed typing
  have one : ∀ (c₀ : Bool) {E : RawConstellation signature},
      SelectedCompositeExecution s (injArrow c₀) toUnitArrow E →
      ∃ o, (∀ o', Occurs E o' ↔ o' = o) ∧ ∀ x z,
        StarRelates (arrowTyping .one .one) 0 1 E o x z ↔ x = unitTerm ∧ z = unitTerm := by
    intro c₀ E hE
    obtain ⟨-, o, hocc, hrel⟩ := restriction_star (κ := cutTyping .one Fixtures.two .one)
      (u := 0) (a := 1) (b := 2) c₀ rfl rfl rfl hE
    exact ⟨o, hocc, fun x z => (starRelates_typing (κ := cutTyping .one Fixtures.two .one)
      (a := 0) (b := 2) (κ' := arrowTyping .one .one) (a' := 0) (b' := 1) rfl rfl o x z).symm.trans
      (hrel x z)⟩
  obtain ⟨o₁, hocc₁, hrel₁⟩ := one false h₁
  obtain ⟨o₂, hocc₂, hrel₂⟩ := one true h₂
  obtain ⟨src, hrelT, hinjT, hsurjT⟩ := taggedJoin_of_copairOf hE₁ hE₂ hF
  obtain ⟨n₁, hn₁, hs₁⟩ := hsurjT false o₁ ((hocc₁ o₁).mpr rfl)
  obtain ⟨n₂, hn₂, hs₂⟩ := hsurjT true o₂ ((hocc₂ o₂).mpr rfl)
  refine ⟨copairOf_perStarArrow hE₁ hE₂ hF, n₁, n₂, fun e => ?_, fun n => ⟨fun hn => ?_, ?_⟩,
    fun x z => ?_, fun x z => ?_⟩
  · exact absurd (Prod.mk.inj (hs₁.symm.trans ((congrArg src e).trans hs₂))).1 (by decide)
  · rcases hs : src n with ⟨c₀, k⟩
    have hk := (hrelT n c₀ k hn hs).1
    cases c₀
    · exact .inl (hinjT n n₁ hn hn₁ (hs.trans ((congrArg (Prod.mk false)
        ((hocc₁ k).mp hk)).trans hs₁.symm)))
    · exact .inr (hinjT n n₂ hn hn₂ (hs.trans ((congrArg (Prod.mk true)
        ((hocc₂ k).mp hk)).trans hs₂.symm)))
  · rintro (rfl | rfl) <;> assumption
  · refine ((hrelT n₁ false o₁ hn₁ hs₁).2 x z).trans ⟨?_, ?_⟩
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨rfl, rfl⟩ := (hrel₁ w z).mp hw
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨unitTerm, rfl, (hrel₁ _ _).mpr ⟨rfl, rfl⟩⟩
  · refine ((hrelT n₂ true o₂ hn₂ hs₂).2 x z).trans ⟨?_, ?_⟩
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨rfl, rfl⟩ := (hrel₂ w z).mp hw
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨unitTerm, rfl, (hrel₂ _ _).mpr ⟨rfl, rfl⟩⟩

/-- **A copairing of the two restrictions of the arrow `2 → 1` is a case-defined arrow, `≃_c` to
it** (calibration; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #529, item 7:
"They are EquivC by the present eta theorem"): with a star in each factor the selected composites
are the composites by execution (`selectedConservativeNonempty_holds`), which are case-defined
arrows `1 → 1` (Lemma A, `composite_arrowTyping`); so their copairing is a case-defined arrow
`2 → 1` (`copairOf_caseArrow`), and `≃_c` to the arrow `2 → 1` by #529's η (`copairOf_eta`).
Terminal uniqueness (`equivC_toUnitArrow`) gives the same from the first clause. At the fixed
typing; no `HMGU`. -/
theorem caseArrow_copair_restrictions
    (h₁ : SelectedCompositeExecution s (injArrow false) toUnitArrow E₁)
    (h₂ : SelectedCompositeExecution s (injArrow true) toUnitArrow E₂)
    (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    CaseArrow (arrowTyping Fixtures.two .one) 0 1 F ∧
      EquivC (arrowLocation (arrowTyping Fixtures.two .one) 0 1) F toUnitArrow := by
  have hh : CaseArrow (arrowTyping (.sum .one .one) .one) 0 1 toUnitArrow := caseArrow_toUnitArrow
  have conv : ∀ (c₀ : Bool) {E : RawConstellation signature},
      SelectedCompositeExecution s (injArrow c₀) toUnitArrow E →
      CompositeExecution 1 (injArrow c₀) toUnitArrow E := fun c₀ {E} hE =>
    ((selectedConservativeNonempty_holds 1 (injArrow c₀) toUnitArrow
      (PlainArrowShape.of_perStarArrow (perStarArrow_injArrow_unit
        (κ := cutTyping .one Fixtures.two .one) (u := 0) (a := 1) c₀ rfl rfl))
      (PlainArrowShape.of_perStarArrow (perStarArrow_toUnitArrow
        (κ := cutTyping .one Fixtures.two .one) (a := 1) (b := 2) rfl rfl))
      ⟨0, rfl⟩ ⟨0, rfl⟩).2 E).mp hE
  have c₁ := conv false h₁
  have c₂ := conv true h₂
  exact ⟨(copairOf_caseArrow
      (composite_arrowTyping (caseArrow_injArrow_false (B := .one) (C := .one)) hh c₁).1
      (composite_arrowTyping (caseArrow_injArrow_true (B := .one) (C := .one)) hh c₂).1 hF).1,
    copairOf_eta hh c₁ c₂ hF⟩

end Restrictions

/-! ## The fixture of the review: the generic star against a copairing of its two restrictions -/

section Fixture

/-- **Fixture, proved: the generic star `x ↦ ⋆` against a copairing of its two restrictions**
(calibration; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`fixtureGenericRestrictions`; the review of #529, item 7).
- *The two arrows*: `toUnitArrow` is a case-defined arrow at every typing
  (`toUnitArrow_terminal_at`), with one star relating every value of `2` to `⋆`
  (`starRelates_toUnitArrow`); the copairing is a case-defined arrow
  (`caseArrow_copair_restrictions`) with exactly two stars, `inl ⋆ ↦ ⋆` and `inr ⋆ ↦ ⋆`
  (`copair_restrictions_stars`), carried from the fixed typing.
- *`≃_c`*: #529's η (`copairOf_eta`, in `caseArrow_copair_restrictions`); and one relation, by
  D1-b (`equivC_iff_arrowRel`).
- *The window* of the variable of `2`, under the generic point's context, and of `⋆`: the one star
  of `toUnitArrow` is inside at `(inl ⋆, ⋆)`, and it has no second star; the two stars of the
  copairing are inside, at `(inl ⋆, ⋆)` and at `(inr ⋆, ⋆)`.
- *Not the same guards*: a star of the copairing admitting both `inl ⋆` and `inr ⋆` would be both
  of its stars.

For every selected execution and every copairing; no `HMGU`. -/
theorem fixtureGenericRestrictions_holds : fixtureGenericRestrictions := by
  intro κ a b ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨hFp₀, n₁, n₂, hne, hocc, hr₁₀, hr₂₀⟩ := copair_restrictions_stars h₁ h₂ hF
  obtain ⟨hFc₀, hη₀⟩ := caseArrow_copair_restrictions h₁ h₂ hF
  have hr₁ : ∀ x z, StarRelates κ a b F n₁ x z ↔ x = inlTerm unitTerm ∧ z = unitTerm :=
    fun x z => (starRelates_typing ha hb n₁ x z).trans (hr₁₀ x z)
  have hr₂ : ∀ x z, StarRelates κ a b F n₂ x z ↔ x = inrTerm unitTerm ∧ z = unitTerm :=
    fun x z => (starRelates_typing ha hb n₂ x z).trans (hr₂₀ x z)
  have hFp : PerStarArrow κ a b F := (perStarArrow_typing ha hb).mpr hFp₀
  have hhp := perStarArrow_toUnitArrow ha hb
  have hhc := (toUnitArrow_terminal_at ha hb).1
  have hFc : CaseArrow κ a b F := (caseArrow_arrowTyping_iff ha hb).mpr hFc₀
  have hη : EquivC (arrowLocation κ a b) F toUnitArrow := by
    rw [arrowLocation_arrowTyping ha hb]
    exact hη₀
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have inP : ∀ {v : Term signature}, IsValue genSignature Fixtures.two v →
      InstanceSet genSignature (genericCtx Fixtures.two) X v := fun hv =>
    (instanceSet_genericPoint_iff (sortInhabited_gen _) _).mpr hv
  have inQ : InstanceSet genSignature (fun _ => none) unitTerm unitTerm :=
    (instanceSet_value_iff (τ := .one) InTWith.unit).mpr rfl
  have w₂ : ¬ WindowHitTwice κ a b toUnitArrow (genericCtx Fixtures.two) X (fun _ => none)
      unitTerm := by
    rintro ⟨k, k', hkk, ⟨x, z, -, -, hk⟩, ⟨x', z', -, -, hk'⟩⟩
    exact hkk (((starRelates_toUnitArrow ha hb x z).mp hk).1.trans
      ((starRelates_toUnitArrow ha hb x' z').mp hk').1.symm)
  have w₃ : WindowHitTwice κ a b F (genericCtx Fixtures.two) X (fun _ => none) unitTerm :=
    ⟨n₁, n₂, hne, ⟨_, _, inP hl, inQ, (hr₁ _ _).mpr ⟨rfl, rfl⟩⟩,
      ⟨_, _, inP hr, inQ, (hr₂ _ _).mpr ⟨rfl, rfl⟩⟩⟩
  refine ⟨⟨hhc, hFc⟩, fun k x z => starRelates_toUnitArrow ha hb x z,
    ⟨n₁, n₂, hne, hocc, hr₁, hr₂⟩, ⟨hη, ?_⟩,
    ⟨⟨0, _, _, inP hl, inQ, (starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hl, rfl⟩⟩, w₂, w₃⟩,
    fun hS => w₂ ((hS Fixtures.two .one ha hb _ X _ unitTerm
      (inT_genericPoint (sortInhabited_gen _)) InTWith.unit).2.mpr w₃), fun hG => ?_⟩
  · exact (equivC_iff_arrowRel SortOracle.gen ha hb hhc.1.toRcShaped hFc.1.toRcShaped ⟨0, rfl⟩
      ⟨n₁, (hocc n₁).mpr (.inl rfl)⟩).mp hη.symm
  · obtain ⟨k', hk', hiff⟩ := hG.1 0 rfl
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hFp.shape ((hiff _).mp
      (((starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hl, rfl⟩).admitsInput hhp.shape))
    obtain ⟨z', hz'⟩ := exists_starRelates_of_admitsInput hFp.shape ((hiff _).mp
      (((starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hr, rfl⟩).admitsInput hhp.shape))
    rcases (hocc k').mp hk' with rfl | rfl
    · exact inlTerm_ne_inrTerm ((hr₁ _ _).mp hz').1.symm
    · exact inlTerm_ne_inrTerm ((hr₂ _ _).mp hz).1

/-- **Fixture, proved: the context that separates the generic star from the copairing of its
restrictions** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
statement `fixtureGenericRestrictions_separated`; the review of #529, item 7: "once the concrete
residual occurrence characterization is supplied").
- *The context*: the generic point of `2`, `[+i(⋆), −o(x)]`, a per-star arrow `1 → 2` whose star
  relates `⋆` to `inl ⋆` and to `inr ⋆` (`starRelates_genericPoint`).
- *With the generic star*: a keyed join of two arrows with one star each, so one star, `⋆ ↦ ⋆`
  (`keyedJoin_single`); it is R_c-shaped (`rcShaped_of_no_overlap`) and admits `⋆`, the one value
  of `1`, so it is a member (`arrowSequent_iff_rcShaped_exhaustiveAt`).
- *With the copairing*: the point's star meets both stars of the copairing, at `inl ⋆` and at
  `inr ⋆`, so the composite has a star for each (`keyedJoin_of_selected`), and no other; both
  relate `⋆`, so its splits are ill-shaped (`not_splitsWellShaped_of_starRelates`) and it fails
  every test (`not_psh_of_not_splitsWellShaped`).
- *T3's form*: `guardSeparatedAt_of_covers`, the generic star covering `inl ⋆` and `inr ⋆` with one
  star and the copairing with two.
- *Not context-equivalent, under `HMGU`*: #526's T4 (`contextCharacterisationShaped_holds`), both
  being R_c-shaped with a star and not having the same guards
  (`fixtureGenericRestrictions_holds`). -/
theorem fixtureGenericRestrictions_separated_holds : fixtureGenericRestrictions_separated := by
  intro κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨hcase, hstarh, ⟨n₁, n₂, hne, hocc, hr₁, hr₂⟩, -, -, -, hnG⟩ :=
    fixtureGenericRestrictions_holds κ a b ha hb E₁ E₂ F h₁ h₂ hF
  have hhp := perStarArrow_toUnitArrow ha hb
  have hFp : PerStarArrow κ a b F := perStarArrow_of_rcShaped ha hcase.2.1.toRcShaped
  have hp := perStarArrow_genericPoint (A := Fixtures.two) hu ha
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have pl : StarRelates κ u a (oneStarArrow unitTerm X) 0 unitTerm (inlTerm unitTerm) :=
    (starRelates_genericPoint hu ha _ _).mpr ⟨rfl, rfl, hl⟩
  have pr : StarRelates κ u a (oneStarArrow unitTerm X) 0 unitTerm (inrTerm unitTerm) :=
    (starRelates_genericPoint hu ha _ _).mpr ⟨rfl, rfl, hr⟩
  have p0 : ∀ k x y, StarRelates κ u a (oneStarArrow unitTerm X) k x y → k = 0 :=
    fun k x y h => ((starRelates_genericPoint hu ha x y).mp h).1
  have hhl : StarRelates κ a b toUnitArrow 0 (inlTerm unitTerm) unitTerm :=
    (hstarh 0 _ _).mpr ⟨rfl, hl, rfl⟩
  have hhr : StarRelates κ a b toUnitArrow 0 (inrTerm unitTerm) unitTerm :=
    (hstarh 0 _ _).mpr ⟨rfl, hr, rfl⟩
  have hFl : StarRelates κ a b F n₁ (inlTerm unitTerm) unitTerm := (hr₁ _ _).mpr ⟨rfl, rfl⟩
  have hFr : StarRelates κ a b F n₂ (inrTerm unitTerm) unitTerm := (hr₂ _ _).mpr ⟨rfl, rfl⟩
  refine ⟨hp, fun E hE => ?_, fun E' hE' => ?_, ?_, fun hMGU hce => ?_⟩
  · obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected hu ha hb hp hhp hE
    obtain ⟨o, hoc, hrelE⟩ := keyedJoin_single hEp hk p0
      (fun j y z h => ((hstarh j y z).mp h).1) pl hhl
    have hoo : StarRelates κ u b E o unitTerm unitTerm := (hrelE _ _).mpr ⟨_, pl, hhl⟩
    have hrc : RcShaped κ (arrowPlacement u b) E :=
      rcShaped_of_no_overlap hu hb hEp ⟨o, (hoc o).mpr rfl⟩ fun k₁ k₂ _ _ _ hkk g₁ g₂ =>
        hkk (((hoc k₁).mp g₁.occurs).trans ((hoc k₂).mp g₂.occurs).symm)
    refine ⟨(arrowSequent_iff_rcShaped_exhaustiveAt hu hb).mpr
      ⟨hrc, exhaustiveAt_iff_admitsInput.mpr fun v hv => ⟨o, ?_⟩⟩, o, hoc, hoo⟩
    rw [eq_unitTerm_of_isValue_one hv]
    exact hoo.admitsInput hEp.shape
  · obtain ⟨hEp, key, hrelE, hinj, honto⟩ := keyedJoin_of_selected hu ha hb hp hFp hE'
    obtain ⟨o₁, ho₁, hk₁⟩ := honto 0 n₁ _ _ _ pl hFl
    obtain ⟨o₂, ho₂, hk₂⟩ := honto 0 n₂ _ _ _ pr hFr
    have hoo : o₁ ≠ o₂ := fun e =>
      hne (Prod.mk.inj (hk₁.symm.trans ((congrArg key e).trans hk₂))).2
    have r₁ : StarRelates κ u b E' o₁ unitTerm unitTerm := by
      refine (hrelE o₁ ho₁ _ _).mpr ⟨inlTerm unitTerm, ?_, ?_⟩
      · rw [hk₁]
        exact pl
      · rw [hk₁]
        exact hFl
    have r₂ : StarRelates κ u b E' o₂ unitTerm unitTerm := by
      refine (hrelE o₂ ho₂ _ _).mpr ⟨inrTerm unitTerm, ?_, ?_⟩
      · rw [hk₂]
        exact pr
      · rw [hk₂]
        exact hFr
    refine ⟨fun T => not_psh_of_not_splitsWellShaped
      (not_splitsWellShaped_of_starRelates hu hEp hoo r₁ r₂), o₁, o₂, hoo,
      fun o => ⟨fun ho => ?_, ?_⟩, r₁, r₂⟩
    · obtain ⟨x, z, hxz⟩ := exists_starRelates_of_occurs hEp ho
      obtain ⟨y, hxy, hyz⟩ := (hrelE o ho x z).mp hxz
      rcases (hocc _).mp hyz.occurs with hn | hn
      · exact .inl (hinj o o₁ ho ho₁ ((Prod.ext (p0 _ _ _ hxy) hn).trans hk₁.symm))
      · exact .inr (hinj o o₂ ho ho₂ ((Prod.ext (p0 _ _ _ hxy) hn).trans hk₂.symm))
    · rintro (rfl | rfl) <;> assumption
  · exact guardSeparatedAt_of_covers hu ha hb hcase.1.1.toRcShaped hFp hl hr
      ⟨⟨0, hhl.admitsInput hhp.shape, hhr.admitsInput hhp.shape⟩, n₁, n₂, hne,
        hFl.admitsInput hFp.shape, hFr.admitsInput hFp.shape⟩
  · exact hnG ((contextCharacterisationShaped_holds κ a b Fixtures.two .one ha hb toUnitArrow F
      hcase.1.1.toRcShaped hcase.2.1.toRcShaped ⟨0, rfl⟩ ⟨n₁, (hocc n₁).mpr (.inl rfl)⟩).2 hMGU
      hce).2

/-- **Fixture, proved: the generic star and the copairing of its restrictions have the same
restrictions** (calibration; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`fixtureGenericRestrictions_mediators`): a selected composite `G` of an injection then the
copairing and the copairing's operand on that side, a restriction of the arrow `2 → 1`, cover each
other ((c), `pointCover_copairBeta`); two selected composites of that injection then the arrow
`2 → 1` cover each other, each factor covering itself (`pointCover_composite`); so `G` and every
such composite `D` cover each other (`pointCover_trans`), have the same capped hitting function
(`sameHitting_of_pointCover`) and are context-equivalent (`contextEquiv_of_pointCover`). For every
selected execution; no `HMGU`. -/
theorem fixtureGenericRestrictions_mediators_holds : fixtureGenericRestrictions_mediators := by
  intro κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  have hhp := perStarArrow_toUnitArrow ha hb
  have hE₁ := perStarArrow_restriction false h₁
  have hE₂ := perStarArrow_restriction true h₂
  have key : ∀ (c₀ : Bool) {E D G : RawConstellation signature},
      SelectedCompositeExecution a (injArrow c₀) toUnitArrow E →
      SelectedCompositeExecution a (injArrow c₀) toUnitArrow D →
      PerStarArrow (arrowTyping .one .one) 0 1 G →
      PointCover (arrowTyping .one .one) 0 1 G E → PointCover (arrowTyping .one .one) 0 1 E G →
      SameHitting κ u b G D ∧ ContextEquiv κ u b G D := by
    intro c₀ E D G hE hD hGp₀ c₁₀ c₂₀
    have hι := perStarArrow_injArrow_unit c₀ hu ha
    have d₁ : PointCover κ u b E D := pointCover_composite hu ha hb hι hι hhp hhp
      (PointCover.refl _) (PointCover.refl _) hE hD
    have d₂ : PointCover κ u b D E := pointCover_composite hu ha hb hι hι hhp hhp
      (PointCover.refl _) (PointCover.refl _) hD hE
    have c₁ := pointCover_trans ((pointCover_typing (κ' := arrowTyping .one .one) (a' := 0)
      (b' := 1) hu hb).mpr c₁₀) d₁
    have c₂ := pointCover_trans d₂ ((pointCover_typing (κ' := arrowTyping .one .one) (a' := 0)
      (b' := 1) hu hb).mpr c₂₀)
    exact ⟨sameHitting_of_pointCover c₁ c₂, contextEquiv_of_pointCover hu hb
      ((perStarArrow_typing (κ' := arrowTyping .one .one) (a' := 0) (b' := 1) hu hb).mpr hGp₀)
      (restriction_star c₀ hu ha hb hD).1 c₁ c₂⟩
  refine ⟨fun D G hD hG => ?_, fun D G hD hG => ?_⟩
  · obtain ⟨hGp₀, c₁₀, c₂₀⟩ := pointCover_copairBeta (A := .one) (B := .one) (C := .one) false
      hE₁ hE₂ hF hG
    exact key false h₁ hD hGp₀ c₁₀ c₂₀
  · obtain ⟨hGp₀, c₁₀, c₂₀⟩ := pointCover_copairBeta (A := .one) (B := .one) (C := .one) true
      hE₁ hE₂ hF hG
    exact key true h₂ hD hGp₀ c₁₀ c₂₀

/-- **Fixture, proved: the composites exist, with principal unifiers** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`fixtureGenericRestrictions_exist`): at a typing of the cut, the injections, the arrow `2 → 1`,
the generic point and a copairing of two restrictions are per-star arrows, which have selected
composites under `HMGU` (`exists_selected_perStar`, `copairBetaExists_holds`); a copairing exists
with no hypothesis (`exists_copairOf`). -/
theorem fixtureGenericRestrictions_exist_holds : fixtureGenericRestrictions_exist := by
  intro hMGU a
  have hu : cutTyping .one Fixtures.two .one 0 = some .one := rfl
  have ha : cutTyping .one Fixtures.two .one 1 = some Fixtures.two := rfl
  have hb : cutTyping .one Fixtures.two .one 2 = some .one := rfl
  have hhp := perStarArrow_toUnitArrow ha hb
  have hpp := perStarArrow_genericPoint (A := Fixtures.two) hu ha
  have at_a : ∀ {f g : RawConstellation signature},
      (∃ E, SelectedCompositeExecution 1 f g E) → ∃ E, SelectedCompositeExecution a f g E :=
    fun h => h.imp fun E hE => (selectedCompositeExecution_cutAtom 1 a _ _ E).mp hE
  have exι : ∀ c₀ : Bool, ∃ E, SelectedCompositeExecution a (injArrow c₀) toUnitArrow E :=
    fun c₀ => at_a (exists_selected_perStar hMGU hu ha hb (perStarArrow_injArrow_unit c₀ hu ha)
      hhp)
  refine ⟨exι false, exι true, fun E₁ E₂ => exists_copairOf _ _ _, fun E₁ E₂ F h₁ h₂ hF => ?_⟩
  have hE₁ := perStarArrow_restriction false h₁
  have hE₂ := perStarArrow_restriction true h₂
  obtain ⟨g₁, g₂⟩ := copairBetaExists_holds hMGU .one .one .one E₁ E₂ F hE₁ hE₂ hF
  have hFp : PerStarArrow (cutTyping .one Fixtures.two .one) 1 2 F :=
    (perStarArrow_typing (κ' := arrowTyping (.sum .one .one) .one) (a' := 0) (b' := 1) ha
      hb).mpr (copairOf_perStarArrow hE₁ hE₂ hF)
  exact ⟨at_a g₁, at_a g₂, at_a (exists_selected_perStar hMGU hu ha hb hpp hhp),
    at_a (exists_selected_perStar hMGU hu ha hb hpp hFp)⟩

/-- **η fails for context equivalence at the arrow `2 → 1`, proved** (calibration; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `copairEtaNotContextual`): under `HMGU`
the two restrictions exist, and they have a copairing (`fixtureGenericRestrictions_exist_holds`);
it is a case-defined arrow `≃_c` to the arrow `2 → 1` (`fixtureGenericRestrictions_holds`), and the
two are not context-equivalent (`fixtureGenericRestrictions_separated_holds`, with
`contextEquiv_symm`). -/
theorem copairEtaNotContextual_holds : copairEtaNotContextual := by
  intro hMGU κ u a b hu ha hb
  obtain ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, hcop, -⟩ := fixtureGenericRestrictions_exist_holds hMGU a
  obtain ⟨F, hF⟩ := hcop E₁ E₂
  obtain ⟨hcase, -, -, ⟨hη, -⟩, -⟩ := fixtureGenericRestrictions_holds κ a b ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨-, -, -, -, hnot⟩ :=
    fixtureGenericRestrictions_separated_holds κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  exact ⟨E₁, E₂, F, h₁, h₂, hF, hcase.2, hη, fun hce => hnot hMGU (contextEquiv_symm hce)⟩

/-- **Under context equivalence a mediating arrow is not unique, proved** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `copairMediatorNotUnique`): the
arrow `2 → 1` and a copairing of its two restrictions are case-defined
(`fixtureGenericRestrictions_holds`); their composites with each injection are context-equivalent
(`fixtureGenericRestrictions_mediators_holds`) and exist under `HMGU`
(`fixtureGenericRestrictions_exist_holds`); and they are not context-equivalent
(`fixtureGenericRestrictions_separated_holds`). -/
theorem copairMediatorNotUnique_holds : copairMediatorNotUnique := by
  intro hMGU κ u a b hu ha hb
  obtain ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, hcop, hex⟩ := fixtureGenericRestrictions_exist_holds hMGU a
  obtain ⟨F, hF⟩ := hcop E₁ E₂
  obtain ⟨hcase, -⟩ := fixtureGenericRestrictions_holds κ a b ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨-, -, -, -, hnot⟩ :=
    fixtureGenericRestrictions_separated_holds κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨m₁, m₂⟩ := fixtureGenericRestrictions_mediators_holds κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨g₁, g₂, -, -⟩ := hex E₁ E₂ F h₁ h₂ hF
  exact ⟨toUnitArrow, F, hcase.1, hcase.2,
    fun D D' hD hD' => contextEquiv_symm (m₁ D D' hD hD').2,
    fun D D' hD hD' => contextEquiv_symm (m₂ D D' hD hD').2,
    ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, g₁, g₂⟩, hnot hMGU⟩

end Fixture

end CoproductContexts

end TranscendentalSyntax.MLL.CaseTyped
