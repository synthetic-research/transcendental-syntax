import Experiments.CaseTyped.CoproductEta
import Experiments.CaseTyped.CoproductJointContextProofs
import Experiments.CaseTyped.ConstantArrowsAt

/-!
# R_c⁺: the exact η criterion for the copairing, up to the contexts with pairing, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the six statements of
`CaseTyped.CoproductEta`, after the review of #541 (review 6170615542), items 7 and 5: at which
per-star arrows `h : B + C → A` the copairing `F` of the two restrictions of `h` is equivalent to
`h`, up to the capped hitting function on joint patterns and up to the one-hole contexts with
pairing. It also proves the four statements of that module's second part (the review's items 7
and 9): whether any generated type is terminal. **All ten are proved as stated; none was found
false**, and no statement of that module, of #534, of #537 or of #541 is changed here. The two
fixtures of that module are proved in `CaseTyped.CoproductJointContextCalibration`. Every
declaration is in the namespace `CoproductEta`.

**What it proves.**
- *The stars of a restriction* (`perStarArrow_cut`, `restriction_keys`): a selected composite of
  `ι₁`, or `ι₂`, then `h` is a per-star arrow from the summand to `A` whose stars are the stars
  of `h` that relate an input under the tag, one for one: the star keyed by a star of `h`
  relates `u` to `z` exactly when that star relates `inl u`, or `inr u`, to `z`. It is #526's
  keyed join (`keyedJoin_of_selected`) read through the injection's one star.
- *(H1)* (`tagSplit_of_copair_restrictions`, `etaKeySplitting_holds`): the copairing `F` of the
  two restrictions is their tagged sum (#534's `taggedJoin_of_copairOf`), so its stars are keyed
  by a tag and a star of `h`: `F` is `h` split by tags (`TagSplit`).
- *The counting, for any window* (`TagSplit.exists_relates`, `starHits_tagSplit`,
  `exists_starHits_tagSplit`, `starHits_iff_exists_tag`, `hitOnce_tagSplit`,
  `hitTwice_tagSplit`): from the keyed correspondence alone, for any predicate on pairs: a star
  of `F` is inside a window as its star of `h` is inside it at the inputs under its tag; `F` has
  a star inside iff `h` has; and `F` has two distinct stars inside iff `h` has two, or one star
  of `h` is inside at an input under each tag. No typed pattern enters, and no execution.
- *(H2)* (`starHitsThroughTag_iff`, `jointHits_tagSplit`, `etaCounting_holds`): the counting at
  the window of a joint pattern, on the specification's `StarHitsThroughTag`.
- *(H3)* (`StarHitsThroughTag.hits`, `soleStarThroughBothTags_iff`,
  `etaCriterion_iff_twoStars`, `sameJointHitting_tagSplit_iff`,
  `etaCriterionJointHitting_holds`): `SameJointHitting h F` is "every typed pattern that one
  star of `h` hits through both tags is hit by two distinct stars of `h`", which is "for no
  typed pattern exactly one star of `h` hits it and hits it through both tags".
- *(H4)* (`etaPairingContextEquiv_holds`): (H3), with #537's soundness in one direction and
  #541's completeness with no atom of sort `1` in the other.
- *Existence* (`etaCopairingsExist_holds`): the restrictions exist under `HMGU`
  (`exists_selected_perStar`), and a copairing with no hypothesis (`exists_copairOf`).
- *The exact one-pattern restriction* (`exists_jointWindow_of_inT`,
  `summandWindow_jointWindow_var`, `summandWindow_jointWindow_pair`,
  `summandPatternRestriction_holds`): the window of a typed joint pattern of `(B + C) × A`,
  restricted to a summand, is one typed pattern's window exactly when it has a pair. Where the
  pattern's input is a variable of the sum sort, that variable is set to the tag of a variable
  of the summand's sort, in both components at once.

**What it proves, for the second part** (is any generated type terminal?).
- *The notion at the known case* (`terminalForReadsUnit_holds`): #529's
  `toUnitArrow_terminal_at`.
- *Two per-star arrows that are not `≃_c`* (`perStarArrowsApart_holds`): between any two
  generated types, a constant arrow, which is a member, and its star taken twice, whose splits
  are ill-shaped; the second fails every test.
- *No generated type is terminal for the per-star arrows* (`noTerminalPerStar_holds`,
  `not_terminalFor_perStar_of_inside_equivC`), up to `≃_c`, up to `ContextEquiv` and up to
  `PairingContextEquiv`: the three relations lie inside `≃_c`. No `HMGU`.
- *The generic constant against the split constant* (`constantSplitApart_holds`): from `2` into
  any generated type they are case-defined arrows with one relation, so `≃_c`; the window of the
  variable of `2` and of the value is hit by one star of the first and by two of the second;
  and, under `HMGU`, they are not `ContextEquiv`, by #537's reading with closed endpoints, nor
  `PairingContextEquiv`.

**Where `HMGU` and the atoms enter.** `HMGU` enters `etaCopairingsExist_holds`, and the second
clause of `etaPairingContextEquiv_holds`, through
`pairingContextCompletenessClosedEndpoints_holds`, with an atom of sort `A × (B + C)` or
`(B + C) × A`. Nothing else takes it: (H1), (H2), (H3) and (H4)'s first clause are about supplied
executions, and the counting and the criterion are about no execution at all. In the second
part it enters the last clause of `constantSplitApart_holds` only, where a separating context's
results must exist (`contextEquivIffSameHittingClosedEndpoints_holds`); no atom of sort `1` and
no atom of a product sort is asked there.

**Source contract.** The statements are `CaseTyped.CoproductEta`'s, from the review of #541
(review 6170615542), item 7 ("Prove the exact per-key splitting and counting before making the
iff a theorem") and item 5 ("when P is a variable of sum sort, specialize it to the chosen tag
of a fresh variable THROUGHOUT P and Q, preserving any shared occurrences in Q; constructor
cases use tag inversion. A whole-product variable first reduces to independent typed component
variables"), and the brief of this step (porter C4, wave 6 of #58's C3 programme), items 1 (b)
and 5; its source contract is theirs. The library facts used are #526's, in
`CaseTyped.ContextualCongruenceProofs`: `keyedJoin_of_selected` (l. 754),
`exists_starRelates_of_occurs` (l. 698), `StarRelates.isValue` (l. 2256),
`exists_selected_perStar` (l. 1084); #534's, in `CaseTyped.CoproductContextProofs`:
`taggedJoin_of_copairOf` (l. 335), `starRelates_injArrow` (l. 729), `starRelates_typing`
(l. 147), `perStarArrow_typing` (l. 155), `perStarArrow_twoRayStar` (l. 748), `cutTyping`
(l. 763) and `summandWindow` (l. 372); #537's, in `CaseTyped.PairingContextProofs`:
`jointWindow` (l. 195), `instanceSet_pair_iff` (l. 231), `exists_pair_of_jointPattern` (l. 343)
and `pairingContextSoundness_holds` (l. 1782); #541's, in
`CaseTyped.CoproductJointContextProofs`: `taggedWindow` (l. 216), `summandWindow_taggedWindow`
(l. 223) and `jointWindow_injTerm` (l. 274), and in `CaseTyped.PairingContextReadingProofs`:
`pairingContextCompletenessClosedEndpoints_holds` (l. 1147). For the second part: #529's
`toUnitArrow_terminal_at` (`CaseTyped.TerminalObject`, l. 435), `caseArrow_groundSplit_values`,
`equivC_iff_arrowRel_arrowTyping` and `caseArrow_arrowTyping_iff` (`CaseTyped.ArrowCategory`,
ll. 589, 541 and 389); #534's `CoproductContexts.caseArrow_constArrow_at` and
`CoproductContexts.arrowRel_constArrow_at` (`CaseTyped.ConstantArrowsAt`, ll. 165 and 175);
#526's `perStarArrow_groundSplit` (l. 1758), `starRelates_groundSplit_iff` (l. 1773),
`not_splitsWellShaped_of_starRelates` (l. 833) and
`not_equivC_of_rcShaped_of_not_splitsWellShaped` (l. 1676), in
`CaseTyped.ContextualCongruenceProofs`; `perStarArrow_of_rcShaped` (`CaseTyped.ArrowPlacement`,
l. 416); and #537's `contextEquivIffSameHittingClosedEndpoints_holds` (l. 2169) and
`pairingContextGreatest_holds` (l. 1835), in `CaseTyped.PairingContextProofs`.

**What is not claimed.**
- Anything beyond the statements proved: no coproduct, and no nonexistence of one, up to
  `PairingContextEquiv`; the criterion is η for the supplied injections and copairing.
- That the keyed correspondence is an equality of constellations or of stars: it is a
  correspondence of occurrences, by their indices, with each key's relation.
- A count: "one star" and "two distinct stars" are on the indices, and "two" is two at least.
- Anything about the laws of the case-defined arrows up to `≃_c`, a category, a quotient or
  identity type, univalence, a context with more than one hole, or anything at N.
- A sorted most general unifier: the restriction to a summand is computed by a substitution of
  one variable, with no unification.
- A terminal object, or its absence, among the case-defined arrows or among the members up to a
  contextual relation, or the nonexistence of a coproduct: the second part is about the per-star
  arrows, and about two named arrows.

**Choices made here.**
- *The counting is proved from `TagSplit` alone*, for any window and any two constellations
  that it holds of, so that (H2) and (H3) are read off the keyed correspondence, and a
  constellation written out by hand can be compared with `h` by the same lemmas.
- *"Through the tag `c`", for a window that is any predicate*, is #541's window under a tag of
  #534's restriction, `taggedWindow c (summandWindow c W)`: no new window is defined.
- *The two restrictions are read as one family* `cond c E₂ E₁`, as #534 and #541 read the two
  operands of a copairing.
- *The criterion is proved in its positive form* (`sameJointHitting_tagSplit_iff`), with no
  `Classical.choice`; the brief's wording, "for no pattern exactly one star …", is its
  classical contrapositive (`etaCriterion_iff_twoStars`).
- *The restriction at a variable reuses the variable's name*, at the summand's sort, in place
  of a fresh one: the new context differs from the old at that name only.
- *The two per-star arrows that are not `≃_c`* are a member and an arrow with ill-shaped
  splits, and not the empty constellation against one, which #526's
  `not_equivC_empty_of_not_splitsWellShaped` would give as well: so the failure of uniqueness is
  seen at an arrow that the case-defined arrows have.
- *`constantSplitApart_holds` reads `ContextEquiv` through #537's closed endpoints*, and not
  through the generic point in front, which the brief's hand argument names: no atom of sort `1`
  is then asked.

**Choice.** Thirteen of the 29 public declarations use `Classical.choice`: the five of the
second part, through #529's and #534's theorems on the case-defined arrows, D1-b and the
contextual relations; and, in the first part, `restriction_keys`,
`tagSplit_of_copair_restrictions` and the five `_holds` theorems of (H1) to (H4) and of
existence, through `SelectedCompositeExecution` and the theorems they apply; and
`etaCriterion_iff_twoStars`, whose direction from the brief's wording to the positive form is by
contradiction. The other sixteen, all of the first part, use `propext` and `Quot.sound` at
most: the counting from
`TagSplit`, `soleStarThroughBothTags_iff`, `sameJointHitting_tagSplit_iff`, and the exact
one-pattern restriction with `summandPatternRestriction_holds`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the six
`_holds` theorems, with their statements' items and given ids; `restriction_keys` and
`tagSplit_of_copair_restrictions` (G1.comp, given S0.*, S1.syntax and S1.wire). Support, proved:
`perStarArrow_cut`, `starHits_iff_exists_tag`, `starHitsThroughTag_iff`,
`StarHitsThroughTag.hits`, `soleStarThroughBothTags_iff`, `etaCriterion_iff_twoStars` and
`sameJointHitting_tagSplit_iff` (S0.sequent); `TagSplit.exists_relates`, `starHits_tagSplit`,
`exists_starHits_tagSplit`, `hitOnce_tagSplit`, `hitTwice_tagSplit` and `jointHits_tagSplit`
(S0.exec); `exists_jointWindow_of_inT`, `summandWindow_jointWindow_var` and
`summandWindow_jointWindow_pair` (S0.pres). The second part: generated, proved,
`perStarArrowsApart_holds`, `noTerminalPerStar_holds` and `constantSplitApart_holds`, with their
statements' items and given ids; calibration, `terminalForReadsUnit_holds`; support,
`not_terminalFor_perStar_of_inside_equivC` (S0.interface).

**Imports.** `CaseTyped.CoproductEta`, for the statements; through it
`CaseTyped.CoproductContextProofs` (#534's tagged sum and the transport of typings) and
`CaseTyped.PairingContextProofs` (#537's joint windows and soundness).
`CaseTyped.CoproductJointContextProofs`, for #541's window under a tag and
`jointWindow_injTerm`; through it `CaseTyped.PairingContextReadingProofs` (the completeness with
no atom of sort `1`). `CaseTyped.ConstantArrowsAt`, for the constant arrows at every typing
(`CoproductContexts.caseArrow_constArrow_at`, `CoproductContexts.arrowRel_constArrow_at`). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts CoproductContexts CoproductJointContexts

namespace CoproductEta

/-! ## The stars of a restriction -/

section Restriction

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {h E E₁ E₂ F : RawConstellation signature}

/-- **An injection and an arrow out of the sum, at one typing of the cut** (support; ledger
S0.sequent): at the typing `[B, B + C, A]`, or `[C, B + C, A]`, of three atoms (#534's
`cutTyping`), the injection is a per-star arrow from the atom `0` to the atom `1`
(`perStarArrow_twoRayStar`), and a per-star arrow `h : B + C → A` at any atoms of those sorts is
one from `1` to `2` (`perStarArrow_typing`). #534's `perStarArrow_injArrow_copair`, for any
arrow in the place of a copairing. No choice. -/
theorem perStarArrow_cut (c : Bool) (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) :
    PerStarArrow (cutTyping (projSort c B C) (.sum B C) A) 0 1 (injArrow c) ∧
      PerStarArrow (cutTyping (projSort c B C) (.sum B C) A) 1 2 h :=
  ⟨perStarArrow_twoRayStar (A := projSort c B C) (B := .sum B C) rfl rfl
      (inT_genericPoint (sortInhabited_gen _))
      ((inTWith_injTerm_iff c).mpr (inT_genericPoint (sortInhabited_gen _))),
    (perStarArrow_typing (κ := κ) (a := a) (b := b)
      (κ' := cutTyping (projSort c B C) (.sum B C) A) (a' := 1) (b' := 2) ha hb).mp hh⟩

/-- **The stars of a restriction are the stars of the arrow that relate an input under the tag,
one for one** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this
step, (H1): "a star of h gives a star of F under a tag exactly when it relates an input under
that tag"): for a per-star arrow `h : B + C → A` between generated types, at the atoms `a` and
`b`, and a selected composite `E` of `ι₁`, or `ι₂`, then `h`: `E` is a per-star arrow from the
summand to `A`, and some `rk` sends each star of `E` to a star of `h` such that
- the star `o` of `E` relates `u` to `z` exactly when the star `rk o` of `h` relates `inl u`, or
  `inr u`, to `z`;
- distinct stars of `E` have distinct stars of `h`;
- every star of `h` that relates an input under the tag is `rk` of a star of `E`.

`E` is a join keyed by the pairs of stars whose relations meet (`keyedJoin_of_selected`); the
injection has one star, at `0`, which relates `u` to `inl u`, or `inr u`, only
(`starRelates_injArrow`), so a key is a star of `h`, and the joined relation is that star's at
the tagged inputs. A star of `h` relates values only (`StarRelates.isValue`), so an input under
the tag is the tag of a value of the summand. For every selected execution; no `HMGU`. -/
theorem restriction_keys (c : Bool) (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hE : SelectedCompositeExecution a (injArrow c) h E) :
    PerStarArrow (arrowTyping (projSort c B C) A) 0 1 E ∧ ∃ rk : Nat → Nat,
      (∀ o, Occurs E o → ∀ u z,
        StarRelates (arrowTyping (projSort c B C) A) 0 1 E o u z ↔
          StarRelates κ a b h (rk o) (injTerm c u) z) ∧
      (∀ o o', Occurs E o → Occurs E o' → rk o = rk o' → o = o') ∧
      ∀ k u z, StarRelates κ a b h k (injTerm c u) z → ∃ o, Occurs E o ∧ rk o = k := by
  obtain ⟨hι, hh'⟩ := perStarArrow_cut c ha hb hh
  obtain ⟨hEκ, key, hrel, hinj, honto⟩ :=
    keyedJoin_of_selected (A := projSort c B C) (B := .sum B C) (C := A) rfl rfl rfl hι hh' hE
  -- the three relations, read at the typings of the statement
  have rι : ∀ {j : Nat} {x y : Term signature},
      StarRelates (cutTyping (projSort c B C) (.sum B C) A) 0 1 (injArrow c) j x y ↔
        j = 0 ∧ IsValue genSignature (projSort c B C) x ∧ y = injTerm c x := fun {j x y} =>
    (starRelates_typing (κ := cutTyping (projSort c B C) (.sum B C) A) (a := 0) (b := 1)
      (κ' := arrowTyping (projSort c B C) (.sum B C)) (a' := 0) (b' := 1) rfl rfl j x y).trans
      (starRelates_injArrow c x y)
  have rh : ∀ {k : Nat} {x z : Term signature},
      StarRelates (cutTyping (projSort c B C) (.sum B C) A) 1 2 h k x z ↔
        StarRelates κ a b h k x z := fun {k x z} =>
    (starRelates_typing (κ := κ) (a := a) (b := b)
      (κ' := cutTyping (projSort c B C) (.sum B C) A) (a' := 1) (b' := 2) ha hb k x z).symm
  have rE : ∀ {o : Nat} {x z : Term signature},
      StarRelates (cutTyping (projSort c B C) (.sum B C) A) 0 2 E o x z ↔
        StarRelates (arrowTyping (projSort c B C) A) 0 1 E o x z := fun {o x z} =>
    starRelates_typing rfl rfl o x z
  -- an input under the tag that a star of `h` relates is the tag of a value of the summand
  have hval : ∀ {k : Nat} {u z : Term signature}, StarRelates κ a b h k (injTerm c u) z →
      IsValue genSignature (projSort c B C) u := fun hk =>
    (inTWith_injTerm_iff c).mp (hk.isValue ha hb hh.shape).1
  -- every star of the restriction is keyed by the injection's one star
  have hkey0 : ∀ o, Occurs E o → (key o).1 = 0 := fun o ho => by
    obtain ⟨x₀, z₀, hr⟩ := exists_starRelates_of_occurs hEκ ho
    obtain ⟨y, hxy, -⟩ := (hrel o ho x₀ z₀).mp hr
    exact (rι.mp hxy).1
  refine ⟨(perStarArrow_typing (κ := cutTyping (projSort c B C) (.sum B C) A) (a := 0) (b := 2)
    (κ' := arrowTyping (projSort c B C) A) (a' := 0) (b' := 1) rfl rfl).mp hEκ,
    fun o => (key o).2, fun o ho u z => ⟨fun hr => ?_, fun hk => ?_⟩, fun o o' ho ho' e => ?_,
    fun k u z hk => ?_⟩
  · obtain ⟨y, hxy, hyz⟩ := (hrel o ho u z).mp (rE.mpr hr)
    obtain ⟨-, -, rfl⟩ := rι.mp hxy
    exact rh.mp hyz
  · refine rE.mp ((hrel o ho u z).mpr ⟨injTerm c u, ?_, rh.mpr hk⟩)
    rw [hkey0 o ho]
    exact rι.mpr ⟨rfl, hval hk, rfl⟩
  · exact hinj o o' ho ho' (Prod.ext ((hkey0 o ho).trans (hkey0 o' ho').symm) e)
  · obtain ⟨o, ho, hko⟩ := honto 0 k u (injTerm c u) z (rι.mpr ⟨rfl, hval hk, rfl⟩) (rh.mpr hk)
    exact ⟨o, ho, congrArg Prod.snd hko⟩

/-- **A copairing of the two restrictions of an arrow is that arrow split by tags** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #541, item 7: "the key-splitting
argument"; the brief of this step, (H1)): for a per-star arrow `h : B + C → A` between generated
types, selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂` then `h`, and a copairing `F`
of `E₁` and `E₂`: `F` is a per-star arrow `B + C → A` at the atoms of `h`, and `h` split by tags
under some key (`TagSplit`).

A copairing is the tagged sum of its operands (#534's `taggedJoin_of_copairOf`): each of its
stars has a tag and a source star in the operand on that side, whose relation it has at the
tagged inputs. Each operand is a restriction, whose stars are the stars of `h` that relate an
input under its tag (`restriction_keys`). The key of a star of `F` is its tag with the star of
`h` of its source star; it is injective and onto the pairs of a tag and a star of `h` that
relates an input under it, both correspondences being so. For every selected execution and every
copairing; no `HMGU`. -/
theorem tagSplit_of_copair_restrictions (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (h₁ : SelectedCompositeExecution a (injArrow false) h E₁)
    (h₂ : SelectedCompositeExecution a (injArrow true) h E₂)
    (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    PerStarArrow κ a b F ∧ ∃ key, TagSplit κ a b h F key := by
  obtain ⟨hE₁, rk₁, r₁, i₁, s₁⟩ := restriction_keys false ha hb hh h₁
  obtain ⟨hE₂, rk₂, r₂, i₂, s₂⟩ := restriction_keys true ha hb hh h₂
  -- the two restrictions, read as one family
  have rfam : ∀ (c : Bool) (o : Nat), Occurs (cond c E₂ E₁) o → ∀ u z,
      StarRelates (arrowTyping (projSort c B C) A) 0 1 (cond c E₂ E₁) o u z ↔
        StarRelates κ a b h (cond c rk₂ rk₁ o) (injTerm c u) z := fun c => by
    cases c
    · exact r₁
    · exact r₂
  have ifam : ∀ (c : Bool) (o o' : Nat), Occurs (cond c E₂ E₁) o → Occurs (cond c E₂ E₁) o' →
      cond c rk₂ rk₁ o = cond c rk₂ rk₁ o' → o = o' := fun c => by
    cases c
    · exact i₁
    · exact i₂
  have sfam : ∀ (c : Bool) (k : Nat) (u z : Term signature),
      StarRelates κ a b h k (injTerm c u) z →
      ∃ o, Occurs (cond c E₂ E₁) o ∧ cond c rk₂ rk₁ o = k := fun c => by
    cases c
    · exact s₁
    · exact s₂
  have hE₁' : PerStarArrow (arrowTyping B A) 0 1 E₁ := hE₁
  have hE₂' : PerStarArrow (arrowTyping C A) 0 1 E₂ := hE₂
  obtain ⟨src, hrelT, hinjT, hsurjT⟩ := taggedJoin_of_copairOf hE₁' hE₂' hF
  have hFp : PerStarArrow κ a b F :=
    (perStarArrow_typing (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) ha hb).mpr
      (copairOf_perStarArrow hE₁' hE₂' hF)
  have rF : ∀ {n : Nat} {x z : Term signature}, StarRelates κ a b F n x z ↔
      StarRelates (arrowTyping (.sum B C) A) 0 1 F n x z := fun {n x z} =>
    starRelates_typing ha hb n x z
  have hkey : ∀ {n : Nat} {c : Bool} {k : Nat},
      ((src n).1, cond (src n).1 rk₂ rk₁ (src n).2) = (c, k) →
      ∃ o, src n = (c, o) ∧ cond c rk₂ rk₁ o = k := fun {n c k} e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact ⟨(src n).2, Prod.ext e₁ rfl, e₁ ▸ e₂⟩
  refine ⟨hFp, fun n => ((src n).1, cond (src n).1 rk₂ rk₁ (src n).2),
    fun n c k hn e x z => ?_, fun n n' hn hn' e => ?_, fun c k u z hk => ?_⟩
  · obtain ⟨o, hs, rfl⟩ := hkey e
    obtain ⟨hocc, hiff⟩ := hrelT n c o hn hs
    refine rF.trans ((hiff x z).trans ⟨?_, ?_⟩)
    · rintro ⟨u, rfl, hu⟩
      exact ⟨⟨u, rfl⟩, (rfam c o hocc u z).mp hu⟩
    · rintro ⟨⟨u, rfl⟩, hk⟩
      exact ⟨u, rfl, (rfam c o hocc u z).mpr hk⟩
  · have e₀ : ((src n).1, cond (src n).1 rk₂ rk₁ (src n).2) =
        ((src n').1, cond (src n').1 rk₂ rk₁ (src n').2) := e
    rcases hs' : src n' with ⟨c, o'⟩
    rw [hs'] at e₀
    obtain ⟨o, hs, e'⟩ := hkey (c := c) (k := cond c rk₂ rk₁ o') e₀
    have ho := (hrelT n c o hn hs).1
    have ho' := (hrelT n' c o' hn' hs').1
    obtain rfl := ifam c o o' ho ho' e'
    exact hinjT n n' hn hn' (hs.trans hs'.symm)
  · obtain ⟨o, ho, hko⟩ := sfam c k u z hk
    obtain ⟨n, hn, hs⟩ := hsurjT c o ho
    refine ⟨n, hn, ?_⟩
    show ((src n).1, cond (src n).1 rk₂ rk₁ (src n).2) = (c, k)
    rw [hs]
    exact congrArg (Prod.mk c) hko

end Restriction

/-! ## The counting, from the keyed correspondence, for any window

As #526's counting step transports a window along a star of a context, and #534's restricts it
to a summand, a window at `B + C` is here read at the inputs under one tag: #541's window under a
tag (`CoproductJointContexts.taggedWindow`) of #534's restriction
(`CoproductContexts.summandWindow`). The lemmas take the keyed correspondence `TagSplit` and
nothing else of the two constellations: no execution and no typed pattern enters. -/

section Counting

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {h F : RawConstellation signature}
  {key : Nat → Bool × Nat} {W : Term signature → Term signature → Prop}

/-- **A key is a tag and a star that relates an input under it** (support; ledger S0.exec; the
brief of this step, (H1): "exactly when it relates an input under that tag"): if `F` is `h` split
by tags and is a per-star arrow between generated types, the key of each of its stars is a tag
and a star of `h` that relates some input under that tag: every star of a per-star arrow relates
some pair (`exists_starRelates_of_occurs`). With `TagSplit`'s third clause, the keys are exactly
those pairs. No choice. -/
theorem TagSplit.exists_relates (hT : TagSplit κ a b h F key) (hF : PerStarArrow κ a b F)
    {n : Nat} {c : Bool} {k : Nat} (hn : Occurs F n) (hk : key n = (c, k)) :
    ∃ u z, StarRelates κ a b h k (injTerm c u) z := by
  obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hF hn
  obtain ⟨⟨u, rfl⟩, hk'⟩ := (hT.1 n c k hn hk x z).mp hr
  exact ⟨u, z, hk'⟩

/-- **The counting step for a split by tags, star by star** (support; ledger S0.exec): a star of
`F` has a pair inside `W` iff its star of `h` has a pair inside `W` at an input under its tag.
For any window. No choice. -/
theorem starHits_tagSplit (hT : TagSplit κ a b h F key) {n : Nat} {c : Bool} {k : Nat}
    (hn : Occurs F n) (hk : key n = (c, k)) (W : Term signature → Term signature → Prop) :
    StarHits κ a b F W n ↔ StarHits κ a b h (taggedWindow c (summandWindow c W)) k := by
  constructor
  · rintro ⟨x, z, hW, hr⟩
    obtain ⟨⟨u, rfl⟩, hk'⟩ := (hT.1 n c k hn hk x z).mp hr
    exact ⟨injTerm c u, z, ⟨u, rfl, hW⟩, hk'⟩
  · rintro ⟨x, z, ⟨u, rfl, hW⟩, hr⟩
    exact ⟨injTerm c u, z, hW, (hT.1 n c k hn hk _ z).mpr ⟨⟨u, rfl⟩, hr⟩⟩

/-- **A star of `h` inside a window at an input under a tag is the source of a star of `F`
inside the window** (support; ledger S0.exec), keyed by that tag and that star. No choice. -/
theorem exists_starHits_tagSplit (hT : TagSplit κ a b h F key) {c : Bool} {k : Nat}
    (hk : StarHits κ a b h (taggedWindow c (summandWindow c W)) k) :
    ∃ n, Occurs F n ∧ key n = (c, k) ∧ StarHits κ a b F W n := by
  obtain ⟨x, z, ⟨u, rfl, -⟩, hr⟩ := id hk
  obtain ⟨n, hn, hkn⟩ := hT.2.2 c k u z hr
  exact ⟨n, hn, hkn, (starHits_tagSplit hT hn hkn W).mpr hk⟩

/-- **A star of an arrow out of a sum is inside a window at an input under some tag** (support;
ledger S0.sequent; the review of #541, item 7: "splitting preserves zero/nonzero"): for a
per-star arrow `h : B + C → A` between generated types, a star has a pair inside `W` iff, for
one of the two tags, it has a pair inside `W` at an input under that tag: a star relates values
only (`StarRelates.isValue`), and a value of a sum is `inl u` or `inr u` (`isValue_sum_inv`).
For any window. No choice. -/
theorem starHits_iff_exists_tag (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) {k : Nat} (W : Term signature → Term signature → Prop) :
    StarHits κ a b h W k ↔ ∃ c, StarHits κ a b h (taggedWindow c (summandWindow c W)) k := by
  constructor
  · rintro ⟨x, z, hW, hr⟩
    rcases isValue_sum_inv (hr.isValue ha hb hh.shape).1 with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
    · exact ⟨false, _, z, ⟨u, rfl, hW⟩, hr⟩
    · exact ⟨true, _, z, ⟨u, rfl, hW⟩, hr⟩
  · rintro ⟨c, x, z, ⟨u, rfl, hW⟩, hr⟩
    exact ⟨_, z, hW, hr⟩

/-- **The counting step for a split by tags: some star** (support; ledger S0.exec; the review of
#541, item 7: "splitting preserves zero/nonzero"): if `F` is `h` split by tags, `F` has a star
inside `W` iff `h` has one. For any window. No choice. -/
theorem hitOnce_tagSplit (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hT : TagSplit κ a b h F key)
    (W : Term signature → Term signature → Prop) :
    HitOnce κ a b F W ↔ HitOnce κ a b h W := by
  constructor
  · rintro ⟨n, hn⟩
    rcases hk : key n with ⟨c, k⟩
    exact ⟨k, (starHits_iff_exists_tag ha hb hh W).mpr
      ⟨c, (starHits_tagSplit hT hn.occurs hk W).mp hn⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ := (starHits_iff_exists_tag ha hb hh W).mp hk
    obtain ⟨n, -, -, hn⟩ := exists_starHits_tagSplit hT hc
    exact ⟨n, hn⟩

/-- **The counting step for a split by tags: two distinct stars** (support; ledger S0.exec; the
review of #541, item 7: "Multiple original hits cannot become fewer"; the brief of this step,
(H2): "F hits W twice iff h hits it twice, or one star of h hits it through both tags"): if `F`
is `h` split by tags, `F` has two distinct stars inside `W` iff `h` has two distinct stars inside
`W`, or one star of `h` is inside `W` at an input under `inl` and at an input under `inr`. Two
distinct stars of `F` have two distinct keys: two stars of `h`, or one star of `h` under the two
tags; and conversely. For any window. No choice: whether two indices are equal is decidable. -/
theorem hitTwice_tagSplit (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hT : TagSplit κ a b h F key)
    (W : Term signature → Term signature → Prop) :
    HitTwice κ a b F W ↔ HitTwice κ a b h W ∨
      ∃ k, StarHits κ a b h (taggedWindow false (summandWindow false W)) k ∧
        StarHits κ a b h (taggedWindow true (summandWindow true W)) k := by
  constructor
  · rintro ⟨n, n', hnn, hn, hn'⟩
    rcases hk : key n with ⟨c, k⟩
    rcases hk' : key n' with ⟨c', k'⟩
    have g := (starHits_tagSplit hT hn.occurs hk W).mp hn
    have g' := (starHits_tagSplit hT hn'.occurs hk' W).mp hn'
    by_cases hkk : k = k'
    · subst hkk
      have hcc : c ≠ c' := fun e =>
        hnn (hT.2.1 n n' hn.occurs hn'.occurs (hk.trans ((congrArg (fun c => (c, k)) e).trans
          hk'.symm)))
      cases c <;> cases c'
      · exact absurd rfl hcc
      · exact .inr ⟨k, g, g'⟩
      · exact .inr ⟨k, g', g⟩
      · exact absurd rfl hcc
    · exact .inl ⟨k, k', hkk, (starHits_iff_exists_tag ha hb hh W).mpr ⟨c, g⟩,
        (starHits_iff_exists_tag ha hb hh W).mpr ⟨c', g'⟩⟩
  · rintro (⟨k, k', hkk, hk, hk'⟩ | ⟨k, g, g'⟩)
    · obtain ⟨c, hc⟩ := (starHits_iff_exists_tag ha hb hh W).mp hk
      obtain ⟨c', hc'⟩ := (starHits_iff_exists_tag ha hb hh W).mp hk'
      obtain ⟨n, -, e, hn⟩ := exists_starHits_tagSplit hT hc
      obtain ⟨n', -, e', hn'⟩ := exists_starHits_tagSplit hT hc'
      exact ⟨n, n', fun en => hkk (Prod.mk.inj (e.symm.trans ((congrArg key en).trans e'))).2,
        hn, hn'⟩
    · obtain ⟨n, -, e, hn⟩ := exists_starHits_tagSplit hT g
      obtain ⟨n', -, e', hn'⟩ := exists_starHits_tagSplit hT g'
      exact ⟨n, n', fun en => absurd
        (Prod.mk.inj (e.symm.trans ((congrArg key en).trans e'))).1 (by decide), hn, hn'⟩

end Counting

/-! ## The criterion -/

section CriterionProofs

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {h F : RawConstellation signature}
  {key : Nat → Bool × Nat} {Γ : SortCtx genSignature} {W : Term signature}

/-- **Hitting a joint pattern through a tag, on windows** (support; ledger S0.sequent): the
specification's `StarHitsThroughTag` is #526's `StarHits` at the joint pattern's window, read at
the inputs under the tag. By definition, up to the name of the input. No choice. -/
theorem starHitsThroughTag_iff {c : Bool} {k : Nat} :
    StarHitsThroughTag κ a b h Γ W c k ↔
      StarHits κ a b h (taggedWindow c (summandWindow c (jointWindow Γ W))) k :=
  ⟨fun ⟨u, z, hi, hr⟩ => ⟨injTerm c u, z, ⟨u, rfl, hi⟩, hr⟩,
    fun ⟨_, z, ⟨u, e, hi⟩, hr⟩ => ⟨u, z, hi, e ▸ hr⟩⟩

/-- **A star that hits a joint pattern through a tag hits it** (support; ledger S0.sequent), at
its pair under the tag. No choice. -/
theorem StarHitsThroughTag.hits {c : Bool} {k : Nat} (hk : StarHitsThroughTag κ a b h Γ W c k) :
    StarHitsJointWindow κ a b h Γ W k :=
  let ⟨u, z, hi, hr⟩ := hk
  ⟨injTerm c u, z, hi, hr⟩

/-- **"Exactly one star, through both tags" is "one star through both tags, and no two distinct
stars"** (support; ledger S0.sequent): the obstruction `SoleStarThroughBothTags`, read on
`HitThroughBothTags` and `JointWindowHitTwice`. From the right: a star that hits the pattern and
is not the one that hits through both tags would be a second, and whether two indices are equal
is decidable. No choice. -/
theorem soleStarThroughBothTags_iff :
    SoleStarThroughBothTags κ a b h Γ W ↔
      HitThroughBothTags κ a b h Γ W ∧ ¬ JointWindowHitTwice κ a b h Γ W := by
  constructor
  · rintro ⟨k, f, t, sole⟩
    exact ⟨⟨k, f, t⟩, fun ⟨k₁, k₂, hkk, g₁, g₂⟩ => hkk ((sole k₁ g₁).trans (sole k₂ g₂).symm)⟩
  · rintro ⟨⟨k, f, t⟩, hno⟩
    exact ⟨k, f, t, fun k' g' => Decidable.byContradiction fun hne => hno ⟨k', k, hne, g', f.hits⟩⟩

/-- **The criterion's two forms agree** (support; ledger S0.sequent): "for no typed pattern
exactly one star of `h` hits it and hits it through both tags" (`EtaCriterion`) iff "every typed
pattern that one star of `h` hits through both tags is hit by two distinct stars of `h`"
(`EtaCriterionTwoStars`). From the second to the first with no case distinction; from the first
to the second by contradiction, which is where `Classical.choice` enters. -/
theorem etaCriterion_iff_twoStars : EtaCriterion κ a b h ↔ EtaCriterionTwoStars κ a b h := by
  constructor
  · intro hc A B C ha hb Γ W hW hB
    exact Classical.byContradiction fun hno =>
      hc A B C ha hb Γ W hW (soleStarThroughBothTags_iff.mpr ⟨hB, hno⟩)
  · intro h2 A B C ha hb Γ W hW hsole
    obtain ⟨hB, hno⟩ := soleStarThroughBothTags_iff.mp hsole
    exact hno (h2 A B C ha hb Γ W hW hB)

/-- **(H2), from the keyed correspondence** (support; ledger S0.exec; the brief of this step,
(H2)): if `F` is `h` split by tags, `h` a per-star arrow `B + C → A` between generated types,
then at every sort context `Γ` and every term `W`, some star of `F` hits `W` iff some star of `h`
does, and two distinct stars of `F` hit `W` iff two distinct stars of `h` do, or one star of `h`
hits `W` through both tags. `hitOnce_tagSplit` and `hitTwice_tagSplit` at the joint pattern's
window. The typing of `W` is not used. No choice. -/
theorem jointHits_tagSplit (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hT : TagSplit κ a b h F key) (Γ : SortCtx genSignature)
    (W : Term signature) :
    (JointWindowHit κ a b F Γ W ↔ JointWindowHit κ a b h Γ W) ∧
      (JointWindowHitTwice κ a b F Γ W ↔
        JointWindowHitTwice κ a b h Γ W ∨ HitThroughBothTags κ a b h Γ W) :=
  ⟨hitOnce_tagSplit ha hb hh hT (jointWindow Γ W),
    (hitTwice_tagSplit ha hb hh hT (jointWindow Γ W)).trans (or_congr Iff.rfl
      ⟨fun ⟨k, g, g'⟩ => ⟨k, starHitsThroughTag_iff.mpr g, starHitsThroughTag_iff.mpr g'⟩,
        fun ⟨k, g, g'⟩ => ⟨k, starHitsThroughTag_iff.mp g, starHitsThroughTag_iff.mp g'⟩⟩)⟩

/-- **(H3), from the keyed correspondence, in the positive form** (support; ledger S0.sequent;
the review of #541, item 7: "a direct exact eta criterion from the key-splitting argument"): if
`F` is `h` split by tags, `h` a per-star arrow `B + C → A` between generated types, then `h` and
`F` have the same capped hitting function on joint patterns iff every typed pattern of
`(B + C) × A` that one star of `h` hits through both tags is hit by two distinct stars of `h`
(`EtaCriterionTwoStars`). By (H2) at the typed patterns: "some star hits" agrees at every
pattern; and "two distinct stars of `F` hit" is "two distinct stars of `h` hit, or one star of
`h` hits through both tags", which is "two distinct stars of `h` hit" exactly when the second
alternative gives the first. It takes the keyed correspondence and no execution, so it applies
to a constellation written out by hand. No `HMGU`, and no choice. -/
theorem sameJointHitting_tagSplit_iff (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) (hT : TagSplit κ a b h F key) :
    SameJointHitting κ a b h F ↔ EtaCriterionTwoStars κ a b h := by
  constructor
  · intro hS A' B' C' ha' hb' Γ W hW hB
    exact (hS _ _ ha' hb' Γ W hW).2.mpr ((jointHits_tagSplit ha hb hh hT Γ W).2.mpr (.inr hB))
  · intro h2 S' A' ha' hb' Γ W hW
    obtain rfl : CaseSort.sum B C = S' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : A = A' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨c₁, c₂⟩ := jointHits_tagSplit ha hb hh hT Γ W
    refine ⟨c₁.symm, fun g => c₂.mpr (.inl g), fun g => ?_⟩
    rcases c₂.mp g with g' | hB
    · exact g'
    · exact h2 A B C ha hb Γ W hW hB

end CriterionProofs

/-! ## Existence, and (H1) to (H4), proved -/

/-- **Existence, proved: the restrictions exist under `HMGU`, and a copairing exists**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`etaCopairingsExist`): at the typing of the cut, the injection and `h` are per-star arrows
(`perStarArrow_cut`), which have a selected composite under `HMGU`, with or without stars
(`exists_selected_perStar`); the cut's atom is immaterial to a selected composite, by
definition. A copairing exists with no hypothesis (`exists_copairOf`). `HMGU` enters the first
clause only. -/
theorem etaCopairingsExist_holds : etaCopairingsExist := by
  intro κ a b A B C ha hb h hh
  refine ⟨fun hMGU => ?_, fun E₁ E₂ => exists_copairOf _ _ _⟩
  have ex : ∀ c : Bool, ∃ E, SelectedCompositeExecution a (injArrow c) h E := fun c =>
    let ⟨E, hE⟩ := exists_selected_perStar hMGU
      (κ := cutTyping (projSort c B C) (.sum B C) A) (a := 0) (b := 1) (c := 2) rfl rfl rfl
      (perStarArrow_cut c ha hb hh).1 (perStarArrow_cut c ha hb hh).2
    ⟨E, hE⟩
  exact ⟨ex false, ex true⟩

/-- **(H1), proved: the splitting of keys** (generated; ledger G1.comp, given S0.*, S1.syntax
and S1.wire; the statement `etaKeySplitting`): `tagSplit_of_copair_restrictions`, with
`TagSplit.exists_relates` for the clause that each key is a tag and a star of `h` that relates an
input under it. For every selected execution and every copairing; no `HMGU`. -/
theorem etaKeySplitting_holds : etaKeySplitting := by
  intro κ a b A B C ha hb h E₁ E₂ F hh h₁ h₂ hF
  obtain ⟨hFp, key, hT⟩ := tagSplit_of_copair_restrictions ha hb hh h₁ h₂ hF
  exact ⟨hFp, key, hT, fun n c k hn hk => hT.exists_relates hFp hn hk⟩

/-- **(H2), proved: the counting at a joint pattern** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the statement `etaCounting`): (H1), then `jointHits_tagSplit`. For every
selected execution and every copairing, at every sort context and every term; no `HMGU`. -/
theorem etaCounting_holds : etaCounting := by
  intro κ a b A B C ha hb h E₁ E₂ F hh h₁ h₂ hF Γ W
  obtain ⟨-, key, hT⟩ := tagSplit_of_copair_restrictions ha hb hh h₁ h₂ hF
  exact jointHits_tagSplit ha hb hh hT Γ W

/-- **(H3), proved: the exact η criterion for the capped hitting function on joint patterns**
(generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`etaCriterionJointHitting`): (H1), then `sameJointHitting_tagSplit_iff`, read in the brief's
wording through `etaCriterion_iff_twoStars`, which is the second clause. **The hand claim holds
as stated.** For every selected execution and every copairing; no `HMGU`. -/
theorem etaCriterionJointHitting_holds : etaCriterionJointHitting := by
  intro κ a b A B C ha hb h E₁ E₂ F hh h₁ h₂ hF
  obtain ⟨-, key, hT⟩ := tagSplit_of_copair_restrictions ha hb hh h₁ h₂ hF
  exact ⟨(sameJointHitting_tagSplit_iff ha hb hh hT).trans etaCriterion_iff_twoStars.symm,
    etaCriterion_iff_twoStars⟩

/-- **(H4), proved: η up to the one-hole contexts with pairing** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `etaPairingContextEquiv`).
- *Soundness*: the criterion gives `SameJointHitting h F`, by (H3), and that gives the
  equivalence in every context, `F` being a per-star arrow (H1): #537's
  `pairingContextSoundness_holds`. No hypothesis.
- *Completeness*: the equivalence in every context gives `SameJointHitting h F` under `HMGU`
  with an atom of sort `A × (B + C)` or `(B + C) × A`
  (`pairingContextCompletenessClosedEndpoints_holds`), and (H3) gives the criterion. No atom of
  sort `1`. -/
theorem etaPairingContextEquiv_holds : etaPairingContextEquiv := by
  intro κ a b A B C ha hb h E₁ E₂ F hh h₁ h₂ hF
  obtain ⟨hFp, key, hT⟩ := tagSplit_of_copair_restrictions ha hb hh h₁ h₂ hF
  have hiff := (sameJointHitting_tagSplit_iff ha hb hh hT).trans
    (etaCriterion_iff_twoStars (κ := κ) (a := a) (b := b) (h := h)).symm
  exact ⟨fun hc => pairingContextSoundness_holds κ a b (.sum B C) A ha hb h F hh hFp
      (hiff.mpr hc),
    fun hMGU d hd hPC => hiff.mp (pairingContextCompletenessClosedEndpoints_holds κ a b d
      (.sum B C) A ha hb hd h F hh hFp hMGU hPC)⟩

/-! ## The exact one-pattern restriction -/

section PatternRestriction

variable {A B C : CaseSort genSignature.Base}

/-- **The window of a typed joint pattern at generated types has a pair** (support; ledger
S0.pres; the description of #541: "no typed pattern at generated types has an empty window"):
every sort context over the generated types has a closed sorted substitution
(`exists_closedSorted_gen`), which sends a term of `T_{S × T}` to a value of `S × T`, a pair. No
choice. -/
theorem exists_jointWindow_of_inT {S T : CaseSort genSignature.Base} {Γ : SortCtx genSignature}
    {W : Term signature} (hW : InT genSignature Γ (.prod S T) W) :
    ∃ u z, jointWindow Γ W u z := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  obtain ⟨u, z, e, -, -⟩ := isValue_prod_inv (isValue_subst_of_closedSorted hθ hW)
  exact ⟨u, z, θ, hθ, e⟩

/-- **The restriction to a summand of a joint pattern whose input is a variable of the sum
sort** (support; ledger S0.pres; the review of #541, item 5: "when P is a variable of sum sort,
specialize it to the chosen tag of a fresh variable THROUGHOUT P and Q, preserving any shared
occurrences in Q"): for a variable `v` of sort `B + C` under `Γ` and a term `Q` of `T_A` under
`Γ`, in which `v` may occur, the window of `pair(v, Q)` restricted to the inputs under `inl`, or
`inr`, is the window of the typed pattern `pair(v, Q[v := inl v])`, or with `inr`, under the
context that sorts `v` at the summand and every other variable as `Γ` does. The substitution is
applied to both components, so an occurrence of `v` in `Q` stays tied to the input. A closed
sorted substitution for the new context is one for `Γ` with the tag put on its value at `v`, and
conversely. No unification, and no choice. -/
theorem summandWindow_jointWindow_var (c₀ : Bool) {Γ : SortCtx genSignature} {v : Nat}
    {Q : Term signature} (hv : Γ v = some (.sum B C)) (hQ : InT genSignature Γ A Q) :
    ∃ (Γ' : SortCtx genSignature) (W' : Term signature),
      InT genSignature Γ' (.prod (projSort c₀ B C) A) W' ∧
      ∀ u z, jointWindow Γ' W' u z ↔
        summandWindow c₀ (jointWindow Γ (pairTerm (.var v) Q)) u z := by
  have hΓ'v : (fun n => if n = v then some (projSort c₀ B C) else Γ n : SortCtx genSignature) v =
      some (projSort c₀ B C) := ite_eq_left rfl
  have hΓ'n : ∀ {n : Nat}, n ≠ v →
      (fun n => if n = v then some (projSort c₀ B C) else Γ n : SortCtx genSignature) n = Γ n :=
    fun hn => ite_eq_right hn
  have hvar : InT genSignature (fun n => if n = v then some (projSort c₀ B C) else Γ n)
      (projSort c₀ B C) (.var v) := .var ⟨hΓ'v, sortInhabited_gen _⟩
  refine ⟨fun n => if n = v then some (projSort c₀ B C) else Γ n,
    pairTerm (.var v) (Term.subst (fun n => if n = v then injTerm c₀ (.var v) else .var n) Q),
    .pair hvar (InTWith.subst hQ fun n s hn => ?_), fun u z => ?_⟩
  · by_cases hnv : n = v
    · subst hnv
      obtain rfl : CaseSort.sum B C = s := Option.some.inj (hv.symm.trans hn.1)
      rw [ite_eq_left rfl]
      exact (inTWith_injTerm_iff c₀).mpr hvar
    · rw [ite_eq_right hnv]
      exact .var ⟨(hΓ'n hnv).trans hn.1, hn.2⟩
  · show InstanceSet genSignature _ (pairTerm _ _) (pairTerm u z) ↔
      InstanceSet genSignature Γ (pairTerm (.var v) Q) (pairTerm (injTerm c₀ u) z)
    rw [instanceSet_pair_iff, instanceSet_pair_iff]
    constructor
    · rintro ⟨σ, hσ, rfl, rfl⟩
      refine ⟨fun n => Term.subst σ (if n = v then injTerm c₀ (.var v) else .var n),
        fun n s hn => ?_, ?_, (SourceDualDescent.subst_subst σ _ Q).symm⟩
      · show IsValue genSignature s
          (Term.subst σ (if n = v then injTerm c₀ (.var v) else .var n))
        by_cases hnv : n = v
        · subst hnv
          obtain rfl : CaseSort.sum B C = s := Option.some.inj (hv.symm.trans hn)
          rw [ite_eq_left rfl, subst_injTerm]
          exact (inTWith_injTerm_iff c₀).mpr (hσ n _ hΓ'v)
        · rw [ite_eq_right hnv]
          exact hσ n s ((hΓ'n hnv).trans hn)
      · show Term.subst σ (if v = v then injTerm c₀ (.var v) else .var v) = injTerm c₀ (σ v)
        rw [ite_eq_left rfl, subst_injTerm]
        rfl
    · rintro ⟨σ, hσ, hσv, rfl⟩
      have hσv' : σ v = injTerm c₀ u := hσv
      refine ⟨fun n => if n = v then u else σ n, fun n s hn => ?_, ite_eq_left rfl, ?_⟩
      · show IsValue genSignature s (if n = v then u else σ n)
        by_cases hnv : n = v
        · subst hnv
          obtain rfl : projSort c₀ B C = s := Option.some.inj (hΓ'v.symm.trans hn)
          rw [ite_eq_left rfl]
          exact (inTWith_injTerm_iff c₀).mp (hσv' ▸ hσ n _ hv)
        · rw [ite_eq_right hnv]
          exact hσ n s ((hΓ'n hnv).symm.trans hn)
      · rw [SourceDualDescent.subst_subst]
        refine Term.subst_congr_hasVar _ _ fun n _ => ?_
        show Term.subst (fun n => if n = v then u else σ n)
          (if n = v then injTerm c₀ (.var v) else .var n) = σ n
        by_cases hnv : n = v
        · subst hnv
          rw [ite_eq_left rfl, subst_injTerm, hσv']
          exact congrArg (injTerm c₀) (ite_eq_left rfl)
        · rw [ite_eq_right hnv]
          exact ite_eq_right hnv

/-- **The restriction to a summand of a pair of typed patterns, where it has a pair** (support;
ledger S0.pres; the review of #541, item 5: "decomposing W into pair(P,Q) … constructor cases
use tag inversion"): for `P` of `T_{B + C}` and `Q` of `T_A` under one context, if the window of
`pair(P, Q)` restricted to a summand has a pair, it is the window of one typed pattern of the
summand's product. By the three forms of a typed pattern at a sum: a variable
(`summandWindow_jointWindow_var`); `inl P₀`, whose restriction to `inl` is the window of
`pair(P₀, Q)` and to `inr` is empty (#541's `jointWindow_injTerm`,
`summandWindow_taggedWindow`); and `inr P₀`, the other way. The hypothesis that the restriction
has a pair is used in the two cases where the tags differ, and only there. No choice. -/
theorem summandWindow_jointWindow_pair (c₀ : Bool) {Γ : SortCtx genSignature}
    {P Q : Term signature} (hP : InT genSignature Γ (.sum B C) P) (hQ : InT genSignature Γ A Q)
    (hne : ∃ u z, summandWindow c₀ (jointWindow Γ (pairTerm P Q)) u z) :
    ∃ (Γ' : SortCtx genSignature) (W' : Term signature),
      InT genSignature Γ' (.prod (projSort c₀ B C) A) W' ∧
      ∀ u z, jointWindow Γ' W' u z ↔ summandWindow c₀ (jointWindow Γ (pairTerm P Q)) u z := by
  have tagged : ∀ (c : Bool) {P₀ : Term signature}, P = injTerm c P₀ →
      InT genSignature Γ (projSort c B C) P₀ →
      ∃ (Γ' : SortCtx genSignature) (W' : Term signature),
        InT genSignature Γ' (.prod (projSort c₀ B C) A) W' ∧
        ∀ u z, jointWindow Γ' W' u z ↔
          summandWindow c₀ (jointWindow Γ (pairTerm P Q)) u z := by
    rintro c P₀ rfl hP₀
    have hiff : ∀ u z, summandWindow c₀ (jointWindow Γ (pairTerm (injTerm c P₀) Q)) u z ↔
        c₀ = c ∧ jointWindow Γ (pairTerm P₀ Q) u z := fun u z => by
      rw [jointWindow_injTerm]
      exact summandWindow_taggedWindow c c₀ _ u z
    obtain ⟨u, z, huz⟩ := hne
    obtain ⟨rfl, -⟩ := (hiff u z).mp huz
    exact ⟨Γ, pairTerm P₀ Q, .pair hP₀ hQ, fun u z =>
      ⟨fun hw => (hiff u z).mpr ⟨rfl, hw⟩, fun hw => ((hiff u z).mp hw).2⟩⟩
  have hP' := hP
  unfold InT at hP'
  cases hP' with
  | var hv => exact summandWindow_jointWindow_var c₀ hv.1 hQ
  | inl hb => exact tagged false rfl hb
  | inr hc => exact tagged true rfl hc

/-- **The exact one-pattern restriction, proved** (generated; ledger G1.comp, given S0.*; the
statement `summandPatternRestriction`). A typed joint pattern has the window of a pair of typed
patterns under one context, a variable of the product sort being the generic pair (#537's
`exists_pair_of_jointPattern`): "a whole-product variable first reduces to independent typed
component variables". Where the restriction has a pair, `summandWindow_jointWindow_pair` gives
the pattern; and a typed pattern's window has a pair (`exists_jointWindow_of_inT`), which is the
converse. So #541's two-point property is sharpened to "one typed pattern's window" exactly
where the restriction is not empty. No `HMGU`, and no choice. -/
theorem summandPatternRestriction_holds : summandPatternRestriction := by
  intro A B C c₀ Γ W hW
  constructor
  · intro hne
    obtain ⟨Γ₁, P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
    have hfun : jointWindow Γ W = jointWindow Γ₁ (pairTerm P Q) :=
      funext fun x => funext fun z => propext (hiff x z)
    rw [hfun] at hne ⊢
    exact summandWindow_jointWindow_pair c₀ hP hQ hne
  · rintro ⟨Γ', W', hW', hiff⟩
    obtain ⟨u, z, huz⟩ := exists_jointWindow_of_inT hW'
    exact ⟨u, z, (hiff u z).mp huz⟩

end PatternRestriction

/-! ## The second part: is any generated type terminal? -/

/-- **The notion, read at the known case, proved** (calibration; ledger G1.comp, given S0.* and
S1.syntax; the statement `terminalForReadsUnit`): #529's `toUnitArrow_terminal_at`, clause for
clause. -/
theorem terminalForReadsUnit_holds : terminalForReadsUnit :=
  fun _ _ _ _ ha ht =>
    ⟨toUnitArrow, (toUnitArrow_terminal_at ha ht).1, (toUnitArrow_terminal_at ha ht).2⟩

/-- **Between any two generated types there are two per-star arrows that are not `≃_c`, proved**
(generated; ledger G1.comp, given S0.*; the statement `perStarArrowsApart`). The witnesses, at
`v` the standard value of `T`:
- the constant arrow `x ↦ v`, a case-defined arrow (#534's
  `CoproductContexts.caseArrow_constArrow_at`), so R_c-shaped with a star and a per-star arrow
  (`perStarArrow_of_rcShaped`);
- its star taken twice, the split of the guards `x` and `x` (`perStarArrow_groundSplit`): its
  two stars relate the standard value of `A` to `v` (`starRelates_groundSplit_iff`), so its
  splits are ill-shaped (`not_splitsWellShaped_of_starRelates`).

An R_c-shaped arrow with a star is not `≃_c` to an arrow with ill-shaped splits, which fails
every test (#526's `not_equivC_of_rcShaped_of_not_splitsWellShaped`). No context, no execution
and no `HMGU`. -/
theorem perStarArrowsApart_holds : perStarArrowsApart := by
  intro κ a t A T ha ht
  have hv := isValue_genValue T
  have hX : InT genSignature (genericCtx A) A X := inT_genericPoint (sortInhabited_gen A)
  have hvT : InT genSignature (genericCtx A) T (genValue T) :=
    InTWith.mono (fun _ _ h => h.elim) hv
  have hc : CaseArrow κ a t (constArrow (genValue T)) :=
    caseArrow_constArrow_at (d := genValue) isValue_genValue ha ht hv
  have hD : PerStarArrow κ a t (groundSplit [X, X] fun _ => genValue T) :=
    perStarArrow_groundSplit ha ht fun c hc' => by
      obtain rfl : c = X := by
        rcases List.mem_cons.mp hc' with h | h
        · exact h
        · exact List.mem_singleton.mp h
      exact ⟨_, hX, hvT⟩
  obtain ⟨σ, hσ, hσ0⟩ :=
    (instanceSet_genericPoint_iff (sortInhabited_gen A) _).mpr (isValue_genValue A)
  have rel : ∀ k, k < 2 → StarRelates κ a t (groundSplit [X, X] fun _ => genValue T) k
      (genValue A) (genValue T) := fun k hk => by
    have hk' : ([X, X] : List (Term signature))[k]? = some X := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rfl
      · rfl
    exact (starRelates_groundSplit_iff ha ht hk' hX hvT _ _).mpr
      ⟨σ, hσ, hσ0, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) σ⟩
  exact ⟨_, _, perStarArrow_of_rcShaped ha hc.1.toRcShaped, hD,
    not_equivC_of_rcShaped_of_not_splitsWellShaped ha ht hc.1.toRcShaped
      (exists_occurs_of_rcShaped hc.1.toRcShaped)
      (not_splitsWellShaped_of_starRelates ha hD (by decide : (0 : Nat) ≠ 1)
        (rel 0 (by decide)) (rel 1 (by decide)))⟩

/-- **No generated type is terminal for the per-star arrows up to a relation inside `≃_c`**
(support; ledger S0.interface): if `R` relates only constellations that are `≃_c`, an arrow to
which every per-star arrow `1 → T` is related by `R` would be `≃_c` to two per-star arrows that
are not `≃_c` (`perStarArrowsApart_holds`, at the fixed typing of the arrows `1 → T`), `≃_c`
being symmetric and transitive (`EquivC.symm`, `EquivC.trans`). No `HMGU`. -/
theorem not_terminalFor_perStar_of_inside_equivC
    {R : (Nat → Option (CaseSort genSignature.Base)) → Nat → Nat →
      RawConstellation signature → RawConstellation signature → Prop}
    (hR : ∀ κ a b F F', R κ a b F F' → EquivC (arrowLocation κ a b) F F')
    (T : CaseSort genSignature.Base) : ¬ TerminalFor PerStarArrow R T := by
  intro hT
  obtain ⟨f, -, hf⟩ := hT (arrowTyping .one T) 0 1 .one rfl rfl
  obtain ⟨g₁, g₂, hg₁, hg₂, hne⟩ := perStarArrowsApart_holds (arrowTyping .one T) 0 1 .one T rfl
    rfl
  exact hne ((hR _ _ _ _ _ (hf g₁ hg₁)).trans (hR _ _ _ _ _ (hf g₂ hg₂)).symm)

/-- **No generated type is terminal for the per-star arrows, proved** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the statement `noTerminalPerStar`): the three
relations lie inside `≃_c`: `≃_c` itself; `ContextEquiv`, whose first clause it is; and
`PairingContextEquiv`, inside `ContextEquiv` (#537's `pairingContextGreatest_holds`, clause 3).
Then `not_terminalFor_perStar_of_inside_equivC`. No `HMGU`: no context has to exist. -/
theorem noTerminalPerStar_holds : noTerminalPerStar := fun T =>
  ⟨not_terminalFor_perStar_of_inside_equivC (fun _ _ _ _ _ h => h) T,
    not_terminalFor_perStar_of_inside_equivC (fun _ _ _ _ _ h => h.1) T,
    not_terminalFor_perStar_of_inside_equivC
      (fun κ a b F F' h => ((pairingContextGreatest_holds κ).2.2.1 a b F F' h).1) T⟩

/-- **The generic constant and the split constant, from `2`, are `≃_c` and not
context-equivalent, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the statement `constantSplitApart`).
1. *Case-defined, and `≃_c`*: #534's `CoproductContexts.caseArrow_constArrow_at` and #529's
   `caseArrow_groundSplit_values`, carried to the typing (`caseArrow_arrowTyping_iff`); the two
   relate every value of `2` to `v` and nothing else
   (`CoproductContexts.arrowRel_constArrow_at`), and D1-b for case-defined arrows gives `≃_c`
   (`equivC_iff_arrowRel_arrowTyping`).
2. *Not the same capped hitting function*: at the window of the variable of `2` and of the
   closed pattern `v`, the split constant's stars at `0` and at `1` have the pairs `(inl ⋆, v)`
   and `(inr ⋆, v)` (`starRelates_groundSplit_iff`), and the constant arrow has one star
   (`twoRayStar_isSome`).
3. *Under `HMGU`, not context-equivalent*: #537's reading with closed endpoints
   (`contextEquivIffSameHittingClosedEndpoints_holds`), which asks no atom of sort `1`; and not
   `PairingContextEquiv`, which lies inside (`pairingContextGreatest_holds`, clause 3). -/
theorem constantSplitApart_holds : constantSplitApart := by
  intro κ a t T v ha ht hv
  have hc : CaseArrow κ a t (constArrow v) :=
    caseArrow_constArrow_at (d := genValue) isValue_genValue ha ht hv
  obtain ⟨hs₀, hrel⟩ := caseArrow_groundSplit_values (A := Fixtures.two) (B := T)
    (u := fun _ => v) fun _ _ => hv
  have hs : CaseArrow κ a t (groundSplit (genValues Fixtures.two) fun _ => v) :=
    (caseArrow_arrowTyping_iff ha ht).mpr hs₀
  have heq : EquivC (arrowLocation κ a t) (constArrow v)
      (groundSplit (genValues Fixtures.two) fun _ => v) := by
    rw [arrowLocation_arrowTyping ha ht]
    exact (equivC_iff_arrowRel_arrowTyping ((caseArrow_arrowTyping_iff ha ht).mp hc) hs₀).mpr
      fun x y => (arrowRel_constArrow_at (κ := arrowTyping Fixtures.two T) (a := 0) (b := 1)
        (sortInhabited_gen _) rfl rfl hv x y).trans (hrel x y).symm
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hX : InT genSignature (genericCtx Fixtures.two) Fixtures.two X :=
    inT_genericPoint (sortInhabited_gen _)
  have hQ : InT genSignature (fun _ => none) T v := isValue_iff_inT_none.mp hv
  have star : ∀ {k : Nat} {c : Term signature}, (genValues Fixtures.two)[k]? = some c →
      IsValue genSignature Fixtures.two c →
      StarRelates κ a t (groundSplit (genValues Fixtures.two) fun _ => v) k c v :=
    fun hk hcv => (starRelates_groundSplit_iff ha ht hk (isValue_iff_inT_none.mp hcv) hQ _ _).mpr
      ⟨fun y => .var y, (fun _ _ h => by cases h),
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hcv) _,
        LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) _⟩
  have inst : ∀ {c : Term signature}, IsValue genSignature Fixtures.two c →
      InstanceSet genSignature (genericCtx Fixtures.two) X c := fun hcv =>
    (instanceSet_genericPoint_iff (sortInhabited_gen _) _).mpr hcv
  have hnS : ¬ SameHitting κ a t (constArrow v)
      (groundSplit (genValues Fixtures.two) fun _ => v) := fun hS => by
    obtain ⟨k, k', hkk, ⟨_, _, _, _, r⟩, ⟨_, _, _, _, r'⟩⟩ :=
      (hS _ _ ha ht _ X _ v hX hQ).2.mpr
        ⟨0, 1, by decide,
          ⟨_, _, inst hl, (instanceSet_value_iff hv).mpr rfl, star (k := 0) rfl hl⟩,
          ⟨_, _, inst hr, (instanceSet_value_iff hv).mpr rfl, star (k := 1) rfl hr⟩⟩
    exact hkk ((twoRayStar_isSome r.occurs).trans (twoRayStar_isSome r'.occurs).symm)
  refine ⟨⟨hc, hs, heq⟩, hnS, fun hMGU => ?_⟩
  have hnC : ¬ ContextEquiv κ a t (constArrow v)
      (groundSplit (genValues Fixtures.two) fun _ => v) := fun hC =>
    hnS ((contextEquivIffSameHittingClosedEndpoints_holds hMGU κ a t _ _ ha ht _ _
      (perStarArrow_of_rcShaped ha hc.1.toRcShaped)
      (perStarArrow_of_rcShaped ha hs.1.toRcShaped)).mp hC)
  exact ⟨hnC, fun hP => hnC ((pairingContextGreatest_holds κ).2.2.1 a t _ _ hP)⟩

end CoproductEta

end TranscendentalSyntax.MLL.CaseTyped
