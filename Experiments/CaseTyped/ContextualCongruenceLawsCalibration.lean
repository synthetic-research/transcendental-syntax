import Experiments.CaseTyped.ContextualCongruenceLaws
import Experiments.CaseTyped.ContextProbe

/-!
# R_c⁺: the contextual congruence of per-star arrows, the laws' calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #526 asks
for after the contextual congruence track, beside its follow-ups
(`CaseTyped.ContextualCongruenceLaws`): fixtures on named constellations, each a theorem here,
proved from that module and from the track's (`CaseTyped.ContextualCongruenceProofs`). A fixture
about composites states what holds of every selected execution apart from the existence of one.
Nothing imports this module.

**What it proves.**
- *The track's third fixture, as an instance of the masked-branch lemma*
  (`calContainedBranch_masked`; the review's item 8): at `2 → 1`, `(R, R, T)` and `(R, R)`, `R`
  the generic star and `T` the star at `l`, are per-star arrows with the same capped hitting
  function and are context-equivalent, by `contextEquiv_of_maskedBranch`: every pair of `T` is a
  pair of each `R`.
- *The unit arrow with no star, one star and two* (`calUnit_none`, `calUnit_one`, `calUnit_two`;
  item 8): the three cases of `unit_arrow_cases`, on the empty constellation, on
  `[+i(⋆), −o(⋆)]` and on that star twice. The first passes the point `[−i(⋆)]` and is no member;
  the second is a member of `⊢ 1^⊥, 1`; the third has ill-shaped splits and fails every test.
  They are pairwise not `≃_c` (`calUnit_not_equivC`), while against the point each has exactly
  one shadow class (`calUnit_shadowCount`): the shadow count does not tell them apart there.
- *A nonempty incompatible selected join* (`calIncompatibleJoin`; items 3 and 8):
  `[+i(⋆), −o(l)] : 1 → 2` then `[+i(r), −o(⋆)] : 2 → 1`, each with a star and with no compatible
  pair. Every selected composite, and every ordinary one, is the empty constellation; one exists,
  with no `HMGU`; and every further selected composite with a per-star arrow on its right is
  empty by absorption. Ordinary composition with an empty intermediate need not be empty (#512's
  counts).
- *Sorted anti-unification* (`calAntiUnify_diagonal`, `calAntiUnify_antiDiagonal`,
  `calAntiUnify_sorts`; item 2). At `2 × 2`, the least typed pattern of `(l, l)` and `(r, r)` is
  `(x, x)`, whose instances are those two; that of `(l, r)` and `(r, l)` is `(x, y)` with two
  distinct variables, whose instances are all four values. At `(1 + 2) × (1 + (1 + 2))`, one
  pair of terms that disagrees at both components gives two distinct variables, the sorts being
  different, and one variable at `(1 + 2) × (1 + 2)`. The first two are stated as the term that
  `antiUnify` computes and, for every anti-unifier, as its instance set. The third is stated as
  the terms that `antiUnify` computes and by the instance that tells them apart, the mixed pair;
  the full instance sets are not characterised there.
- *The pair of the product-context note, on its rectangle side* (`calIdentityLR_threePoints`,
  with `calIdentityLR_sameHitting` and `calIdentityLR_pointCover`; item 9). At `2 → 2`, `F`, the
  identity star with the star `l ↦ r` (`calIdentityLR`), and `F′`, the three stars `l ↦ l`,
  `l ↦ r` and `r ↦ r` (`calThreePoints`), have the same capped hitting function, so they are
  context-equivalent (T6). `F′` covers `F`, and `F` does not cover `F′`: they do not cover each
  other, so covering does not give this equivalence. **The brief of this step asks to state that
  neither covers the other; that is false in one direction**, and the theorem states what holds.
  Both have ill-shaped splits.
- *The class counts on the generic star twice and three times*
  (`calRepeatedGeneric_classCounts`, `calRepeatedGeneric_flatClassCounts`,
  `calRepeatedGeneric_flatIdentity`; item 9). `(R, R)` and `(R, R, R)` at `2 → 1` are
  context-equivalent (T5). #502's anchored class count is `2` against `3` at every value of `2`,
  and #514's flat anchored class count is `2` against `3` at every pair of every case-defined
  context: both separate them. The shadow count against a point is one for both, each fails
  every test, and `ContextOK` holds of neither: none of these separates them.

**Source contract.**
- The review of #526 (review 6164129859), quoted in each docstring.
  - Item 8: "Add a general masked-branch lemma (T relation contained in two distinct existing
    stars), and explicit unit 0/1/2 and nonempty incompatible selected-join calibration if
    desired."
  - Item 2: "Recommend explicit diagonal-vs-antidiagonal and different-sort disagreement
    calibration later; avoid claiming a unique syntactic normal form or a general syntactic
    MGU."
  - Item 9: "The product-context note 7357204609 supplies an abstract-model candidate
    F={x→x,l→r}, F'={l→l,l→r,r→r}: same rectangle hits, different diagonal hits. Formalize
    SameHitting and a separating paired context once per-star pairing … is proved. Do NOT assert
    general pairing congruence, arbitrary joint-pattern closure or exact class counts from C1."
  - Item 9: "Prove independence/scope of these premises and compare to the finer class-count
    observers."
- The brief of this step (porter C1B, wave 6 of #58's C3 programme): the fixtures and their
  wording.
- The product-context note, #58 record 7357204609, ll. 25–29: "A smallest separated pair. `F`:
  the identity star `x ↦ x`, with the star `l ↦ r`. `F′`: the three stars `l ↦ l`, `l ↦ r` and
  `r ↦ r`. Both are ill-split, and every context by composition gives one verdict on both."
- The C1 note, #58 record 7355264998, l. 18: "The observation: the pole alone … The class counts
  of #502 and #514 are finer observations, and stay outside." HD4b and HD4c, #58 record
  7327782545, ll. 13 and 21, for the two counts (`CaseTyped.AnchoredProbes`,
  `CaseTyped.ContextProbe`).
- The statement of the track's third fixture, `Fixtures.fixtureContainedBranch`
  (`CaseTyped.ContextualCongruence`).

**What is not claimed.**
- Anything beyond these instances. No identity type, quotient type, higher structure or category,
  and nothing about univalence.
- Anything with pairing in the contexts. The note separates `F` from `F′` by a context with a
  pairing; only the rectangle side is here, and no pairing congruence or closure of joint
  patterns is asserted.
- A normal form of anti-unifiers, or a most general unifier: the T1 fixtures compare instance
  sets, and name the term that `antiUnify` computes without calling it the only one.
- That a class count is a test of the pole, or part of context equivalence: the counts are
  compared with it, and enter no definition. No count is derived from the track's theorems.
- A new pole, observation or execution; no existing statement changes.

**Choices made here.**
- *The fixtures are theorems of this module*, on constellations that it writes out, with no
  statement module between: the review asks for calibrations of theorems already stated.
- *The third fixture's constellations* are those of `Fixtures.fixtureContainedBranch`, and the
  theorem states that fixture's first four clauses, in its orientation.
- *The unit arrows* are the empty constellation, `oneStarArrow ⋆ ⋆` and
  `groundSplit [⋆, ⋆] fun _ => ⋆`; "none, one, several" is read at the window `(⋆, ⋆)`, as
  `unit_arrow_cases` states it.
- *The incompatible join* is small: one closed star on each side, `l` against `r` at `2`. Its
  existence clause needs no `HMGU`, through H3c's class count for closed tables.
- *The two sorts* of the third T1 fixture are `1 + 2` and `1 + (1 + 2)`, two distinct types that
  share two values with different heads, `inl ⋆` and `inr (inl ⋆)`.
- *"The least typed pattern"* is read as: an anti-unifier (`IsAntiUnifier`), and what every
  anti-unifier's instances are.
- *The pair's constellations* are tables (`rowTable`), since `F′` gives the guard `l` two
  outputs. `F`'s identity star has the variable `X`.
- *"Neither covers the other"* is replaced by what holds: one cover, and not the other.
- *Existence* in the pair's fixture is stated for left and for right contexts.
- *The flat count* is stated for every case-defined context and every relocations of a
  composite; the identity is the instance that shows the statement is not vacuous.

**Choice.** Ten of the 35 public declarations use `Classical.choice`: `calContainedBranch_masked`,
through `contextEquiv_of_maskedBranch`; `calUnit_none`, `calUnit_one`, `calUnit_two` and
`calUnit_not_equivC`, through D1-a and IC6 (a member is R_c-shaped and has a star) and
`unit_arrow_cases`; `calIncompatibleJoin`, through the selected execution;
`calIdentityLR_threePoints`, through T6 and existence; and the three theorems on the generic
star, through T5 and the flat probe. The other 25 use `propext` and `Quot.sound` at most:
`calUnit_shadowCount`, the three T1 fixtures, `calIdentityLR_sameHitting`,
`calIdentityLR_pointCover`, the data and every support lemma.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Calibration,
proved: `calContainedBranch_masked` and `calIncompatibleJoin` (G1.comp, given S0.* and S1.wire);
the five theorems on the unit arrows (G1.eqc, given S0.*); the three T1 fixtures (G1.rel, given
S0.*), with their data `calWide` and `calWider` (S0.sorts); `calIdentityLR_sameHitting` and
`calIdentityLR_pointCover` (G1.comp, given S0.*) and `calIdentityLR_threePoints` (G1.comp, given
S0.*, S1.wire and L.hMGU), with their data `calIdentityLR` and `calThreePoints` (G1.comp);
`calRepeatedGeneric_classCounts`, `calRepeatedGeneric_flatClassCounts` and
`calRepeatedGeneric_flatIdentity` (G1.rel, given S0.* and S1.wire). Support, proved:
`starRelates_genericStar_iff`, `perStarArrow_constSplit`, `perStarArrow_unitTwice`,
`admitsInput_unit_of_occurs`, `admitsInput_genericSplit_iff` and the four lemmas on the pair's
stars (S0.sequent); `closedSorted_ctxVW`, `instanceSet_pairVV_iff`, `instanceSet_pairVW_iff`,
`instanceSet_pairVars_mix` and `antiUnify_pairVars_mix` (S0.pres);
`anchoredClassCount_genericSplit` (S0.psh).

**Imports.** `CaseTyped.ContextualCongruenceLaws`, for the masked-branch lemma and the track's
follow-ups; through it `CaseTyped.ContextualCongruenceProofs` (`perStarArrow_groundSplit`,
`starRelates_groundSplit_iff`, `StarRelates.isValue`, `unit_arrow_cases`, T1, T5 and T6),
`CaseTyped.Exactness` (`inT_genericPoint`, `genericCtx`, `isValue_sum_inv`),
`CaseTyped.PointBiorthogonals` (`Fixtures.pairVV`, `Fixtures.pairVW`, `Fixtures.ctxVW`,
`Fixtures.twoTwo`, `pairTerm_inj`), `CaseTyped.CutDischarge` (`ClosedRows`, `TableCompatible`,
`cutTableClassesComplete_holds`, `isSelectedExecution_iff_eq_empty`), `CaseTyped.AnchoredProbes`
(`shadowClassCount_probe_one`, `anchoredInputProbe_count`), `CaseTyped.Members`
(`rcShaped_of_arrowSequent`) and `CaseTyped.Composition` (`caseArrow_idArrow`,
`arrowRel_idArrow`). `CaseTyped.ContextProbe`, for the flat anchored class count
(`FlatAnchoredClassCount`, `flatAnchoredClassCount_iff_anchoredClassCount`,
`contextOK_iff_flatAnchoredClassCount`). It is a calibration module: it imports no other
calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Generic stars with a closed output -/

section GenericStars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {dom : List (Term signature)} {d : Term signature}

/-- **A generic star with a closed output relates every value of its input sort to that output**
(support; ledger S0.sequent): in a split of typed patterns, the star at `k` whose guard is the
variable `X` and whose output `u X` is a closed value of `B` relates `x` to `z` iff `x` is a value
of `A` and `z = u X` (`starRelates_groundSplit_iff`, the variable sorted at `A` by the generic
point's context). At any generated types. -/
theorem starRelates_genericStar_iff (ha : κ a = some A) (hb : κ b = some B)
    {u : Term signature → Term signature} {k : Nat} (hk : dom[k]? = some X)
    (hd : IsValue genSignature B (u X)) (x z : Term signature) :
    StarRelates κ a b (groundSplit dom u) k x z ↔ IsValue genSignature A x ∧ z = u X := by
  rw [starRelates_groundSplit_iff ha hb hk (inT_genericPoint (sortInhabited_gen A))
    (InTWith.mono (fun _ _ h => h.elim) hd)]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨hσ 0 A (ite_eq_left rfl),
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) σ⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨fun n => if n = 0 then x else .var n, fun n s hn => ?_, ite_eq_left rfl,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) _⟩
    have hn' : (if n = 0 then some A else none) = some s := hn
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at hn'
      cases hn'
      show IsValue genSignature A (if n = 0 then x else .var n)
      rw [ite_eq_left h0]
      exact hx
    · rw [ite_eq_right h0] at hn'
      cases hn'

/-- **A split of generic and closed guards with one closed output is a per-star arrow** (support;
ledger S0.sequent): each guard the variable `X` or a closed value of `A`, and every output the one
closed value `d` of `B` (`perStarArrow_groundSplit`). Whatever the number of its stars, and with
guards that may repeat or overlap. -/
theorem perStarArrow_constSplit (ha : κ a = some A) (hb : κ b = some B)
    (hdom : ∀ c ∈ dom, c = X ∨ IsValue genSignature A c) (hd : IsValue genSignature B d) :
    PerStarArrow κ a b (groundSplit dom fun _ => d) :=
  perStarArrow_groundSplit ha hb fun c hc => by
    rcases hdom c hc with rfl | hv
    · exact ⟨genericCtx A, inT_genericPoint (sortInhabited_gen A),
        InTWith.mono (fun _ _ h => h.elim) hd⟩
    · exact ⟨fun _ => none, isValue_iff_inT_none.mp hv, isValue_iff_inT_none.mp hd⟩

private theorem mem_twoGeneric : ∀ c ∈ [X, X], c = X := fun c hc => by
  rcases List.mem_cons.mp hc with h | h
  · exact h
  · exact List.mem_singleton.mp h

end GenericStars

/-! ## The track's third fixture, as an instance of the masked-branch lemma -/

section MaskedBranch

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **The track's third fixture, as an instance of the masked-branch lemma** (calibration; ledger
G1.comp, given S0.* and S1.wire; the review of #526, item 8: "contained branch (R,R,T) vs (R,R)
same hitting despite different guard sets and actual branch support … Add a general masked-branch
lemma"; the brief of this step: "The third fixture of #526 becomes its instance"): at `2 → 1`,
with `R = [+i(w), −o(⋆)]` the generic star and `T = [+i(l), −o(⋆)]`, the constellations `(R, R, T)`
and `(R, R)` are per-star arrows with the same capped hitting function, and are
context-equivalent: the first four clauses of `Fixtures.fixtureContainedBranch`, from
`contextEquiv_of_maskedBranch`. `(R, R, T)` is `(R, R)` with `T` at the index `2`, and every pair
that `T` relates is a value of `2` with `⋆`, which each of the two stars `R` relates
(`starRelates_genericStar_iff`). The fixture's other clauses, that `T` is a star of the first only
and that the guards differ, are `Fixtures.fixtureContainedBranch_holds`'s. For every selected
execution of each side; that composites exist is `contextCompositesExist_holds`, under `HMGU`
where both factors have a star. -/
theorem calContainedBranch_masked (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) ∧
      PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) ∧
      SameHitting κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) ∧
      ContextEquiv κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_twoGeneric c hc)) hv
  have h3 : PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => by
      rcases List.mem_cons.mp hc with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton.mp h]
          exact .inr (.inl .unit)) hv
  obtain ⟨-, h₂, h₃⟩ := contextEquiv_of_maskedBranch ha hb h2 h3
    (t := groundStar (inlTerm unitTerm) unitTerm) (n := 2) (k₁ := 0) (k₂ := 1) rfl
    (fun m => by
      match m with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | m + 3 => rfl)
    (by decide) fun x z h => by
      obtain ⟨hx, hz⟩ := h.isValue ha hb h3.shape
      rw [eq_unitTerm_of_isValue_one hz]
      exact ⟨(starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) rfl hv x unitTerm).mpr
          ⟨hx, rfl⟩,
        (starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) rfl hv x unitTerm).mpr
          ⟨hx, rfl⟩⟩
  exact ⟨h3, h2, h₃.symm, h₂⟩

end MaskedBranch

/-! ## The unit arrow with no star, one star and two

The three cases that `unit_arrow_cases` distinguishes, each on a named constellation at `1 → 1`:
the empty constellation, the one star `[+i(⋆), −o(⋆)]`, and that star twice. No execution enters
these statements. -/

section UnitArrows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u : Nat}

/-- **The star `[+i(⋆), −o(⋆)]` twice is a per-star arrow `1 → 1`** (support; ledger
S0.sequent). -/
theorem perStarArrow_unitTwice (hu : κ u = some .one) :
    PerStarArrow κ u u (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) :=
  perStarArrow_groundSplit hu hu fun c hc => by
    have hc' : c = unitTerm := by
      rcases List.mem_cons.mp hc with h | h
      · exact h
      · exact List.mem_singleton.mp h
    rw [hc']
    exact ⟨fun _ => none, InTWith.unit, InTWith.unit⟩

/-- **Every star of a per-star arrow `1 → 1` admits `⋆`** (support; ledger S0.sequent): it relates
some pair of values of `1` (`exists_starRelates_of_occurs`), and `⋆` is the only one. -/
theorem admitsInput_unit_of_occurs {E : RawConstellation signature} (hu : κ u = some .one)
    (hE : PerStarArrow κ u u E) {o : Nat} (ho : Occurs E o) :
    AdmitsInput genSignature (arrowLocation κ u u) (rootSite 0) E unitTerm o := by
  obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hE ho
  have hx := eq_unitTerm_of_isValue_one (hr.isValue hu hu hE.shape).1
  rw [hx] at hr
  exact hr.admitsInput hE.shape

/-- **The unit arrow with no star** (calibration; ledger G1.eqc, given S0.*; the review of #526,
item 8: "explicit unit 0/1/2 … calibration"; item 6: "empty passes a typed point test, exactly
one is a member, many fail every test"): the empty constellation is a per-star arrow `1 → 1`
with no star inside the window `(⋆, ⋆)`, the first case of `unit_arrow_cases`. It passes the
point `[−i(⋆)]` (`psh_empty_point`), and it is no member of `⊢ 1^⊥, 1`, a member being R_c-shaped
and so having a star. -/
theorem calUnit_none (hu : κ u = some .one) :
    PerStarArrow κ u u (emptyConstellation signature) ∧
      ¬ HitOnce κ u u (emptyConstellation signature) (pointWindow unitTerm unitTerm) ∧
      PSh (arrowLocation κ u u) (emptyConstellation signature) (point (rootSite 0) unitTerm) ∧
      ¬ arrowSequent κ u u (emptyConstellation signature) :=
  ⟨perStarArrow_emptyConstellation, fun ⟨o, ho⟩ => not_occurs_empty signature o ho.occurs,
    (psh_empty_point hu InTWith.unit).2, fun hm => by
      obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped (rcShaped_of_arrowSequent hu hu hm)
      exact not_occurs_empty signature k hk⟩

/-- **The unit arrow with one star** (calibration; ledger G1.eqc, given S0.*; the review of #526,
item 8, with item 6): `[+i(⋆), −o(⋆)]` is a per-star arrow `1 → 1` with a star, and no two
distinct stars, inside the window `(⋆, ⋆)`; so it is a member of `⊢ 1^⊥, 1`, the second case of
`unit_arrow_cases`. -/
theorem calUnit_one (hu : κ u = some .one) :
    PerStarArrow κ u u (oneStarArrow unitTerm unitTerm) ∧
      HitOnce κ u u (oneStarArrow unitTerm unitTerm) (pointWindow unitTerm unitTerm) ∧
      ¬ HitTwice κ u u (oneStarArrow unitTerm unitTerm) (pointWindow unitTerm unitTerm) ∧
      arrowSequent κ u u (oneStarArrow unitTerm unitTerm) := by
  have hE : PerStarArrow κ u u (oneStarArrow unitTerm unitTerm) :=
    perStarArrow_oneStarArrow (Γ := fun _ => none) hu hu InTWith.unit InTWith.unit
  have h1 : HitOnce κ u u (oneStarArrow unitTerm unitTerm) (pointWindow unitTerm unitTerm) :=
    ⟨0, (starHits_unit_iff hu hE).mpr (occurs_oneStarArrow.mpr rfl)⟩
  have h2 : ¬ HitTwice κ u u (oneStarArrow unitTerm unitTerm) (pointWindow unitTerm unitTerm) :=
    fun ⟨o, o', hoo, ho, ho'⟩ => hoo ((occurs_oneStarArrow.mp ho.occurs).trans
      (occurs_oneStarArrow.mp ho'.occurs).symm)
  exact ⟨hE, h1, h2, (unit_arrow_cases hu hE).2.1 h1 h2⟩

/-- **The unit arrow with two stars** (calibration; ledger G1.eqc, given S0.*; the review of #526,
item 8, with item 6): `[+i(⋆), −o(⋆)]` twice is a per-star arrow `1 → 1` with two distinct stars
inside the window `(⋆, ⋆)`; so its splits are ill-shaped, the third case of `unit_arrow_cases`,
and it fails every test (`not_psh_of_not_splitsWellShaped`). -/
theorem calUnit_two (hu : κ u = some .one) :
    PerStarArrow κ u u (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) ∧
      HitTwice κ u u (groundSplit [unitTerm, unitTerm] fun _ => unitTerm)
        (pointWindow unitTerm unitTerm) ∧
      ¬ SplitsWellShaped (arrowLocation κ u u)
        (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) ∧
      ∀ T, ¬ PSh (arrowLocation κ u u) (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) T := by
  have hE := perStarArrow_unitTwice hu
  have h2 : HitTwice κ u u (groundSplit [unitTerm, unitTerm] fun _ => unitTerm)
      (pointWindow unitTerm unitTerm) :=
    ⟨0, 1, by decide, (starHits_unit_iff hu hE).mpr (occurs_groundSplit.mpr (by decide)),
      (starHits_unit_iff hu hE).mpr (occurs_groundSplit.mpr (by decide))⟩
  have hsw := (unit_arrow_cases hu hE).2.2 h2
  exact ⟨hE, h2, hsw, fun _ => not_psh_of_not_splitsWellShaped hsw⟩

/-- **One shadow class against the point, with no star, one or two** (calibration; ledger G1.eqc,
given S0.*; the review of #526, item 9: "not newly derived identity or multiplicity from the
shadow pole alone"): against the point `[−i(⋆)]` at `⊢ 1^⊥, 1`, the correct saturated diagrams
form exactly one shadow class for each of the three unit arrows: the point alone for the empty
constellation (`psh_empty_point`), and one class of anchored diagrams however many stars admit
`⋆` (`shadowClassCount_probe_one`). So the count clause of `P_sh` does not tell the three apart
at this test. The two-star arrow fails it by the universe clause (`calUnit_two`); the empty
constellation passes it (`calUnit_none`). No choice. -/
theorem calUnit_shadowCount (hu : κ u = some .one) :
    ShadowClassCount (arrowLocation κ u u) (emptyConstellation signature)
        (point (rootSite 0) unitTerm) 1 ∧
      ShadowClassCount (arrowLocation κ u u) (oneStarArrow unitTerm unitTerm)
        (point (rootSite 0) unitTerm) 1 ∧
      ShadowClassCount (arrowLocation κ u u) (groundSplit [unitTerm, unitTerm] fun _ => unitTerm)
        (point (rootSite 0) unitTerm) 1 := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have hct : (arrowLocation κ u u).IsCaseTyped (rootSite 0) :=
    ⟨.one, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans hu⟩
  have h1 : PerStarArrow κ u u (oneStarArrow unitTerm unitTerm) :=
    perStarArrow_oneStarArrow (Γ := fun _ => none) hu hu InTWith.unit InTWith.unit
  have h2 := perStarArrow_unitTwice hu
  exact ⟨(psh_empty_point hu hv).2.2,
    shadowClassCount_probe_one rootSite_zero_ne_one hct h1.shape h1.typed (InTWith.plainTerm hv)
      (ground_of_isValue hv) (admitsInput_unit_of_occurs hu h1 (occurs_oneStarArrow.mpr rfl)),
    shadowClassCount_probe_one rootSite_zero_ne_one hct h2.shape h2.typed (InTWith.plainTerm hv)
      (ground_of_isValue hv)
      (admitsInput_unit_of_occurs hu h2 (o := 0) (occurs_groundSplit.mpr (by decide)))⟩

/-- **The three unit arrows are pairwise not `≃_c`** (calibration; ledger G1.eqc, given S0.*; the
review of #526, item 6: "Membership preservation and the empty nonmember proof keep all three
distinct"): the empty constellation, the one star and the two stars at `1 → 1` have none, one and
several stars inside the window `(⋆, ⋆)`, and two per-star arrows `1 → 1` that are `≃_c` have none,
one or several alike (`sameHitsAt_unit_of_equivC`). -/
theorem calUnit_not_equivC (hu : κ u = some .one) :
    ¬ EquivC (arrowLocation κ u u) (emptyConstellation signature)
        (oneStarArrow unitTerm unitTerm) ∧
      ¬ EquivC (arrowLocation κ u u) (oneStarArrow unitTerm unitTerm)
        (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) ∧
      ¬ EquivC (arrowLocation κ u u) (emptyConstellation signature)
        (groundSplit [unitTerm, unitTerm] fun _ => unitTerm) := by
  obtain ⟨h0, n0, -, -⟩ := calUnit_none hu
  obtain ⟨h1, o1, n1, -⟩ := calUnit_one hu
  obtain ⟨h2, t2, -, -⟩ := calUnit_two hu
  have o2 : HitOnce κ u u (groundSplit [unitTerm, unitTerm] fun _ => unitTerm)
      (pointWindow unitTerm unitTerm) :=
    let ⟨o, _, _, ho, _⟩ := t2
    ⟨o, ho⟩
  exact ⟨fun h => n0 ((sameHitsAt_unit_of_equivC hu h0 h1 h).1.mpr o1),
    fun h => n1 ((sameHitsAt_unit_of_equivC hu h1 h2 h).2.mpr t2),
    fun h => n0 ((sameHitsAt_unit_of_equivC hu h0 h2 h).1.mpr o2)⟩

end UnitArrows

/-! ## A nonempty incompatible selected join -/

section IncompatibleJoin

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a : Nat}

/-- **Two per-star arrows with a star each and no compatible pair** (calibration; ledger G1.comp,
given S0.* and S1.wire; the review of #526, item 8: "explicit … nonempty incompatible
selected-join calibration"; item 3: "nonempty incompatible factors are allowed to have no output
occurrence"): `f = [+i(⋆), −o(l)] : 1 → 2` and `g = [+i(r), −o(⋆)] : 2 → 1`, with `l = inl ⋆` and
`r = inr ⋆`.
- Each is a per-star arrow with a star.
- No star of `f` relates a value to one that a star of `g` relates on: `f`'s outputs are `l`, and
  `g` admits `r` alone.
- *Every execution*: every selected composite of `f` then `g` is the empty constellation
  (`selected_eq_empty_iff`), and so is every ordinary composite, the two having the same
  composites (`selected_perStar_cases`): this emptiness is not empty absorption.
- *Existence, apart*: a selected composite exists, with no `HMGU`. The two arrows are the closed
  tables `[(⋆, l)]` and `[(r, ⋆)]`, whose correct saturated diagrams are the compatible pairs'
  (`cutTableClassesComplete_holds`), of which there is none; so the empty constellation is a
  selected execution (`isSelectedExecution_iff_eq_empty`).
- *A further context composes by absorption*: every selected composite of (a selected composite of
  `f` then `g`) then a per-star `h : 1 → C` is the empty constellation, by empty absorption
  (`selected_perStar_cases`), whether or not `h` has a star. So the track's two-sided contexts use
  the selected execution's second clause even where all three arrows have a star. -/
theorem calIncompatibleJoin (hu : κ u = some .one) (ha : κ a = some Fixtures.two) :
    PerStarArrow κ u a (oneStarArrow unitTerm (inlTerm unitTerm)) ∧
      PerStarArrow κ a u (oneStarArrow (inrTerm unitTerm) unitTerm) ∧
      (∃ k, Occurs (oneStarArrow unitTerm (inlTerm unitTerm)) k) ∧
      (∃ j, Occurs (oneStarArrow (inrTerm unitTerm) unitTerm) j) ∧
      (∀ k j x y z, StarRelates κ u a (oneStarArrow unitTerm (inlTerm unitTerm)) k x y →
        ¬ StarRelates κ a u (oneStarArrow (inrTerm unitTerm) unitTerm) j y z) ∧
      (∀ E, SelectedCompositeExecution a (oneStarArrow unitTerm (inlTerm unitTerm))
        (oneStarArrow (inrTerm unitTerm) unitTerm) E → E = emptyConstellation signature) ∧
      (∀ E, CompositeExecution a (oneStarArrow unitTerm (inlTerm unitTerm))
        (oneStarArrow (inrTerm unitTerm) unitTerm) E → E = emptyConstellation signature) ∧
      (∃ E, SelectedCompositeExecution a (oneStarArrow unitTerm (inlTerm unitTerm))
        (oneStarArrow (inrTerm unitTerm) unitTerm) E) ∧
      ∀ (c : Nat) (C : CaseSort genSignature.Base) (h E₁ E : RawConstellation signature),
        κ c = some C → PerStarArrow κ u c h →
        SelectedCompositeExecution a (oneStarArrow unitTerm (inlTerm unitTerm))
          (oneStarArrow (inrTerm unitTerm) unitTerm) E₁ →
        SelectedCompositeExecution u E₁ h E → E = emptyConstellation signature := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hf : PerStarArrow κ u a (oneStarArrow unitTerm (inlTerm unitTerm)) :=
    perStarArrow_oneStarArrow hu ha (isValue_iff_inT_none.mp hv) (isValue_iff_inT_none.mp hl)
  have hg : PerStarArrow κ a u (oneStarArrow (inrTerm unitTerm) unitTerm) :=
    perStarArrow_oneStarArrow ha hu (isValue_iff_inT_none.mp hr) (isValue_iff_inT_none.mp hv)
  have hfne : ∃ k, Occurs (oneStarArrow unitTerm (inlTerm unitTerm)) k :=
    ⟨0, occurs_oneStarArrow.mpr rfl⟩
  have hgne : ∃ j, Occurs (oneStarArrow (inrTerm unitTerm) unitTerm) j :=
    ⟨0, occurs_oneStarArrow.mpr rfl⟩
  have hno : ∀ k j x y z, StarRelates κ u a (oneStarArrow unitTerm (inlTerm unitTerm)) k x y →
      ¬ StarRelates κ a u (oneStarArrow (inrTerm unitTerm) unitTerm) j y z := by
    intro k j x y z hxy hyz
    obtain ⟨-, σ, -, -, hy⟩ := (starRelates_oneStarArrow_iff hu ha (isValue_iff_inT_none.mp hv)
      (isValue_iff_inT_none.mp hl) x y).mp hxy
    obtain ⟨-, τ, -, hy', -⟩ := (starRelates_oneStarArrow_iff ha hu (isValue_iff_inT_none.mp hr)
      (isValue_iff_inT_none.mp hv) y z).mp hyz
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hl)] at hy
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hr)] at hy'
    exact inlTerm_ne_inrTerm (hy.trans hy'.symm)
  have hsel : ∀ E, SelectedCompositeExecution a (oneStarArrow unitTerm (inlTerm unitTerm))
      (oneStarArrow (inrTerm unitTerm) unitTerm) E → E = emptyConstellation signature :=
    fun E hE => (selected_eq_empty_iff hu ha hu hf hg hE).mpr hno
  refine ⟨hf, hg, hfne, hgne, hno, hsel,
    fun E hE => hsel E (((selected_perStar_cases hf hg).1 ⟨hfne, hgne⟩ E).mpr hE), ?_,
    fun c C h E₁ E _ hh hE₁ hE => ?_⟩
  · -- existence, with no `HMGU`: the two arrows are closed tables with no compatible pair
    have hF : ClosedRows [(unitTerm, inlTerm unitTerm)] := by
      intro r hr'
      rw [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨InTWith.plainTerm hv, ground_of_isValue hv⟩,
        ⟨InTWith.plainTerm hl, ground_of_isValue hl⟩⟩
    have hG : ClosedRows [(inrTerm unitTerm, unitTerm)] := by
      intro r hr'
      rw [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨InTWith.plainTerm hr, ground_of_isValue hr⟩,
        ⟨InTWith.plainTerm hv, ground_of_isValue hv⟩⟩
    have hnc : ∀ k j, ¬ TableCompatible [(unitTerm, inlTerm unitTerm)]
        [(inrTerm unitTerm, unitTerm)] k j := by
      rintro k j ⟨r, r', hk, hj, he⟩
      have h1 := List.mem_singleton.mp (List.mem_of_getElem? hk)
      have h2 := List.mem_singleton.mp (List.mem_of_getElem? hj)
      subst h1 h2
      exact inlTerm_ne_inrTerm he
    obtain ⟨D, -, -, hcov⟩ := cutTableClassesComplete_holds a LocalisedStellar.rootOut
      LocalisedStellar.rootIn _ _ compositeRelocations_root hF hG (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
    have hemp : IsSelectedExecution DualD (cutSites (.negAtom a) (2, []) (3, []))
        (compositeUnion a LocalisedStellar.rootOut LocalisedStellar.rootIn
          (rowTable [(unitTerm, inlTerm unitTerm)]) (rowTable [(inrTerm unitTerm, unitTerm)]))
        (emptyConstellation signature) :=
      (isSelectedExecution_iff_eq_empty fun δ hδ _ => by
        obtain ⟨q, -⟩ := hcov δ hδ
        exact hnc _ _ q.2).mpr rfl
    exact ⟨_, _, _, compositeRelocations_root, hemp⟩
  · rw [hsel E₁ hE₁] at hE
    exact ((selected_perStar_cases (a := u) perStarArrow_emptyConstellation hh).2
      (.inl (not_occurs_empty signature)) E).mp hE

end IncompatibleJoin

/-! ## Sorted anti-unification at the diagonal, at the anti-diagonal and at two sorts

T1's pattern, `antiUnify`, names a variable by the sort and the ordered pair of the two values
that disagree. So one ordered pair at one sort gives one variable, the reversed pair another, and
the same pair at another sort a third. Each case is read twice: as the term that `antiUnify`
computes, and, for every anti-unifier, as its instance set, which does not depend on the term
(`IsAntiUnifier.instanceSet_iff`). -/

section AntiUnifiers

/-- **A closed sorted substitution for the context of `v` and `w`** (support; ledger S0.pres): a
value of `σ` at each of the two variables that `Fixtures.ctxVW σ` sorts. -/
theorem closedSorted_ctxVW {σ : CaseSort genSignature.Base} {θ : Nat → Term signature}
    (h0 : IsValue genSignature σ (θ 0)) (h1 : IsValue genSignature σ (θ 1)) :
    ClosedSorted genSignature (Fixtures.ctxVW σ) θ := by
  intro y s hy
  by_cases hle : y ≤ 1
  · rw [Fixtures.ctxVW, ite_eq_left hle] at hy
    cases hy
    match y, hle with
    | 0, _ => exact h0
    | 1, _ => exact h1
  · rw [Fixtures.ctxVW, ite_eq_right hle] at hy
    cases hy

/-- **The instances of `pair(v, v)`** (support; ledger S0.pres): at `σ × σ`, the pairs `(c, c)` of
a value `c` of `σ`, the diagonal. -/
theorem instanceSet_pairVV_iff (σ : CaseSort genSignature.Base) (w : Term signature) :
    InstanceSet genSignature (Fixtures.ctxVW σ) Fixtures.pairVV w ↔
      ∃ c, IsValue genSignature σ c ∧ w = pairTerm c c := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ 0, hθ 0 σ (Fixtures.ctxVW_zero σ), subst_pairTerm θ _ _⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun _ => c, closedSorted_ctxVW hc hc, subst_pairTerm _ _ _⟩

/-- **The instances of `pair(v, w)`** (support; ledger S0.pres): at `σ × σ`, every pair of two
values of `σ`. -/
theorem instanceSet_pairVW_iff (σ : CaseSort genSignature.Base) (w : Term signature) :
    InstanceSet genSignature (Fixtures.ctxVW σ) Fixtures.pairVW w ↔
      ∃ c d, IsValue genSignature σ c ∧ IsValue genSignature σ d ∧ w = pairTerm c d := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ 0, θ 1, hθ 0 σ (Fixtures.ctxVW_zero σ), hθ 1 σ (Fixtures.ctxVW_one σ),
      subst_pairTerm θ _ _⟩
  · rintro ⟨c, d, hc, hd, rfl⟩
    refine ⟨fun y => if y = 0 then c else d, closedSorted_ctxVW ?_ ?_, subst_pairTerm _ _ _⟩
    · show IsValue genSignature σ (if (0 : Nat) = 0 then c else d)
      rw [ite_eq_left rfl]
      exact hc
    · show IsValue genSignature σ (if (1 : Nat) = 0 then c else d)
      rw [ite_eq_right (by decide)]
      exact hd

/-- **A pair of two distinct variables has the mixed pairs as instances** (support; ledger
S0.pres): for two closed sorted substitutions `θ` and `θ'` of one context, `(θ x, θ' y)` is an
instance of `pair(x, y)` when `x ≠ y`: the substitution that follows `θ'` at `y` and `θ`
elsewhere is closed and sorted. The sorts of `x` and `y` are not asked. -/
theorem instanceSet_pairVars_mix {Γ : SortCtx genSignature} {x y : Nat} (hxy : x ≠ y)
    {θ θ' : Nat → Term signature} (hθ : ClosedSorted genSignature Γ θ)
    (hθ' : ClosedSorted genSignature Γ θ') :
    InstanceSet genSignature Γ (pairTerm (.var x) (.var y)) (pairTerm (θ x) (θ' y)) := by
  refine ⟨fun n => if n = y then θ' n else θ n, fun n s hn => ?_, ?_⟩
  · show IsValue genSignature s (if n = y then θ' n else θ n)
    by_cases h : n = y
    · rw [ite_eq_left h]
      exact hθ' n s hn
    · rw [ite_eq_right h]
      exact hθ n s hn
  · rw [subst_pairTerm]
    show pairTerm (if x = y then θ' x else θ x) (if y = y then θ' y else θ y) = _
    rw [ite_eq_right hxy, ite_eq_left rfl]

/-- **Where T1's pattern at a product is two distinct variables, the mixed pairs are its
instances** (support; ledger S0.pres): if `antiUnify` sends `(u₁, u₂)` and `(v₁, v₂)`, values of
`s × s'`, to `pair(x, y)` with `x ≠ y`, then, under a context for which that term is an
anti-unifier of the two (`isAntiUnifier_antiUnify`), `(u₁, v₂)` and `(v₁, u₂)` are instances of
it: T1's two substitutions, mixed (`instanceSet_pairVars_mix`). The two components are then
independent. No choice. -/
theorem antiUnify_pairVars_mix {s s' : CaseSort genSignature.Base}
    {u₁ v₁ u₂ v₂ : Term signature} (hu₁ : IsValue genSignature s u₁)
    (hv₁ : IsValue genSignature s v₁) (hu₂ : IsValue genSignature s' u₂)
    (hv₂ : IsValue genSignature s' v₂) {x y : Nat} (hxy : x ≠ y)
    (he : antiUnify (.prod s s') (pairTerm u₁ u₂) (pairTerm v₁ v₂) =
      pairTerm (.var x) (.var y)) :
    ∃ Γ, IsAntiUnifier (.prod s s') (pairTerm u₁ u₂) (pairTerm v₁ v₂) Γ
        (pairTerm (.var x) (.var y)) ∧
      InstanceSet genSignature Γ (pairTerm (.var x) (.var y)) (pairTerm u₁ v₂) ∧
      InstanceSet genSignature Γ (pairTerm (.var x) (.var y)) (pairTerm v₁ u₂) := by
  obtain ⟨Γ, hAU, θ, θ', hθ, hθ', e, e', -, -⟩ :=
    isAntiUnifier_antiUnify (InTWith.pair hu₁ hu₂ : IsValue genSignature (.prod s s') _)
      (InTWith.pair hv₁ hv₂ : IsValue genSignature (.prod s s') _)
  rw [he] at hAU e e'
  rw [subst_pairTerm] at e e'
  obtain ⟨a₁, a₂⟩ := pairTerm_inj e
  obtain ⟨b₁, b₂⟩ := pairTerm_inj e'
  have a₁' : θ x = u₁ := a₁
  have a₂' : θ y = u₂ := a₂
  have b₁' : θ' x = v₁ := b₁
  have b₂' : θ' y = v₂ := b₂
  refine ⟨Γ, hAU, ?_, ?_⟩
  · have h := instanceSet_pairVars_mix hxy hθ hθ'
    rw [a₁', b₂'] at h
    exact h
  · have h := instanceSet_pairVars_mix hxy hθ' hθ
    rw [b₁', a₂'] at h
    exact h

/-- **T1 at the diagonal of `2 × 2`: `(x, x)`** (calibration; ledger G1.rel, given S0.*; the
review of #526, item 2: "for (l,l) and (r,r) the least typed pattern is (x,x), not (x,y) …
Recommend explicit diagonal-vs-antidiagonal … calibration later"): for the values `(l, l)` and
`(r, r)` of `2 × 2`,
- `antiUnify` gives `pair(x, x)`, `x` the variable of the disagreement `(l, r)` at `2`, twice;
- `pair(v, v)`, `v` the variable `0`, is an anti-unifier too (`Fixtures.pairVV`, under
  `Fixtures.ctxVW`): the name of the variable is free;
- every anti-unifier of the two, under any context, has exactly `(l, l)` and `(r, r)` as
  instances.

So the least typed pattern of the two is `(x, x)` up to its instance set, which is the diagonal;
`(l, r)` is not an instance. No normal form is claimed: the first two clauses give two
anti-unifiers that are different terms. No `HMGU`, and no choice. -/
theorem calAntiUnify_diagonal :
    antiUnify Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) =
      pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm))) ∧
    IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVV ∧
    ∀ (Γ : SortCtx genSignature) (ℓ : Term signature),
      IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) Γ ℓ →
      ∀ w, InstanceSet genSignature Γ ℓ w ↔
        (w = pairTerm (inlTerm unitTerm) (inlTerm unitTerm) ∨
          w = pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  -- the instances of `pair(v, v)` at `2 × 2`: the two diagonal values
  have hVV : ∀ w, InstanceSet genSignature (Fixtures.ctxVW Fixtures.two) Fixtures.pairVV w ↔
      (w = pairTerm (inlTerm unitTerm) (inlTerm unitTerm) ∨
        w = pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) := by
    intro w
    rw [instanceSet_pairVV_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases isValue_sum_inv hc with ⟨c', rfl, hc'⟩ | ⟨c', rfl, hc'⟩
      · rw [eq_unitTerm_of_isValue_one hc']
        exact .inl rfl
      · rw [eq_unitTerm_of_isValue_one hc']
        exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, hl, rfl⟩
      · exact ⟨_, hr, rfl⟩
  have hAU : IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVV :=
    ⟨Fixtures.inT_pairVV Fixtures.two, (hVV _).mpr (.inl rfl), (hVV _).mpr (.inr rfl),
      fun Δ t _ h₁ h₂ w hw => by
        rcases (hVV w).mp hw with rfl | rfl
        · exact h₁
        · exact h₂⟩
  exact ⟨rfl, hAU, fun Γ ℓ h w => (h.instanceSet_iff hAU w).trans (hVV w)⟩

/-- **T1 at the anti-diagonal of `2 × 2`: `(x, y)`** (calibration; ledger G1.rel, given S0.*; the
review of #526, item 2: "Equal ordered disagreements reuse a variable, whereas reversed or
differently sorted disagreements do not collide … Recommend explicit diagonal-vs-antidiagonal …
calibration later"; the brief of this step: "that of (l, r) and (r, l) is not the same pattern.
Say what it is"): for the values `(l, r)` and `(r, l)` of `2 × 2`,
- `antiUnify` gives `pair(x, y)`, `x` the variable of the disagreement `(l, r)` at `2` and `y`
  that of the reversed disagreement `(r, l)`;
- `x ≠ y`: a variable stands for one ordered pair (`disagreementVar_inj`);
- `pair(v, w)`, of the variables `0` and `1`, is an anti-unifier too (`Fixtures.pairVW`);
- every anti-unifier of the two, under any context, has every value of `2 × 2` as an instance,
  and nothing else: the least typed pattern is the generic pair, and it contains the diagonal;
- `pair(v, v)` is not an anti-unifier of `(l, r)` and `(r, l)`, having neither as an instance;
  and `pair(v, w)` is not one of `(l, l)` and `(r, r)`, its instance `(l, r)` being outside
  `pair(v, v)`.

So the anti-diagonal's least typed pattern is `(x, y)`, with all four values, where the
diagonal's is `(x, x)`, with two: no typed pattern has exactly the anti-diagonal as instances.
Up to instance sets only; no normal form and no most general unifier is claimed. No `HMGU`, and
no choice. -/
theorem calAntiUnify_antiDiagonal :
    antiUnify Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
        (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) =
      pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm))) ∧
    disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm) ≠
      disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) ∧
    IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVW ∧
    (∀ (Γ : SortCtx genSignature) (ℓ : Term signature),
      IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
        (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) Γ ℓ →
      ∀ w, InstanceSet genSignature Γ ℓ w ↔ IsValue genSignature Fixtures.twoTwo w) ∧
    ¬ IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVV ∧
    ¬ IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVW := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hne : disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm) ≠
      disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) :=
    fun h => inlTerm_ne_inrTerm (disagreementVar_inj hl hr hr hl h).2.1
  have he : antiUnify (.prod Fixtures.two Fixtures.two)
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) =
      pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm))) := rfl
  obtain ⟨Γ₀, hAU₀, hll, hrr⟩ := antiUnify_pairVars_mix hl hr hr hl hne he
  -- every value of `2 × 2` is an instance of T1's pattern
  have hall : ∀ w, IsValue genSignature Fixtures.twoTwo w → InstanceSet genSignature Γ₀
      (pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm)))) w := by
    intro w hw
    obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv hw
    rcases isValue_sum_inv hc with ⟨c', rfl, hc'⟩ | ⟨c', rfl, hc'⟩ <;>
      rcases isValue_sum_inv hd with ⟨d', rfl, hd'⟩ | ⟨d', rfl, hd'⟩ <;>
      rw [eq_unitTerm_of_isValue_one hc', eq_unitTerm_of_isValue_one hd']
    · exact hll
    · exact hAU₀.2.1
    · exact hAU₀.2.2.1
    · exact hrr
  have hVW : IsAntiUnifier Fixtures.twoTwo (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) (Fixtures.ctxVW Fixtures.two)
      Fixtures.pairVW :=
    ⟨Fixtures.inT_pairVW Fixtures.two, (instanceSet_pairVW_iff _ _).mpr ⟨_, _, hl, hr, rfl⟩,
      (instanceSet_pairVW_iff _ _).mpr ⟨_, _, hr, hl, rfl⟩,
      fun Δ t ht h₁ h₂ w hw => hAU₀.2.2.2 Δ t ht h₁ h₂ w
        (hall w (isValue_of_instanceSet (Fixtures.inT_pairVW Fixtures.two) hw))⟩
  refine ⟨rfl, hne, hVW, fun Γ ℓ h w => ⟨isValue_of_instanceSet h.1,
    fun hw => (h.instanceSet_iff hAU₀ w).mpr (hall w hw)⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, -, e⟩ := (instanceSet_pairVV_iff _ _).mp h.2.1
    obtain ⟨e₁, e₂⟩ := pairTerm_inj e
    exact inlTerm_ne_inrTerm (e₁.trans e₂.symm)
  · have hlr : InstanceSet genSignature (Fixtures.ctxVW Fixtures.two) Fixtures.pairVW
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) :=
      (instanceSet_pairVW_iff _ _).mpr ⟨_, _, hl, hr, rfl⟩
    rcases (calAntiUnify_diagonal.2.2 _ _ h _).mp hlr with e | e
    · exact inlTerm_ne_inrTerm (pairTerm_inj e).2.symm
    · exact inlTerm_ne_inrTerm (pairTerm_inj e).1

/-- **The generated type `1 + 2`** (calibration; ledger S0.sorts), with the three values `inl ⋆`,
`inr l` and `inr r`. -/
def calWide : CaseSort genSignature.Base := .sum .one Fixtures.two

/-- **The generated type `1 + (1 + 2)`** (calibration; ledger S0.sorts). The terms `inl ⋆` and
`inr (inl ⋆)` are values of it and of `calWide`. -/
def calWider : CaseSort genSignature.Base := .sum .one calWide

/-- **T1 at one disagreement at two sorts** (calibration; ledger G1.rel, given S0.*; the review of
#526, item 2: "reversed or differently sorted disagreements do not collide … Recommend explicit …
different-sort disagreement calibration later"): the terms `u = inl ⋆` and `v = inr (inl ⋆)` are
values of the two distinct types `1 + 2` (`calWide`) and `1 + (1 + 2)` (`calWider`), and disagree
at the head in both. Then
- at `(1 + 2) × (1 + (1 + 2))`, `antiUnify` sends `(u, u)` and `(v, v)` to `pair(x, y)`, `x` the
  variable of the disagreement `(u, v)` at the first sort and `y` that of the same disagreement at
  the second, and `x ≠ y`: the sort is part of a variable's name (`disagreementVar_inj`), a sort
  context giving a variable one sort;
- at `(1 + 2) × (1 + 2)`, it sends them to `pair(x, x)`;
- every anti-unifier of `(u, u)` and `(v, v)` at the first product has the mixed pair `(u, v)` as
  an instance, and none at the second has: the two components are independent at the first
  product and correlated at the second.

Up to instance sets; no normal form is claimed. No `HMGU`, and no choice. -/
theorem calAntiUnify_sorts :
    IsValue genSignature calWide (inlTerm unitTerm) ∧
    IsValue genSignature calWide (inrTerm (inlTerm unitTerm)) ∧
    IsValue genSignature calWider (inlTerm unitTerm) ∧
    IsValue genSignature calWider (inrTerm (inlTerm unitTerm)) ∧
    calWide ≠ calWider ∧
    antiUnify (.prod calWide calWider) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm (inlTerm unitTerm)) (inrTerm (inlTerm unitTerm))) =
      pairTerm (.var (disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm))))
        (.var (disagreementVar calWider (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)))) ∧
    disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)) ≠
      disagreementVar calWider (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)) ∧
    antiUnify (.prod calWide calWide) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm (inlTerm unitTerm)) (inrTerm (inlTerm unitTerm))) =
      pairTerm (.var (disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm))))
        (.var (disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)))) ∧
    (∀ (Γ : SortCtx genSignature) (ℓ : Term signature),
      IsAntiUnifier (.prod calWide calWider) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm (inlTerm unitTerm)) (inrTerm (inlTerm unitTerm))) Γ ℓ →
      InstanceSet genSignature Γ ℓ (pairTerm (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)))) ∧
    ∀ (Γ : SortCtx genSignature) (ℓ : Term signature),
      IsAntiUnifier (.prod calWide calWide) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
        (pairTerm (inrTerm (inlTerm unitTerm)) (inrTerm (inlTerm unitTerm))) Γ ℓ →
      ¬ InstanceSet genSignature Γ ℓ
        (pairTerm (inlTerm unitTerm) (inrTerm (inlTerm unitTerm))) := by
  have hu : IsValue genSignature calWide (inlTerm unitTerm) := .inl .unit
  have hv : IsValue genSignature calWide (inrTerm (inlTerm unitTerm)) := .inr (.inl .unit)
  have hu' : IsValue genSignature calWider (inlTerm unitTerm) := .inl .unit
  have hv' : IsValue genSignature calWider (inrTerm (inlTerm unitTerm)) := .inr (.inl .unit)
  have hss : calWide ≠ calWider := by
    intro h
    injection h with _ h
    injection h with _ h
    cases h
  have hne : disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)) ≠
      disagreementVar calWider (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)) :=
    fun h => hss (disagreementVar_inj hu hv hu' hv' h).1
  have he : antiUnify (.prod calWide calWider) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))
      (pairTerm (inrTerm (inlTerm unitTerm)) (inrTerm (inlTerm unitTerm))) =
      pairTerm (.var (disagreementVar calWide (inlTerm unitTerm) (inrTerm (inlTerm unitTerm))))
        (.var (disagreementVar calWider (inlTerm unitTerm) (inrTerm (inlTerm unitTerm)))) := rfl
  obtain ⟨Γ₀, hAU₀, hmix, -⟩ := antiUnify_pairVars_mix hu hv hu' hv' hne he
  refine ⟨hu, hv, hu', hv', hss, he, hne, rfl,
    fun Γ ℓ h => (h.instanceSet_iff hAU₀ _).mpr hmix, fun Γ ℓ h hw => ?_⟩
  have hVV : ∀ c, IsValue genSignature calWide c →
      InstanceSet genSignature (Fixtures.ctxVW calWide) Fixtures.pairVV (pairTerm c c) :=
    fun c hc => (instanceSet_pairVV_iff _ _).mpr ⟨c, hc, rfl⟩
  obtain ⟨c, -, e⟩ := (instanceSet_pairVV_iff calWide _).mp
    (h.2.2.2 _ _ (Fixtures.inT_pairVV calWide) (hVV _ hu) (hVV _ hv) _ hw)
  obtain ⟨e₁, e₂⟩ := pairTerm_inj e
  exact inlTerm_ne_inrTerm (e₁.trans e₂.symm)

end AntiUnifiers

/-! ## The pair of the product-context note, on its rectangle side

At `2 → 2`: `F`, the identity star with the star `l ↦ r`, and `F′`, the three stars `l ↦ l`,
`l ↦ r` and `r ↦ r`. Their stars relate the same pairs in every rectangle of typed patterns, and
the same number of them up to two. Only that side is here: nothing is said of a context with
pairing. -/

section RectanglePair

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **`F`: the identity star with the star `l ↦ r`** (calibration; ledger G1.comp; the
product-context note, #58 record 7357204609, l. 26: "the identity star `x ↦ x`, with the star
`l ↦ r`"): the table of the two rows `(x, x)` and `(l, r)`, at `2 → 2`. -/
def calIdentityLR : RawConstellation signature :=
  rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)]

/-- **`F′`: the three stars `l ↦ l`, `l ↦ r` and `r ↦ r`** (calibration; ledger G1.comp; the
product-context note, #58 record 7357204609, l. 27): the table of the three closed rows, at
`2 → 2`. Its first two rows have one guard, which `groundSplit` cannot write. -/
def calThreePoints : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
    (inrTerm unitTerm, inrTerm unitTerm)]

/-- **`F` is a per-star arrow `2 → 2`** (support; ledger S0.sequent):
`perStarArrow_rowTable_of_typed`, the identity's variable at `2` under the generic point's
context. -/
theorem perStarArrow_calIdentityLR (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ a b calIdentityLR :=
  perStarArrow_rowTable_of_typed ha hb fun r hr => by
    rcases List.mem_cons.mp hr with h | h
    · rw [h]
      exact ⟨genericCtx Fixtures.two, inT_genericPoint (sortInhabited_gen _),
        inT_genericPoint (sortInhabited_gen _)⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp (.inl .unit),
        isValue_iff_inT_none.mp (.inr .unit)⟩

/-- **`F′` is a per-star arrow `2 → 2`** (support; ledger S0.sequent):
`perStarArrow_rowTable_of_typed`, its rows closed. -/
theorem perStarArrow_calThreePoints (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.two) : PerStarArrow κ a b calThreePoints :=
  perStarArrow_rowTable_of_typed ha hb fun r hr => by
    rcases List.mem_cons.mp hr with h | h
    · rw [h]
      exact ⟨fun _ => none, isValue_iff_inT_none.mp (.inl .unit),
        isValue_iff_inT_none.mp (.inl .unit)⟩
    · rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact ⟨fun _ => none, isValue_iff_inT_none.mp (.inl .unit),
          isValue_iff_inT_none.mp (.inr .unit)⟩
      · rw [List.mem_singleton.mp h]
        exact ⟨fun _ => none, isValue_iff_inT_none.mp (.inr .unit),
          isValue_iff_inT_none.mp (.inr .unit)⟩

/-- **The stars of `F`** (support; ledger S0.sequent): the star `0`, the identity, relates each
value of `2` to itself, and the star `1` relates `l` to `r`; there is no other star
(`starRelates_rowTable_iff`, `starRelates_rowTable_value_iff`). -/
theorem starRelates_calIdentityLR_iff (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.two) (k : Nat) (x z : Term signature) :
    StarRelates κ a b calIdentityLR k x z ↔
      (k = 0 ∧ IsValue genSignature Fixtures.two x ∧ z = x) ∨
        (k = 1 ∧ x = inlTerm unitTerm ∧ z = inrTerm unitTerm) := by
  have hT := perStarArrow_calIdentityLR (κ := κ) ha hb
  have h0 : ∀ x' z', StarRelates κ a b calIdentityLR 0 x' z' ↔
      IsValue genSignature Fixtures.two x' ∧ z' = x' := by
    intro x' z'
    rw [calIdentityLR, starRelates_rowTable_iff ha hb hT (r := (X, X)) rfl
      (inT_genericPoint (sortInhabited_gen _)) (inT_genericPoint (sortInhabited_gen _))]
    constructor
    · rintro ⟨σ, hσ, rfl, rfl⟩
      exact ⟨hσ 0 _ (ite_eq_left rfl), rfl⟩
    · rintro ⟨hx, hz⟩
      rw [hz]
      refine ⟨fun n => if n = 0 then x' else .var n, fun n s hn => ?_, ?_, ?_⟩
      · have hn' : (if n = 0 then some Fixtures.two else none) = some s := hn
        by_cases hn0 : n = 0
        · rw [ite_eq_left hn0] at hn'
          cases hn'
          show IsValue genSignature Fixtures.two (if n = 0 then x' else .var n)
          rw [ite_eq_left hn0]
          exact hx
        · rw [ite_eq_right hn0] at hn'
          cases hn'
      · show (if (0 : Nat) = 0 then x' else .var 0) = x'
        exact ite_eq_left rfl
      · show (if (0 : Nat) = 0 then x' else .var 0) = x'
        exact ite_eq_left rfl
  have h1 : ∀ x' z', StarRelates κ a b calIdentityLR 1 x' z' ↔
      x' = inlTerm unitTerm ∧ z' = inrTerm unitTerm := fun x' z' =>
    starRelates_rowTable_value_iff ha hb hT
      (r := (inlTerm unitTerm, inrTerm unitTerm)) rfl (.inl .unit) (.inr .unit) x' z'
  constructor
  · intro h
    have hk : k < 2 := occurs_rowTable.mp h.occurs
    match k, hk with
    | 0, _ => exact .inl ⟨rfl, (h0 x z).mp h⟩
    | 1, _ => exact .inr ⟨rfl, (h1 x z).mp h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (h0 x z).mpr h
    · exact (h1 x z).mpr h

/-- **The stars of `F′`** (support; ledger S0.sequent): the stars `0`, `1` and `2` relate `l` to
`l`, `l` to `r` and `r` to `r`, and nothing else; there is no other star
(`starRelates_rowTable_value_iff`). -/
theorem starRelates_calThreePoints_iff (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.two) (k : Nat) (x z : Term signature) :
    StarRelates κ a b calThreePoints k x z ↔
      (k = 0 ∧ x = inlTerm unitTerm ∧ z = inlTerm unitTerm) ∨
        (k = 1 ∧ x = inlTerm unitTerm ∧ z = inrTerm unitTerm) ∨
        (k = 2 ∧ x = inrTerm unitTerm ∧ z = inrTerm unitTerm) := by
  have hT := perStarArrow_calThreePoints (κ := κ) ha hb
  have h0 : ∀ x' z', StarRelates κ a b calThreePoints 0 x' z' ↔
      x' = inlTerm unitTerm ∧ z' = inlTerm unitTerm := fun x' z' =>
    starRelates_rowTable_value_iff ha hb hT
      (r := (inlTerm unitTerm, inlTerm unitTerm)) rfl (.inl .unit) (.inl .unit) x' z'
  have h1 : ∀ x' z', StarRelates κ a b calThreePoints 1 x' z' ↔
      x' = inlTerm unitTerm ∧ z' = inrTerm unitTerm := fun x' z' =>
    starRelates_rowTable_value_iff ha hb hT
      (r := (inlTerm unitTerm, inrTerm unitTerm)) rfl (.inl .unit) (.inr .unit) x' z'
  have h2 : ∀ x' z', StarRelates κ a b calThreePoints 2 x' z' ↔
      x' = inrTerm unitTerm ∧ z' = inrTerm unitTerm := fun x' z' =>
    starRelates_rowTable_value_iff ha hb hT
      (r := (inrTerm unitTerm, inrTerm unitTerm)) rfl (.inr .unit) (.inr .unit) x' z'
  constructor
  · intro h
    have hk : k < 3 := occurs_rowTable.mp h.occurs
    match k, hk with
    | 0, _ => exact .inl ⟨rfl, (h0 x z).mp h⟩
    | 1, _ => exact .inr (.inl ⟨rfl, (h1 x z).mp h⟩)
    | 2, _ => exact .inr (.inr ⟨rfl, (h2 x z).mp h⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (h0 x z).mpr h
    · exact (h1 x z).mpr h
    · exact (h2 x z).mpr h

/-- **`F` and `F′` have the same capped hitting function** (calibration; ledger G1.comp, given
S0.*; the product-context note, #58 record 7357204609, l. 29: "every context by composition gives
one verdict on both"; the review of #526, item 9: "same rectangle hits, different diagonal hits.
Formalize SameHitting"): for every window of two typed patterns `P` and `Q` at `2`, each under its
own context, a star of `F` has a pair inside it iff a star of `F′` has, and two distinct stars of
`F` have iff two distinct stars of `F′` have.
- A star's pairs inside the window are read off the three points `(l, l)`, `(l, r)` and `(r, r)`
  (`starRelates_calIdentityLR_iff`, `starRelates_calThreePoints_iff`): `F`'s identity star hits it
  at `(l, l)` or `(r, r)` and its second star at `(l, r)`; `F′`'s three stars at one point each.
- Two stars of `F′` at `(l, l)` and `(r, r)` give two stars of `F` because the window is a
  rectangle: it holds `l` on the left and `r` on the right, so it holds `(l, r)`, where `F`'s
  second star is. This is the one step that uses the product form of the windows.

No typed pattern is classified: only whether `l` and `r` are instances of `P` and of `Q` is read.
The equality is of the two hitting functions; no execution enters, and no choice. -/
theorem calIdentityLR_sameHitting (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    SameHitting κ a b calIdentityLR calThreePoints := by
  intro A B _ _ ΓP P ΓQ Q _ _
  -- the stars of `F` inside the window
  have hF : ∀ k, StarHitsWindow κ a b calIdentityLR ΓP P ΓQ Q k ↔
      (k = 0 ∧ ((InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inlTerm unitTerm)) ∨
        (InstanceSet genSignature ΓP P (inrTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inrTerm unitTerm)))) ∨
      (k = 1 ∧ InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
        InstanceSet genSignature ΓQ Q (inrTerm unitTerm)) := by
    intro k
    constructor
    · rintro ⟨x, z, hx, hz, hr⟩
      rcases (starRelates_calIdentityLR_iff ha hb k x z).mp hr with ⟨rfl, hv, rfl⟩ |
        ⟨rfl, rfl, rfl⟩
      · rcases isValue_sum_inv hv with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
        · rw [eq_unitTerm_of_isValue_one hc] at hx hz
          exact .inl ⟨rfl, .inl ⟨hx, hz⟩⟩
        · rw [eq_unitTerm_of_isValue_one hc] at hx hz
          exact .inl ⟨rfl, .inr ⟨hx, hz⟩⟩
      · exact .inr ⟨rfl, hx, hz⟩
    · rintro (⟨rfl, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ | ⟨rfl, hx, hz⟩)
      · exact ⟨_, _, hx, hz, (starRelates_calIdentityLR_iff ha hb _ _ _).mpr
          (.inl ⟨rfl, .inl .unit, rfl⟩)⟩
      · exact ⟨_, _, hx, hz, (starRelates_calIdentityLR_iff ha hb _ _ _).mpr
          (.inl ⟨rfl, .inr .unit, rfl⟩)⟩
      · exact ⟨_, _, hx, hz, (starRelates_calIdentityLR_iff ha hb _ _ _).mpr
          (.inr ⟨rfl, rfl, rfl⟩)⟩
  -- the stars of `F′` inside the window
  have hF' : ∀ k, StarHitsWindow κ a b calThreePoints ΓP P ΓQ Q k ↔
      (k = 0 ∧ InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
        InstanceSet genSignature ΓQ Q (inlTerm unitTerm)) ∨
      (k = 1 ∧ InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
        InstanceSet genSignature ΓQ Q (inrTerm unitTerm)) ∨
      (k = 2 ∧ InstanceSet genSignature ΓP P (inrTerm unitTerm) ∧
        InstanceSet genSignature ΓQ Q (inrTerm unitTerm)) := by
    intro k
    constructor
    · rintro ⟨x, z, hx, hz, hr⟩
      rcases (starRelates_calThreePoints_iff ha hb k x z).mp hr with ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, hx, hz⟩
      · exact .inr (.inl ⟨rfl, hx, hz⟩)
      · exact .inr (.inr ⟨rfl, hx, hz⟩)
    · rintro (⟨rfl, hx, hz⟩ | ⟨rfl, hx, hz⟩ | ⟨rfl, hx, hz⟩)
      · exact ⟨_, _, hx, hz, (starRelates_calThreePoints_iff ha hb _ _ _).mpr
          (.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨_, _, hx, hz, (starRelates_calThreePoints_iff ha hb _ _ _).mpr
          (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact ⟨_, _, hx, hz, (starRelates_calThreePoints_iff ha hb _ _ _).mpr
          (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩
    rcases (hF k).mp hk with ⟨-, ⟨hpl, hql⟩ | ⟨hpr, hqr⟩⟩ | ⟨-, hpl, hqr⟩
    · exact ⟨0, (hF' 0).mpr (.inl ⟨rfl, hpl, hql⟩)⟩
    · exact ⟨2, (hF' 2).mpr (.inr (.inr ⟨rfl, hpr, hqr⟩))⟩
    · exact ⟨1, (hF' 1).mpr (.inr (.inl ⟨rfl, hpl, hqr⟩))⟩
  · rintro ⟨k, hk⟩
    rcases (hF' k).mp hk with ⟨-, hpl, hql⟩ | ⟨-, hpl, hqr⟩ | ⟨-, hpr, hqr⟩
    · exact ⟨0, (hF 0).mpr (.inl ⟨rfl, .inl ⟨hpl, hql⟩⟩)⟩
    · exact ⟨1, (hF 1).mpr (.inr ⟨rfl, hpl, hqr⟩)⟩
    · exact ⟨0, (hF 0).mpr (.inl ⟨rfl, .inr ⟨hpr, hqr⟩⟩)⟩
  · rintro ⟨k, k', hkk, hk, hk'⟩
    -- the two stars are the identity star and `l ↦ r`
    have key : ((InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inlTerm unitTerm)) ∨
        (InstanceSet genSignature ΓP P (inrTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inrTerm unitTerm))) ∧
        InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
        InstanceSet genSignature ΓQ Q (inrTerm unitTerm) := by
      rcases (hF k).mp hk with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ <;>
        rcases (hF k').mp hk' with ⟨rfl, h0'⟩ | ⟨rfl, h1'⟩
      · exact absurd rfl hkk
      · exact ⟨h0, h1'⟩
      · exact ⟨h0', h1⟩
      · exact absurd rfl hkk
    obtain ⟨⟨hpl, hql⟩ | ⟨hpr, hqr⟩, hpl', hqr'⟩ := key
    · exact ⟨0, 1, by decide, (hF' 0).mpr (.inl ⟨rfl, hpl, hql⟩),
        (hF' 1).mpr (.inr (.inl ⟨rfl, hpl', hqr'⟩))⟩
    · exact ⟨2, 1, by decide, (hF' 2).mpr (.inr (.inr ⟨rfl, hpr, hqr⟩)),
        (hF' 1).mpr (.inr (.inl ⟨rfl, hpl', hqr'⟩))⟩
  · rintro ⟨k, k', hkk, hk, hk'⟩
    -- two of the three points are inside the window; a rectangle that holds `(l, l)` and
    -- `(r, r)` holds `(l, r)`
    have key : (InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inrTerm unitTerm)) ∧
        ((InstanceSet genSignature ΓP P (inlTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inlTerm unitTerm)) ∨
        (InstanceSet genSignature ΓP P (inrTerm unitTerm) ∧
          InstanceSet genSignature ΓQ Q (inrTerm unitTerm))) := by
      rcases (hF' k).mp hk with ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩ <;>
        rcases (hF' k').mp hk' with ⟨rfl, c'⟩ | ⟨rfl, c'⟩ | ⟨rfl, c'⟩
      · exact absurd rfl hkk
      · exact ⟨c', .inl c⟩
      · exact ⟨⟨c.1, c'.2⟩, .inl c⟩
      · exact ⟨c, .inl c'⟩
      · exact absurd rfl hkk
      · exact ⟨c, .inr c'⟩
      · exact ⟨⟨c'.1, c.2⟩, .inl c'⟩
      · exact ⟨c', .inr c⟩
      · exact absurd rfl hkk
    exact ⟨0, 1, by decide, (hF 0).mpr (.inl ⟨rfl, key.2⟩), (hF 1).mpr (.inr ⟨rfl, key.1⟩)⟩

/-- **`F′` covers `F`, and `F` does not cover `F′`** (calibration; ledger G1.comp, given S0.*;
the brief of this step: "State also that neither covers the other (`PointCover`)"; the review of
#526, item 9: "PointCover is a useful sufficient congruence, not the complete rectangle
invariant"). The brief's statement is false in one direction, and this theorem states what
holds.
- `F′` covers `F` (`PointCover κ a b F F′`): a pair of the identity star is `(l, l)` or `(r, r)`,
  which the star `0` or the star `2` of `F′` relates, and the pair `(l, r)` of `F`'s second star
  is related by the star `1` of `F′`; two pairs of `F`'s two stars so go to two distinct stars.
- `F` does not cover `F′`: the pairs `(l, l)` and `(r, r)` of the distinct stars `0` and `2` of
  `F′` are both related by the identity star of `F` alone.

So the two arrows do not cover each other, and `contextEquiv_of_pointCover` does not apply to
them, though they have the same capped hitting function (`calIdentityLR_sameHitting`): covering
each other is sufficient for context equivalence and not necessary. No choice. -/
theorem calIdentityLR_pointCover (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    PointCover κ a b calIdentityLR calThreePoints ∧
      ¬ PointCover κ a b calThreePoints calIdentityLR := by
  have img : ∀ {k : Nat} {x z : Term signature}, StarRelates κ a b calIdentityLR k x z →
      (k = 0 ∨ k = 1) ∧ ∃ k', StarRelates κ a b calThreePoints k' x z ∧ (k = 1 ↔ k' = 1) := by
    intro k x z h
    rcases (starRelates_calIdentityLR_iff ha hb k x z).mp h with ⟨rfl, hv, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · refine ⟨.inl rfl, ?_⟩
      rcases isValue_sum_inv hv with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
      · rw [eq_unitTerm_of_isValue_one hc]
        exact ⟨0, (starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inl ⟨rfl, rfl, rfl⟩),
          by decide⟩
      · rw [eq_unitTerm_of_isValue_one hc]
        exact ⟨2, (starRelates_calThreePoints_iff ha hb _ _ _).mpr
          (.inr (.inr ⟨rfl, rfl, rfl⟩)), by decide⟩
    · exact ⟨.inr rfl, 1, (starRelates_calThreePoints_iff ha hb _ _ _).mpr
        (.inr (.inl ⟨rfl, rfl, rfl⟩)), by decide⟩
  refine ⟨⟨fun k x z h => let ⟨_, k', h', _⟩ := img h; ⟨k', h'⟩,
    fun k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂ => ?_⟩, fun hc => ?_⟩
  · obtain ⟨hk₁, j₁, g₁, e₁⟩ := img h₁
    obtain ⟨hk₂, j₂, g₂, e₂⟩ := img h₂
    refine ⟨j₁, j₂, fun e => ?_, g₁, g₂⟩
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
    · exact hkk rfl
    · exact absurd (e₁.mpr (e.trans (e₂.mp rfl))) (by decide)
    · exact absurd (e₂.mpr (e.symm.trans (e₁.mp rfl))) (by decide)
    · exact hkk rfl
  · obtain ⟨k₁, k₂, hkk, h₁, h₂⟩ := hc.2 0 2 (inlTerm unitTerm) (inlTerm unitTerm)
      (inrTerm unitTerm) (inrTerm unitTerm) (by decide)
      ((starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inl ⟨rfl, rfl, rfl⟩))
      ((starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
    rcases (starRelates_calIdentityLR_iff ha hb _ _ _).mp h₁ with ⟨rfl, -, -⟩ | ⟨-, -, hlr⟩
    · rcases (starRelates_calIdentityLR_iff ha hb _ _ _).mp h₂ with ⟨rfl, -, -⟩ | ⟨-, hrl, -⟩
      · exact hkk rfl
      · exact inlTerm_ne_inrTerm hrl.symm
    · exact inlTerm_ne_inrTerm hlr

/-- **The pair of the product-context note, on its rectangle side** (calibration; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; the product-context note, #58 record 7357204609, ll. 25–29: "A
smallest separated pair … Both are ill-split, and every context by composition gives one verdict
on both"; the review of #526, item 9: "Formalize SameHitting and a separating paired context once
per-star pairing … is proved"; the brief of this step: "Only this side"): at `2 → 2`, for `F`
(`calIdentityLR`) and `F′` (`calThreePoints`),
- both are per-star arrows;
- they have the same capped hitting function (`calIdentityLR_sameHitting`);
- *every execution*: they are context-equivalent, by T6 (`contextSoundnessHitting_holds`): `≃_c`,
  and equivalent in every left, right and two-sided context of per-star arrows, for every
  selected execution of each side, with no `HMGU`;
- `F′` covers `F` and `F` does not cover `F′` (`calIdentityLR_pointCover`), so T6 is needed:
  covering does not give this equivalence;
- both have ill-shaped splits, two stars of each relating `l`: the pair is outside the R_c-shaped
  arrows, where T4 would compare guards;
- *existence, apart*: under `HMGU`, every left context and every right context has a selected
  composite with each of the two (`exists_selected_perStar`).

Nothing is said of a context with pairing, in which the note separates the two: that side is not
here, and no pairing congruence, closure of joint patterns or class count is claimed. -/
theorem calIdentityLR_threePoints (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ a b calIdentityLR ∧ PerStarArrow κ a b calThreePoints ∧
      SameHitting κ a b calIdentityLR calThreePoints ∧
      ContextEquiv κ a b calIdentityLR calThreePoints ∧
      PointCover κ a b calIdentityLR calThreePoints ∧
      ¬ PointCover κ a b calThreePoints calIdentityLR ∧
      ¬ SplitsWellShaped (arrowLocation κ a b) calIdentityLR ∧
      ¬ SplitsWellShaped (arrowLocation κ a b) calThreePoints ∧
      (HMGU → ∀ (x : Nat) (X' : CaseSort genSignature.Base) (p : RawConstellation signature),
        κ x = some X' → PerStarArrow κ x a p →
          (∃ E, SelectedCompositeExecution a p calIdentityLR E) ∧
            ∃ E', SelectedCompositeExecution a p calThreePoints E') ∧
      (HMGU → ∀ (c : Nat) (C : CaseSort genSignature.Base) (h : RawConstellation signature),
        κ c = some C → PerStarArrow κ b c h →
          (∃ E, SelectedCompositeExecution b calIdentityLR h E) ∧
            ∃ E', SelectedCompositeExecution b calThreePoints h E') := by
  have hF := perStarArrow_calIdentityLR (κ := κ) ha hb
  have hF' := perStarArrow_calThreePoints (κ := κ) ha hb
  have hSH := calIdentityLR_sameHitting (κ := κ) ha hb
  obtain ⟨c₁, c₂⟩ := calIdentityLR_pointCover (κ := κ) ha hb
  refine ⟨hF, hF', hSH, contextSoundnessHitting_holds κ a b _ _ ha hb _ _ hF hF' hSH, c₁, c₂,
    not_splitsWellShaped_of_starRelates ha hF (by decide : (0 : Nat) ≠ 1)
      ((starRelates_calIdentityLR_iff ha hb _ _ _).mpr (.inl ⟨rfl, .inl .unit, rfl⟩))
      ((starRelates_calIdentityLR_iff ha hb _ _ _).mpr (.inr ⟨rfl, rfl, rfl⟩)),
    not_splitsWellShaped_of_starRelates ha hF' (by decide : (0 : Nat) ≠ 1)
      ((starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inl ⟨rfl, rfl, rfl⟩))
      ((starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inr (.inl ⟨rfl, rfl, rfl⟩))),
    fun hMGU x X' p hx hp => ⟨exists_selected_perStar hMGU hx ha hb hp hF,
      exists_selected_perStar hMGU hx ha hb hp hF'⟩,
    fun hMGU c C h hc hh => ⟨exists_selected_perStar hMGU ha hb hc hF hh,
      exists_selected_perStar hMGU ha hb hc hF' hh⟩⟩

end RectanglePair

/-! ## The class counts, on the generic star twice and three times

The track's second fixture, which context equivalence identifies (T5), under the finer observers
that the track keeps outside the pole: #502's anchored class count and #514's flat anchored class
count. They count the stars; the pole's shadow count and `ContextOK` do not tell two from three. -/

section ClassCounts

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {dom : List (Term signature)} {d : Term signature}

/-- **Every star of a split of generic stars admits every value** (support; ledger S0.sequent):
for a split all of whose guards are the variable `X`, with one closed output, and a value `x` of
the input sort, the stars that admit `x` are all its stars (`starRelates_genericStar_iff`). -/
theorem admitsInput_genericSplit_iff (ha : κ a = some A) (hb : κ b = some B)
    (hdom : ∀ c ∈ dom, c = X) (hd : IsValue genSignature B d) {x : Term signature}
    (hx : IsValue genSignature A x) (k : Nat) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (groundSplit dom fun _ => d) x k ↔
      k < dom.length := by
  constructor
  · rintro ⟨s, -, -, -, hs, -⟩
    exact occurs_groundSplit.mp (by unfold Occurs; rw [hs]; rfl)
  · intro hk
    have hX : dom[k]? = some X := by
      rw [List.getElem?_eq_getElem hk]
      exact congrArg some (hdom _ (List.getElem_mem hk))
    exact ((starRelates_genericStar_iff ha hb (u := fun _ => d) hX hd x d).mpr
      ⟨hx, rfl⟩).admitsInput arrowShape_groundSplit

/-- **The anchored classes of a split of generic stars are as many as its stars** (support;
ledger S0.psh; HD4b, #58 record 7327782545, l. 13: "A_M(x) ≅ K_M(x)"): for a split all of whose
guards are the variable `X`, with one closed output, at a value `x` of the input sort, and a list
`ks` of its stars' indices, each once, the anchored diagram classes of the split against
`[−i(x)]` number `n` iff `n` is the length of `ks` (`anchoredInputProbe_count`,
`admitsInput_genericSplit_iff`). No choice. -/
theorem anchoredClassCount_genericSplit (ha : κ a = some A) (hb : κ b = some B)
    (hdom : ∀ c ∈ dom, c = X) (hd : IsValue genSignature B d) {x : Term signature}
    (hx : IsValue genSignature A x) {ks : List Nat} (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ k < dom.length) (n : Nat) :
    AnchoredClassCount (arrowLocation κ a b) (rootSite 0) (groundSplit dom fun _ => d) x n ↔
      n = ks.length := by
  have hE := perStarArrow_constSplit (κ := κ) ha hb (fun c hc => .inl (hdom c hc)) hd
  exact anchoredInputProbe_count SortOracle.gen rootSite_zero_ne_one
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩ hE.shape hE.typed
    hx hks (fun k => (hmem k).trans (admitsInput_genericSplit_iff ha hb hdom hd hx k).symm) n

private theorem mem_threeGeneric : ∀ c ∈ [X, X, X], c = X := fun c hc => by
  rcases List.mem_cons.mp hc with h | h
  · exact h
  · exact mem_twoGeneric c h

/-- **The generic star twice against three times: what each observer gives** (calibration; ledger
G1.rel, given S0.* and S1.wire; the review of #526, item 9: "compare to the finer class-count
observers"; the C1 note, #58 record 7355264998, l. 18: "The class counts of #502 and #514 are
finer observations, and stay outside"): at `2 → 1`, for `(R, R)` and `(R, R, R)`, `R` the generic
star `[+i(w), −o(⋆)]`.
- *The pole in contexts identifies them*: they are context-equivalent (T5,
  `contextRepeatedStar_holds`), for every selected execution of each side.
- *The anchored class count separates them*: at every value `x` of `2`, the anchored diagram
  classes against `[−i(x)]` number `2` for the first and `3` for the second
  (`anchoredClassCount_genericSplit`): one class for each star.
- *The shadow count does not*: against the same point each has exactly one shadow class.
- *The pole does not*: each fails every test, by the universe's split condition
  (`overlap_rejected_by_universe`).

So the class count observes the multiplicity that context equivalence does not. It is a
comparison: the class count enters no definition of the track, and it is not a test of the pole.
That composites exist is `contextCompositesExist_holds`. -/
theorem calRepeatedGeneric_classCounts (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    ContextEquiv κ a b (groundSplit [X, X] fun _ => unitTerm)
        (groundSplit [X, X, X] fun _ => unitTerm) ∧
      ∀ x, IsValue genSignature Fixtures.two x →
        (∀ n, AnchoredClassCount (arrowLocation κ a b) (rootSite 0)
          (groundSplit [X, X] fun _ => unitTerm) x n ↔ n = 2) ∧
        (∀ n, AnchoredClassCount (arrowLocation κ a b) (rootSite 0)
          (groundSplit [X, X, X] fun _ => unitTerm) x n ↔ n = 3) ∧
        ShadowClassCount (arrowLocation κ a b) (groundSplit [X, X] fun _ => unitTerm)
          (point (rootSite 0) x) 1 ∧
        ShadowClassCount (arrowLocation κ a b) (groundSplit [X, X, X] fun _ => unitTerm)
          (point (rootSite 0) x) 1 ∧
        (∀ T, ¬ PSh (arrowLocation κ a b) (groundSplit [X, X] fun _ => unitTerm) T) ∧
        ∀ T, ¬ PSh (arrowLocation κ a b) (groundSplit [X, X, X] fun _ => unitTerm) T := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_twoGeneric c hc)) hv
  have h3 : PerStarArrow κ a b (groundSplit [X, X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_threeGeneric c hc)) hv
  have hT5 := contextRepeatedStar_holds κ a b Fixtures.two .one ha hb
    (groundSplit [X, X] fun _ => unitTerm) (groundSplit [X, X, X] fun _ => unitTerm)
    (groundStar X unitTerm) 0 1 2 h2 (by decide) rfl rfl rfl fun m => by
      match m with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | m + 3 => rfl
  refine ⟨hT5.2, fun x hx => ?_⟩
  have r2 : ∀ k, [X, X][k]? = some X →
      StarRelates κ a b (groundSplit [X, X] fun _ => unitTerm) k x unitTerm := fun k hk =>
    (starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) hk hv x unitTerm).mpr ⟨hx, rfl⟩
  have r3 : ∀ k, [X, X, X][k]? = some X →
      StarRelates κ a b (groundSplit [X, X, X] fun _ => unitTerm) k x unitTerm := fun k hk =>
    (starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) hk hv x unitTerm).mpr ⟨hx, rfl⟩
  obtain ⟨-, s2, -, f2⟩ := overlap_rejected_by_universe ha hb h2 (by decide : (0 : Nat) ≠ 1)
    (r2 0 rfl) (r2 1 rfl)
  obtain ⟨-, s3, -, f3⟩ := overlap_rejected_by_universe ha hb h3 (by decide : (0 : Nat) ≠ 1)
    (r3 0 rfl) (r3 1 rfl)
  refine ⟨fun n => anchoredClassCount_genericSplit ha hb mem_twoGeneric hv hx (ks := [0, 1])
      (by decide) (fun k => ?_) n,
    fun n => anchoredClassCount_genericSplit ha hb mem_threeGeneric hv hx (ks := [0, 1, 2])
      (by decide) (fun k => ?_) n, s2, s3, f2, f3⟩
  · show k ∈ [0, 1] ↔ k < 2
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rw [List.mem_singleton.mp h]
        decide
    · intro h
      match k, h with
      | 0, _ => exact List.mem_cons_self
      | 1, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
  · show k ∈ [0, 1, 2] ↔ k < 3
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rcases List.mem_cons.mp h with rfl | h
        · decide
        · rw [List.mem_singleton.mp h]
          decide
    · intro h
      match k, h with
      | 0, _ => exact List.mem_cons_self
      | 1, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
      | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The flat anchored count through a case-defined context, on the generic star twice and three
times** (calibration; ledger G1.rel, given S0.* and S1.wire; the review of #526, item 9: "compare
to the finer class-count observers"; HD4c, #58 record 7327782545, l. 21: "count is exactly
|K_M(p(γ))|"): for a case-defined `p : Γ → 2`, any relocations of a composite, and `(R, R)` and
`(R, R, R)` at `2 → 1`,
- at every pair `(γ, y)` of `R_p`, the complete paths of #514's flat probe at `γ` form `n`
  classes iff `n = 2` for the first and iff `n = 3` for the second
  (`flatAnchoredClassCount_iff_anchoredClassCount`, `calRepeatedGeneric_classCounts`): the count
  separates them in every such context;
- `ContextOK p` holds of neither (`contextOK_iff_flatAnchoredClassCount`): it asks one class at
  every closed input, and `p` is total. So the verdict "exactly one" does not separate them
  either; the count does.

The flat count is an observation of one diagram of the cut union with a point, before any
execution. It is compared with context equivalence here, and is no part of it. That a
case-defined `p` exists is `calRepeatedGeneric_flatIdentity`. -/
theorem calRepeatedGeneric_flatClassCounts (hg : κ g = some G) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    {p : RawConstellation signature} (hp : CaseArrow κ g a p) :
    (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y → ∀ n,
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p
        (groundSplit [X, X] fun _ => unitTerm) γ n ↔ n = 2) ∧
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p
        (groundSplit [X, X, X] fun _ => unitTerm) γ n ↔ n = 3)) ∧
    ¬ ContextOK κ g a b p (groundSplit [X, X] fun _ => unitTerm) ∧
    ¬ ContextOK κ g a b p (groundSplit [X, X, X] fun _ => unitTerm) := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_twoGeneric c hc)) hv
  have h3 : PerStarArrow κ a b (groundSplit [X, X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_threeGeneric c hc)) hv
  have hcount : ∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1)
      p γ y → ∀ n,
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p
        (groundSplit [X, X] fun _ => unitTerm) γ n ↔ n = 2) ∧
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p
        (groundSplit [X, X, X] fun _ => unitTerm) γ n ↔ n = 3) := by
    intro γ y hpy n
    have hy := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).2
    obtain ⟨c2, c3, -⟩ := (calRepeatedGeneric_classCounts (κ := κ) ha hb).2 y hy
    exact ⟨(flatAnchoredClassCount_iff_anchoredClassCount hg ha hb hρ hp h2 hpy n).trans (c2 n),
      (flatAnchoredClassCount_iff_anchoredClassCount hg ha hb hρ hp h3 hpy n).trans (c3 n)⟩
  -- `p` is total, so its relation has a pair
  have hrc := hp.1.toRcShaped
  obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
    ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) (genValue G) (isValue_genValue G)
  refine ⟨hcount, fun hok => ?_, fun hok => ?_⟩
  · have h1 := (contextOK_iff_flatAnchoredClassCount hg ha hb hρ hp h2).mp hok (genValue G)
      (isValue_genValue G)
    exact absurd ((hcount _ y hpy 1).1.mp h1) (by decide)
  · have h1 := (contextOK_iff_flatAnchoredClassCount hg ha hb hρ hp h3).mp hok (genValue G)
      (isValue_genValue G)
    exact absurd ((hcount _ y hpy 1).2.mp h1) (by decide)

/-- **The flat count through the identity** (calibration; ledger G1.rel, given S0.* and S1.wire):
the identity `[+i(x), −o(x)]` is a case-defined arrow `2 → 2` (`caseArrow_idArrow`), so
`calRepeatedGeneric_flatClassCounts` has an instance; through it, at every value `γ` of `2`, the
complete paths of the flat probe form `n` classes iff `n = 2` for `(R, R)` and iff `n = 3` for
`(R, R, R)`. -/
theorem calRepeatedGeneric_flatIdentity (ha : κ a = some Fixtures.two) (hb : κ b = some .one)
    {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁) {γ : Term signature}
    (hγ : IsValue genSignature Fixtures.two γ) (n : Nat) :
    CaseArrow κ a a Fixtures.idArrow ∧
      (FlatAnchoredClassCount (arrowLocation κ a b) a ρ₀ ρ₁ Fixtures.idArrow
        (groundSplit [X, X] fun _ => unitTerm) γ n ↔ n = 2) ∧
      (FlatAnchoredClassCount (arrowLocation κ a b) a ρ₀ ρ₁ Fixtures.idArrow
        (groundSplit [X, X, X] fun _ => unitTerm) γ n ↔ n = 3) :=
  ⟨caseArrow_idArrow ha,
    (calRepeatedGeneric_flatClassCounts ha ha hb hρ (caseArrow_idArrow ha)).1 γ γ
      ((arrowRel_idArrow ha).mpr ⟨rfl, hγ⟩) n⟩

end ClassCounts

end TranscendentalSyntax.MLL.CaseTyped
