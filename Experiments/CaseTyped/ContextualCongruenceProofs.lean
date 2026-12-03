import Experiments.CaseTyped.ContextualCongruence
import Experiments.CaseTyped.ContextComposition
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: the contextual congruence of per-star arrows under the pole, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of the contextual congruence
track, which `CaseTyped.ContextualCongruence` states first: what composition by execution respects
of per-star arrows between generated types, when the observation is `≃_c` alone. It proves all of
them: existence apart, and T1 to T8; and, beyond them, that under `HMGU` context equivalence is an
equivalence relation on per-star arrows that composition respects. No statement of that module is
changed here, and no definition is added to it. The three fixtures are proved in
`CaseTyped.ContextualCongruenceCalibration`.

**What it proves,** in the brief's order.
- *T1, sorted anti-unification* (`sortedAntiUnification_holds`). The pattern is `antiUnify τ u v`,
  by recursion on the sort: constructors that the two values share are kept, and two values with
  different heads give the variable `disagreementVar s u v`, a number of the sort and of the two
  values (`natPairCode`, `genSortNat`, `genValueNat`), so that a variable stands for one
  disagreement pair at one sort (`disagreementVar_inj`). Its context and its two substitutions are
  built with it (`antiUnify_spec`), merged at products. Minimality is `antiUnify_subst_eq`: for a
  typed pattern `t` with the two values as instances `α t` and `β t`, sending each variable to the
  anti-unifier of its two images sends `t` to the anti-unifier, so every instance of the
  anti-unifier is an instance of `t` (`isAntiUnifier_antiUnify`, with `InTWith.subst_inv`).
- *The per-star toolkit.* A selected composite of per-star arrows, with or without stars, is a
  per-star arrow and a keyed join of its factors (`KeyedJoin`, `keyedJoin_of_selected`): the three
  facts of the brief in one form, on the stars' relations (`StarRelates`). The splits of a
  per-star arrow are well-shaped iff no two of its stars admit one input
  (`splitsWellShaped_iff_admitsInput_apart`). Two data are enough for the pole's verdict on a
  per-star arrow: whether a star relates each pair, and whether two distinct stars relate each
  input (`equivC_of_poleView`: both empty, both ill-split, or both R_c-shaped with one relation).
  That is a sufficient condition for `≃_c`, not a converse: two ill-split arrows are `≃_c` whatever
  their relations. Below, "the pole reads" a window in this sense only.
  `PointCover E E'` says that every pair a star of `E` relates is related by a star of `E'`, and
  two pairs of two distinct stars by two distinct stars. Two per-star arrows that cover each other
  are `≃_c` (`equivC_of_pointCover`); composition by the selected execution respects covering
  (`pointCover_composite`); so they are context-equivalent (`contextEquiv_of_pointCover`).
- *Existence, apart* (`contextCompositesExist_holds`): under `HMGU` with a star in each factor,
  with none with an empty factor; every selected composite is a per-star arrow with the composite
  relation.
- *T5, a third copy of a repeated star* (`contextRepeatedStar_holds`): the two arrows cover each
  other.
- *T3, separation by guards* (`guardSeparation_holds`). A star's relation does not depend on the
  context that types it (`starRelates_iff_of_typed`, `admitsInput_iff_of_typed`), so the two
  admissions of a covering star are instances of one guard under one context, and T1's minimality
  applies. Two R_c-shaped arrows with one relation and different guards have two inputs covered
  with one star by one and with two by the other (`exists_coversOneTwo_of_not_sameGuards`). The
  context `[+i(c), −o(ℓ)]`, `ℓ` their anti-unifier, then composes to one star with the first and to
  two stars relating `c` with the second (`guardSeparation_core`, from any type `U` and value `c`);
  at `U = 1` the first is a member (`guardSeparatedAt_of_covers`).
- *T2, soundness on R_c-shaped arrows* (`contextSoundnessShaped_holds`): two R_c-shaped arrows
  with one relation and the same guards cover each other (`pointCover_of_sameRel_sameGuards`), so
  they are context-equivalent (`contextEquiv_of_sameRel_sameGuards`).
- *T4, the characterisation* (`contextCharacterisationShaped_holds`): T2 with D1-b one way; the
  other way, under `HMGU`, by T3's context from `A` itself, an R_c-shaped arrow with a star being
  `≃_c` to no arrow with ill-shaped splits (`not_equivC_of_rcShaped_of_not_splitsWellShaped`).
- *For the fixtures*: two arrows that cover each other have the same capped hitting function
  (`sameHitting_of_pointCover`), and a split of typed patterns is a per-star arrow whose stars'
  relations are read under their contexts (`perStarArrow_groundSplit`,
  `starRelates_groundSplit_iff`).
- *T8, bracketing* (`contextBracketing_holds`): each bracketing of a two-sided composite is a join
  of the three arrows keyed by flat triples of stars (`KeyedJoin₃`, `keyedJoin₃_left`,
  `keyedJoin₃_right`), so the two cover each other (`pointCover_of_keyedJoin₃`) and are `≃_c`.
- *T6, soundness of the hitting function* (`contextSoundnessHitting_holds`), in three parts.
  - *Data that decide the pole's verdict* (`equivC_of_poleView`, `equivC_of_sameHitsAt_points`), as
    windows: the
    pairs' (`pointWindow`) and the inputs' (`inputWindow`).
  - *The counting step, for any window* (the coordinator's note of 2 December 2026): a window is
    any predicate on pairs (`StarHits`, `HitOnce`, `HitTwice`, `SameHitsAt`); the stars of a keyed
    join inside a window are the pairs of a star of the context and a star of the arrow inside
    the window transported along the context's star (`transportLeft`, `transportRight`,
    `starHits_keyedJoin_left`, `starHits_keyedJoin_right`, with the `hitOnce_` and `hitTwice_`
    forms), so hitting alike passes through a context (`sameHitsAt_keyedJoin_left`,
    `sameHitsAt_keyedJoin_right`). No typed pattern enters.
  - *Typed patterns, in one place*: the windows that the pole reads, transported, are rectangles
    of typed patterns (`IsPatternWindow`, `IsPointedWindow`, `isPatternWindow_transportLeft`,
    `isPointedWindow_transportRight_pointWindow`, `isPointedWindow_transportRight_inputWindow`),
    through a star's fibres over a closed input or output (`exists_fibre_pattern`,
    `exists_forwardFibre`, `exists_backwardFibre`, `exists_guard_pattern`), where `SameHitting`
    applies (`sameHitsAt_of_sameHitting`).
- *T7, separation by the hitting function* (`hittingSeparation_holds`). Between `[+i(⋆), −o(P)]`
  and `[+i(Q), −o(⋆)]`, the stars of a composite are the stars of the arrow inside the window of
  `P` and `Q` (`hits_between_oneStars`: the counting step through one star on each side,
  `hit_keyedJoin_left_oneStar`, `hit_keyedJoin_right_oneStar`). A per-star arrow `1 → 1` is the
  empty constellation, a member, or ill-split, as it has no star, one or several
  (`unit_arrow_cases`), and the pole tells the three apart (`sameHitsAt_unit_of_equivC`): the
  empty constellation passes the point `[−i(⋆)]` (`psh_empty_point`), an ill-split arrow passes
  nothing, and only a member is `≃_c` to a member.
- *T6 and T7 together* (`contextEquiv_iff_sameHitting`): under `HMGU`, with an atom of sort `1`,
  context equivalence of per-star arrows is the same capped hitting function.
- *The congruence, beyond the targets.* Under `HMGU`, composition by the selected execution
  respects context equivalence, on either side and on both at once
  (`contextEquiv_selected_left`, `contextEquiv_selected_right`, `contextEquiv_selected`). A
  context of a composite is a composite of contexts up to `≃_c`: by T8, and because the two
  bracketings of three arrows cover each other (`pointCover_bracketings`), which a further
  context keeps (`equivC_selected_right_of_pointCover`). Context equivalence is reflexive and
  symmetric on per-star arrows, and transitive under `HMGU` (`contextEquiv_refl`,
  `contextEquiv_symm`, `contextEquiv_trans`). It contains every relation inside `≃_c` that
  composition respects, by the form of its definition (`contextEquiv_of_respected`).

**Source contract.** The statements are `CaseTyped.ContextualCongruence`'s, from the track's brief
(porter C1, wave 6); its source contract is theirs. The shape of T6's and T7's proofs follows the
coordinator's note of 2 December 2026 (the counting step for an arbitrary window, typed patterns in
one place). The library facts used are named in each docstring.

**What is not claimed.**
- Anything beyond the statements proved: no identity type, higher structure or category, nothing
  about univalence, no new pole and no class count. The equality proved between composites is
  `≃_c`; between their stars, a correspondence of keys.
- As one statement, that context equivalence of per-star arrows is the largest relation inside
  `≃_c` that composition respects: its two halves are proved apart (`contextEquiv_selected_left`
  and `contextEquiv_selected_right` under `HMGU`; `contextEquiv_of_respected`). No quotient of the
  per-star arrows is taken.
- That the transport of an arbitrary rectangle of typed patterns along a star is a rectangle of
  typed patterns (below).
- Anything at other sort signatures, at R00 sites, or for constellations that are not per-star
  arrows. T1 is at the generated types only.

**Choices made here.**
- *The variables' names* are numbers of the sort and of the two values, by an injective pairing;
  the statement asks only that a variable determine its sort and its pair.
- *Covering* (`PointCover`) is the soundness criterion for T2, T5, T8 and the fixtures: it compares
  the stars' relations pointwise, two stars at a time. It gives the same capped hitting function
  (`sameHitting_of_pointCover`); T6 does not go through it.
- *Which windows are closed under transport.* T6 does not show that the transport of an arbitrary
  rectangle of typed patterns along a star is a rectangle of typed patterns: that transport is the
  image of an instance set under the star's relation, and making it one instance set would take a
  sorted most general unifier, which no statement here assumes (`HMGU` is for existence only). It
  shows it for the windows that the pole reads, whose first pattern is a closed value: there the
  transport is a matching, not a unification. The counting step itself is for any window.
- *A rectangle of typed patterns "where it has a pair"* (`IsPatternWindow`, `IsPointedWindow`):
  stated as an implication from a pair of values inside the window, so that the empty window needs
  no case distinction.
- *T1 belongs lower*: it is about terms, sorts and instance sets only, and could stand beside
  `unifiable_iff_exists_instanceSet` in `CaseTyped.PointBiorthogonals`, with the value inversions
  it reads from `CaseTyped.Exactness`. It is kept here until a second consumer asks for it.

**Choice.** T1 and everything it rests on use no `Classical.choice`: `propext` and `Quot.sound`
only; `omega` is used on arithmetic goals and on `False` alone, where it does not argue
classically. Neither do the lemmas on one arrow's stars, the counting step for any window, the
typed patterns of the transported windows, the ternary joins, `psh_empty_point` or
`splitsWellShaped_iff_admitsInput_apart`. Thirty-six declarations use `Classical.choice`, through
`SelectedCompositeExecution` (whose definition depends on it, so every statement that mentions a
selected composite or a context equivalence does), `composite_perStarArrows`, D1-b, IC6 and D1-a,
or by a classical case distinction (whether a factor has a star, whether two stars relate one
input, which star is unmatched):
`keyedJoin_of_selected`, `equivC_of_poleView`, `equivC_of_pointCover`, `pointCover_composite`,
`contextEquiv_of_pointCover`, `exists_selected_of_occurs`, `exists_selected_of_not_occurs`,
`exists_selected_perStar`, `contextCompositesExist_holds`, `contextRepeatedStar_holds`,
`guardSeparation_core`, `guardSeparatedAt_of_covers`, `exists_coversOneTwo_of_unmatched`,
`exists_coversOneTwo_of_not_sameGuards`, `guardSeparation_holds`,
`contextEquiv_of_sameRel_sameGuards`, `contextSoundnessShaped_holds`,
`not_equivC_of_rcShaped_of_not_splitsWellShaped`, `contextCharacterisationShaped_holds`,
`contextBracketing_holds`, `equivC_of_sameHitsAt_points`, `contextSoundnessHitting_holds`,
`hits_between_oneStars`, `unit_arrow_cases`, `sameHitsAt_unit_of_equivC`, `hittingSeparation_holds`,
`contextEquiv_iff_sameHitting`, `pointCover_bracketings`, `equivC_selected_right_of_pointCover`,
`contextEquiv_selected_left`, `contextEquiv_selected_right`, `contextEquiv_refl`,
`contextEquiv_symm`, `contextEquiv_trans`, `contextEquiv_selected` and `contextEquiv_of_respected`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`sortedAntiUnification_holds` (G1.rel, given S0.*); `equivC_of_poleView`, `equivC_of_pointCover`,
`equivC_of_sameHitsAt_points` and `sameHitsAt_unit_of_equivC` (G1.eqc, given S0.*);
`keyedJoin_of_selected`, `pointCover_composite`, `contextEquiv_of_pointCover`,
`exists_selected_of_not_occurs`, `contextRepeatedStar_holds`, `guardSeparation_core`,
`contextEquiv_of_sameRel_sameGuards`, `contextSoundnessShaped_holds`,
`contextSoundnessHitting_holds`, `hits_between_oneStars`, `equivC_selected_right_of_pointCover`
and `contextEquiv_refl` (G1.comp, given S0.* and S1.wire); `exists_selected_of_occurs`,
`exists_selected_perStar`, `contextCompositesExist_holds`, `guardSeparatedAt_of_covers`,
`guardSeparation_holds`, `contextCharacterisationShaped_holds`, `contextBracketing_holds`,
`hittingSeparation_holds`, `contextEquiv_iff_sameHitting`, `contextEquiv_selected_left`,
`contextEquiv_selected_right`, `contextEquiv_trans` and `contextEquiv_selected` (G1.comp, given
S0.*, S1.wire and L.hMGU). Support, proved: `contextEquiv_symm` and `contextEquiv_of_respected`
(S0.interface); T1's numbers, `antiUnify` and its facts,
`exists_fibre_pattern` and the classes of windows with their closure lemmas (S0.pres;
`genSortNat` and `genSortNat_inj` S0.sorts); the stars' relations and fibres, the
empty arrow, covering, the one-star arrows, the splits of typed patterns, the windows,
`sameHitsAt_of_sameHitting` and `unit_arrow_cases` (S0.sequent); the keyed joins, binary and
ternary, the counting step and `pointCover_bracketings` (S0.exec);
`not_splitsWellShaped_of_starRelates`,
`splitsWellShaped_iff_admitsInput_apart` and
`not_equivC_of_rcShaped_of_not_splitsWellShaped` (S0.H3c); `rayTyped_patternStar` (S0.universe);
`psh_empty_point` (S0.psh).

**Imports.** `CaseTyped.ContextualCongruence`, for the statements. `CaseTyped.ContextComposition`,
for admission along a cut (`admitsInput_unique_of_rcShaped`, `exists_admitsInput_of_unifiable`);
through it `CaseTyped.Composition` (`composite_perStarArrows`,
`solvablePair_iff_intermediateValue`), `CaseTyped.AnchoredProbes` and
`CaseTyped.ContextSpecialization` (`admitsInput_of_starJointRel`). `CaseTyped.Exactness`, for the
inversions of values by their head (`isValue_sum_inv`, `isValue_prod_inv`, `inlTerm_ne_inrTerm`)
and the generic point (`genericCtx`, `instanceSet_genericPoint_iff`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## T1: sorted anti-unification -/

section AntiUnification

/-- **A pairing of natural numbers** (support; ledger S0.pres): `2^a (2b + 1)`, injective
(`natPairCode_inj`). It names the variables of an anti-unifier. -/
def natPairCode (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

/-- **The pairing is injective** (support; ledger S0.pres): the power of two and the odd part of a
positive number are unique. -/
theorem natPairCode_inj : ∀ {a a' b b' : Nat}, natPairCode a b = natPairCode a' b' → a = a' ∧ b = b'
  | 0, 0, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
  | 0, a' + 1, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at h
      generalize 2 ^ a' * (2 * b' + 1) = m at h
      omega
  | a + 1, 0, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at h
      generalize 2 ^ a * (2 * b + 1) = m at h
      omega
  | a + 1, a' + 1, b, b', h => by
      have h' : natPairCode a b = natPairCode a' b' := by
        unfold natPairCode at h ⊢
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_right_comm (2 ^ a')] at h
        generalize 2 ^ a * (2 * b + 1) = m at h ⊢
        generalize 2 ^ a' * (2 * b' + 1) = m' at h ⊢
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      exact ⟨by omega, h₂⟩

/-- **A number for each generated type** (support; ledger S0.sorts), injective
(`genSortNat_inj`). -/
def genSortNat : CaseSort genSignature.Base → Nat
  | .one => 0
  | .sum a b => 2 * natPairCode (genSortNat a) (genSortNat b) + 1
  | .prod a b => 2 * natPairCode (genSortNat a) (genSortNat b) + 2
  | .base e => nomatch e

/-- **Distinct generated types have distinct numbers** (support; ledger S0.sorts). -/
theorem genSortNat_inj : ∀ {s s' : CaseSort genSignature.Base},
    genSortNat s = genSortNat s' → s = s'
  | .one, .one, _ => rfl
  | .one, .sum _ _, h => by unfold genSortNat at h; exfalso; omega
  | .one, .prod _ _, h => by unfold genSortNat at h; exfalso; omega
  | .sum _ _, .one, h => by unfold genSortNat at h; exfalso; omega
  | .prod _ _, .one, h => by unfold genSortNat at h; exfalso; omega
  | .sum _ _, .prod _ _, h => by unfold genSortNat at h; exfalso; omega
  | .prod _ _, .sum _ _, h => by unfold genSortNat at h; exfalso; omega
  | .sum a b, .sum a' b', h => by
      have h' : natPairCode (genSortNat a) (genSortNat b) =
          natPairCode (genSortNat a') (genSortNat b') := by
        unfold genSortNat at h
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      rw [genSortNat_inj h₁, genSortNat_inj h₂]
  | .prod a b, .prod a' b', h => by
      have h' : natPairCode (genSortNat a) (genSortNat b) =
          natPairCode (genSortNat a') (genSortNat b') := by
        unfold genSortNat at h
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      rw [genSortNat_inj h₁, genSortNat_inj h₂]
  | .base e, _, _ => nomatch e
  | _, .base e, _ => nomatch e

/-- **A number for each closed value of a generated type** (support; ledger S0.pres), read off
the term along the sort, injective on the values of one sort (`genValueNat_inj`). -/
def genValueNat : CaseSort genSignature.Base → Term signature → Nat
  | .one, _ => 0
  | .sum a b, t =>
      match t with
      | .app (.plain 8) args => 2 * genValueNat a (args ⟨0, by decide⟩)
      | .app (.plain 10) args => 2 * genValueNat b (args ⟨0, by decide⟩) + 1
      | _ => 0
  | .prod a b, t =>
      match t with
      | .app (.plain 12) args =>
          match args ⟨0, by decide⟩ with
          | .app (.plain 1) ps =>
              natPairCode (genValueNat a (ps ⟨0, by decide⟩)) (genValueNat b (ps ⟨1, by decide⟩))
          | _ => 0
      | _ => 0
  | .base e, _ => nomatch e

theorem genValueNat_inl (a b : CaseSort genSignature.Base) (u : Term signature) :
    genValueNat (.sum a b) (inlTerm u) = 2 * genValueNat a u := rfl

theorem genValueNat_inr (a b : CaseSort genSignature.Base) (u : Term signature) :
    genValueNat (.sum a b) (inrTerm u) = 2 * genValueNat b u + 1 := rfl

theorem genValueNat_pair (a b : CaseSort genSignature.Base) (u w : Term signature) :
    genValueNat (.prod a b) (pairTerm u w) = natPairCode (genValueNat a u) (genValueNat b w) := rfl

/-- **Distinct values of one generated type have distinct numbers** (support; ledger S0.pres):
by the sort, with the values' heads (`isValue_sum_inv`, `isValue_prod_inv`). -/
theorem genValueNat_inj : ∀ (s : CaseSort genSignature.Base) {u v : Term signature},
    IsValue genSignature s u → IsValue genSignature s v → genValueNat s u = genValueNat s v → u = v
  | .one, _, _, hu, hv, _ =>
      (eq_unitTerm_of_isValue_one hu).trans (eq_unitTerm_of_isValue_one hv).symm
  | .sum a b, _, _, hu, hv, h => by
      rcases isValue_sum_inv hu with ⟨u', rfl, hu'⟩ | ⟨u', rfl, hu'⟩ <;>
        rcases isValue_sum_inv hv with ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩
      · rw [genValueNat_inl, genValueNat_inl] at h
        rw [genValueNat_inj a hu' hv' (by omega)]
      · rw [genValueNat_inl, genValueNat_inr] at h
        exfalso
        omega
      · rw [genValueNat_inr, genValueNat_inl] at h
        exfalso
        omega
      · rw [genValueNat_inr, genValueNat_inr] at h
        rw [genValueNat_inj b hu' hv' (by omega)]
  | .prod a b, _, _, hu, hv, h => by
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := isValue_prod_inv hu
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := isValue_prod_inv hv
      rw [genValueNat_pair, genValueNat_pair] at h
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h
      rw [genValueNat_inj a hu₁ hv₁ h₁, genValueNat_inj b hu₂ hv₂ h₂]
  | .base e, _, _, _, _, _ => nomatch e

/-- **The variable of a disagreement pair at a sort** (support; ledger S0.pres; the track's brief,
T1: "a variable of ℓ stands for one disagreement pair at one sort"): the name of the variable that
stands for the pair `(u, v)` of values of `s`, a number of the sort and of the two values. Two
positions of one sort where the pair is the same get one variable; the same pair at two sorts gets
two (`disagreementVar_inj`). -/
def disagreementVar (s : CaseSort genSignature.Base) (u v : Term signature) : Nat :=
  natPairCode (genSortNat s) (natPairCode (genValueNat s u) (genValueNat s v))

/-- **A variable stands for one disagreement pair at one sort** (support; ledger S0.pres): the name
determines the sort and the two values. -/
theorem disagreementVar_inj {s s' : CaseSort genSignature.Base} {u v u' v' : Term signature}
    (hu : IsValue genSignature s u) (hv : IsValue genSignature s v)
    (hu' : IsValue genSignature s' u') (hv' : IsValue genSignature s' v')
    (h : disagreementVar s u v = disagreementVar s' u' v') : s = s' ∧ u = u' ∧ v = v' := by
  obtain ⟨h₁, h₂⟩ := natPairCode_inj h
  obtain rfl := genSortNat_inj h₁
  obtain ⟨h₃, h₄⟩ := natPairCode_inj h₂
  exact ⟨rfl, genValueNat_inj s hu hu' h₃, genValueNat_inj s hv hv' h₄⟩

/-- **The anti-unifier of two values of a generated type** (support; ledger S0.pres; the track's
brief, T1): by recursion on the sort. At `1` it is `⋆`; at a sum, two left injections or two right
injections keep their constructor over the anti-unifier of their arguments, and any other two
terms give the variable of their disagreement pair at that sort (`disagreementVar`); at a product,
two pairs give the pair of the anti-unifiers of their components. Two equal values give
themselves. It is a term of the sort under a context that sorts its variables
(`antiUnify_spec`). -/
def antiUnify : CaseSort genSignature.Base → Term signature → Term signature → Term signature
  | .one, _, _ => unitTerm
  | .sum a b, u, v =>
      match u, v with
      | .app (.plain 8) us, .app (.plain 8) vs =>
          inlTerm (antiUnify a (us ⟨0, by decide⟩) (vs ⟨0, by decide⟩))
      | .app (.plain 10) us, .app (.plain 10) vs =>
          inrTerm (antiUnify b (us ⟨0, by decide⟩) (vs ⟨0, by decide⟩))
      | _, _ => .var (disagreementVar (.sum a b) u v)
  | .prod a b, u, v =>
      match u, v with
      | .app (.plain 12) us, .app (.plain 12) vs =>
          match us ⟨0, by decide⟩, vs ⟨0, by decide⟩ with
          | .app (.plain 1) ul, .app (.plain 1) vl =>
              pairTerm (antiUnify a (ul ⟨0, by decide⟩) (vl ⟨0, by decide⟩))
                (antiUnify b (ul ⟨1, by decide⟩) (vl ⟨1, by decide⟩))
          | _, _ => .var (disagreementVar (.prod a b) u v)
      | _, _ => .var (disagreementVar (.prod a b) u v)
  | .base e, _, _ => nomatch e

theorem antiUnify_inl (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inlTerm u) (inlTerm v) = inlTerm (antiUnify a u v) := rfl

theorem antiUnify_inr (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inrTerm u) (inrTerm v) = inrTerm (antiUnify b u v) := rfl

theorem antiUnify_inl_inr (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inlTerm u) (inrTerm v) =
      .var (disagreementVar (.sum a b) (inlTerm u) (inrTerm v)) := rfl

theorem antiUnify_inr_inl (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inrTerm u) (inlTerm v) =
      .var (disagreementVar (.sum a b) (inrTerm u) (inlTerm v)) := rfl

theorem antiUnify_pair (a b : CaseSort genSignature.Base) (u₁ u₂ v₁ v₂ : Term signature) :
    antiUnify (.prod a b) (pairTerm u₁ u₂) (pairTerm v₁ v₂) =
      pairTerm (antiUnify a u₁ v₁) (antiUnify b u₂ v₂) := rfl


/-- **One disagreement variable, sorted and substituted** (support; ledger S0.pres): the context
that sorts the variable of the pair `(u, v)` at `s` alone, with the two substitutions that send it
to `u` and to `v`. -/
theorem disagreementVar_spec {s : CaseSort genSignature.Base} {u v : Term signature}
    (hu : IsValue genSignature s u) (hv : IsValue genSignature s v) (hne : u ≠ v) :
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ s (.var (disagreementVar s u v)) ∧
      Term.subst θ (.var (disagreementVar s u v)) = u ∧
      Term.subst θ' (.var (disagreementVar s u v)) = v ∧
      ∀ n s', Γ n = some s' → ∃ c d, IsValue genSignature s' c ∧ IsValue genSignature s' d ∧
        c ≠ d ∧ n = disagreementVar s' c d ∧ θ n = c ∧ θ' n = d := by
  refine ⟨fun n => if n = disagreementVar s u v then some s else none,
    fun n => if n = disagreementVar s u v then u else .var n,
    fun n => if n = disagreementVar s u v then v else .var n,
    InTWith.var ⟨ite_eq_left rfl, sortInhabited_gen s⟩, ite_eq_left rfl, ite_eq_left rfl,
    fun n s' hn => ?_⟩
  have hn' : (if n = disagreementVar s u v then some s else none) = some s' := hn
  by_cases h : n = disagreementVar s u v
  · rw [ite_eq_left h] at hn'
    cases hn'
    exact ⟨u, v, hu, hv, hne, h, ite_eq_left h, ite_eq_left h⟩
  · rw [ite_eq_right h] at hn'
    cases hn'

/-- **The anti-unifier, with its context and its two substitutions** (support; ledger S0.pres; the
track's brief, T1): for two values `u` and `v` of a generated type `τ`, a sort context `Γ` under
which `antiUnify τ u v` is a term of `T_τ`, and two substitutions that send it to `u` and to `v`,
such that every variable that `Γ` sorts is the variable of one disagreement pair at its sort
(`disagreementVar`), two distinct values of that sort, which the substitutions give. By recursion
on the sort; at a product the two components' contexts and substitutions are merged, and they
agree where both sort a variable, since a variable's name determines its sort and its pair
(`disagreementVar_inj`). No choice. -/
theorem antiUnify_spec : ∀ (τ : CaseSort genSignature.Base) {u v : Term signature},
    IsValue genSignature τ u → IsValue genSignature τ v →
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ τ (antiUnify τ u v) ∧ Term.subst θ (antiUnify τ u v) = u ∧
      Term.subst θ' (antiUnify τ u v) = v ∧
      ∀ n s, Γ n = some s → ∃ c d, IsValue genSignature s c ∧ IsValue genSignature s d ∧ c ≠ d ∧
        n = disagreementVar s c d ∧ θ n = c ∧ θ' n = d
  | .one, u, v, hu, hv => by
      refine ⟨fun _ => none, fun n => .var n, fun n => .var n, InTWith.unit, ?_, ?_,
        fun n s hn => by cases hn⟩
      · rw [eq_unitTerm_of_isValue_one hu]
        exact subst_unitTerm _
      · rw [eq_unitTerm_of_isValue_one hv]
        exact subst_unitTerm _
  | .sum a b, u, v, hu, hv => by
      rcases isValue_sum_inv hu with ⟨u', rfl, hu'⟩ | ⟨u', rfl, hu'⟩ <;>
        rcases isValue_sum_inv hv with ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩
      · obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec a hu' hv'
        refine ⟨Γ, θ, θ', InTWith.inl hT, ?_, ?_, hinv⟩
        · show inlTerm (Term.subst θ (antiUnify a u' v')) = inlTerm u'
          rw [h₁]
        · show inlTerm (Term.subst θ' (antiUnify a u' v')) = inlTerm v'
          rw [h₂]
      · exact disagreementVar_spec hu hv inlTerm_ne_inrTerm
      · exact disagreementVar_spec hu hv fun e => inlTerm_ne_inrTerm e.symm
      · obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec b hu' hv'
        refine ⟨Γ, θ, θ', InTWith.inr hT, ?_, ?_, hinv⟩
        · show inrTerm (Term.subst θ (antiUnify b u' v')) = inrTerm u'
          rw [h₁]
        · show inrTerm (Term.subst θ' (antiUnify b u' v')) = inrTerm v'
          rw [h₂]
  | .prod a b, u, v, hu, hv => by
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := isValue_prod_inv hu
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := isValue_prod_inv hv
      obtain ⟨Γ₁, θ₁, θ₁', hT₁, e₁, e₁', hinv₁⟩ := antiUnify_spec a hu₁ hv₁
      obtain ⟨Γ₂, θ₂, θ₂', hT₂, e₂, e₂', hinv₂⟩ := antiUnify_spec b hu₂ hv₂
      -- the merged context and substitutions: the first component's where it sorts a variable
      have key₁ : ∀ n s, Γ₁ n = some s →
          (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s ∧
          (if (Γ₁ n).isSome then θ₁ n else θ₂ n) = θ₁ n ∧
          (if (Γ₁ n).isSome then θ₁' n else θ₂' n) = θ₁' n := fun n s hn => by
        have hs : (Γ₁ n).isSome = true := by rw [hn]; rfl
        rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
        exact ⟨hn, rfl, rfl⟩
      have key₂ : ∀ n s, Γ₂ n = some s →
          (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s ∧
          (if (Γ₁ n).isSome then θ₁ n else θ₂ n) = θ₂ n ∧
          (if (Γ₁ n).isSome then θ₁' n else θ₂' n) = θ₂' n := fun n s hn => by
        by_cases hs : (Γ₁ n).isSome = true
        · obtain ⟨s', h₁⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨c', d', hc', hd', -, en', hθ', hθ''⟩ := hinv₁ n s' h₁
          obtain ⟨c, d, hc, hd, -, en, hθ, hθ₂'⟩ := hinv₂ n s hn
          obtain ⟨rfl, rfl, rfl⟩ := disagreementVar_inj hc' hd' hc hd (en'.symm.trans en)
          obtain ⟨k₁, k₂, k₃⟩ := key₁ n s' h₁
          exact ⟨k₁, k₂.trans (hθ'.trans hθ.symm), k₃.trans (hθ''.trans hθ₂'.symm)⟩
        · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
          exact ⟨hn, rfl, rfl⟩
      refine ⟨fun n => if (Γ₁ n).isSome then Γ₁ n else Γ₂ n,
        fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n,
        fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n,
        InTWith.pair (hT₁.mono fun x s hx => ⟨(key₁ x s hx.1).1, hx.2⟩)
          (hT₂.mono fun x s hx => ⟨(key₂ x s hx.1).1, hx.2⟩), ?_, ?_, fun n s hn => ?_⟩
      · rw [antiUnify_pair, subst_pairTerm]
        have h₁ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n)
            (antiUnify a u₁ v₁) = u₁ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₁ hx
            exact (key₁ x s hs.1).2.1).trans e₁
        have h₂ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n)
            (antiUnify b u₂ v₂) = u₂ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₂ hx
            exact (key₂ x s hs.1).2.1).trans e₂
        rw [h₁, h₂]
      · rw [antiUnify_pair, subst_pairTerm]
        have h₁ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n)
            (antiUnify a u₁ v₁) = v₁ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₁ hx
            exact (key₁ x s hs.1).2.2).trans e₁'
        have h₂ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n)
            (antiUnify b u₂ v₂) = v₂ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₂ hx
            exact (key₂ x s hs.1).2.2).trans e₂'
        rw [h₁, h₂]
      · have hn' : (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s := hn
        by_cases hs : (Γ₁ n).isSome = true
        · rw [ite_eq_left hs] at hn'
          obtain ⟨c, d, hc, hd, hne, en, hθ, hθ'⟩ := hinv₁ n s hn'
          obtain ⟨-, k₂, k₃⟩ := key₁ n s hn'
          exact ⟨c, d, hc, hd, hne, en, k₂.trans hθ, k₃.trans hθ'⟩
        · rw [ite_eq_right hs] at hn'
          obtain ⟨c, d, hc, hd, hne, en, hθ, hθ'⟩ := hinv₂ n s hn'
          obtain ⟨-, k₂, k₃⟩ := key₂ n s hn'
          exact ⟨c, d, hc, hd, hne, en, k₂.trans hθ, k₃.trans hθ'⟩
  | .base e, _, _, _, _ => nomatch e

/-- **The anti-unifier of the two instances of a typed pattern, instantiated** (support; ledger
S0.pres): for a term `t` of `T_τ` under `Δ` and any substitutions `α`, `β` and `γ`, sending each
variable `y` of sort `s` to the `γ`-instance of the anti-unifier, at `s`, of `α y` and `β y` sends
`t` to the `γ`-instance of the anti-unifier, at `τ`, of `α t` and `β t`. By the typing of `t`: the
anti-unifier follows the constructors that `α t` and `β t` share, which are `t`'s, and a variable
of `t` occurs at positions of its one sort, where the anti-unifier is the same term. So every
instance of the anti-unifier is an instance of `t`: this is its minimality. -/
theorem antiUnify_subst_eq {Δ : SortCtx genSignature} (α β γ : Nat → Term signature)
    {τ : CaseSort genSignature.Base} {t : Term signature} (h : InT genSignature Δ τ t) :
    Term.subst (fun y => match Δ y with
        | some s => Term.subst γ (antiUnify s (α y) (β y))
        | none => .var y) t =
      Term.subst γ (antiUnify τ (Term.subst α t) (Term.subst β t)) := by
  unfold InT at h
  induction h with
  | @var x s hv =>
      show (match Δ x with
        | some s => Term.subst γ (antiUnify s (α x) (β x))
        | none => .var x) = _
      rw [hv.1]
      rfl
  | unit =>
      rw [subst_unitTerm]
      exact (subst_unitTerm γ).symm
  | @inl a b t _ ih =>
      show inlTerm (Term.subst _ t) =
        inlTerm (Term.subst γ (antiUnify a (Term.subst α t) (Term.subst β t)))
      rw [ih]
  | @inr a b t _ ih =>
      show inrTerm (Term.subst _ t) =
        inrTerm (Term.subst γ (antiUnify b (Term.subst α t) (Term.subst β t)))
      rw [ih]
  | pair _ _ ih₁ ih₂ =>
      rw [subst_pairTerm, subst_pairTerm, subst_pairTerm, antiUnify_pair, subst_pairTerm, ih₁, ih₂]
  | @base c _ _ _ => exact nomatch c

/-- **`antiUnify τ u v` is an anti-unifier of `u` and `v`** (support; ledger S0.pres; the track's
brief, T1): under the context of `antiUnify_spec`, it is a term of `T_τ` with both values among
its instances, and every instance of it is an instance of every typed pattern `t` of `T_τ` that
has both. For such a `t`, with `u = α t` and `v = β t`, and an instance `γ ℓ` of the anti-unifier
`ℓ`: the substitution of `antiUnify_subst_eq` sends `t` to `γ ℓ`, a value of `τ`; so it sends each
variable of `t` to a value of its sort (`InTWith.subst_inv`), and off `t`'s variables `α` does. The
two substitutions and the facts about the sorted variables are `antiUnify_spec`'s. -/
theorem isAntiUnifier_antiUnify {τ : CaseSort genSignature.Base} {u v : Term signature}
    (hu : IsValue genSignature τ u) (hv : IsValue genSignature τ v) :
    ∃ Γ : SortCtx genSignature, IsAntiUnifier τ u v Γ (antiUnify τ u v) ∧
      ∃ θ θ' : Nat → Term signature, ClosedSorted genSignature Γ θ ∧
        ClosedSorted genSignature Γ θ' ∧ Term.subst θ (antiUnify τ u v) = u ∧
        Term.subst θ' (antiUnify τ u v) = v ∧ (∀ n s, Γ n = some s → θ n ≠ θ' n) ∧
        ∀ n m s, Γ n = some s → Γ m = some s → θ n = θ m → θ' n = θ' m → n = m := by
  obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec τ hu hv
  have hθ : ClosedSorted genSignature Γ θ := fun n s hn => by
    obtain ⟨c, d, hc, -, -, -, e, -⟩ := hinv n s hn
    rw [e]
    exact hc
  have hθ' : ClosedSorted genSignature Γ θ' := fun n s hn => by
    obtain ⟨c, d, -, hd, -, -, -, e⟩ := hinv n s hn
    rw [e]
    exact hd
  refine ⟨Γ, ⟨hT, ⟨θ, hθ, h₁⟩, ⟨θ', hθ', h₂⟩, ?_⟩, θ, θ', hθ, hθ', h₁, h₂, fun n s hn => ?_,
    fun n m s hn hm e e' => ?_⟩
  · rintro Δ t ht ⟨α, hα, hαu⟩ ⟨β, hβ, hβv⟩ w ⟨γ, hγ, rfl⟩
    have e := antiUnify_subst_eq α β γ ht
    rw [hαu, hβv] at e
    have hval : ∀ {y : Nat} {s : CaseSort genSignature.Base}, t.HasVar y → Δ y = some s →
        IsValue genSignature s (match Δ y with
          | some s => Term.subst γ (antiUnify s (α y) (β y))
          | none => .var y) := fun {y s} hy hs =>
      InTWith.subst_inv (V := Z2Var genSignature Δ) (V' := fun _ _ => False)
        (fun x s₁ s₂ k₁ k₂ => Option.some.inj (k₁.1.symm.trans k₂.1)) ht
        (ζ := fun y => match Δ y with
          | some s => Term.subst γ (antiUnify s (α y) (β y))
          | none => .var y)
        (by rw [e]; exact isValue_subst_of_closedSorted hγ hT) hy ⟨hs, sortInhabited_gen s⟩
    refine ⟨fun y => if y ∈ t.varList then (match Δ y with
        | some s => Term.subst γ (antiUnify s (α y) (β y))
        | none => .var y) else α y, fun y s hy => ?_, ?_⟩
    · show IsValue genSignature s (if y ∈ t.varList then _ else α y)
      by_cases hm : y ∈ t.varList
      · rw [ite_eq_left hm]
        exact hval (Term.hasVar_of_mem_varList hm) hy
      · rw [ite_eq_right hm]
        exact hα y s hy
    · rw [← e]
      exact Term.subst_congr_hasVar _ _ fun y hy => ite_eq_left (Term.mem_varList hy)
  · obtain ⟨c, d, -, -, hne, -, e, e'⟩ := hinv n s hn
    rw [e, e']
    exact hne
  · obtain ⟨c, d, hc, hd, -, en, k, k'⟩ := hinv n s hn
    obtain ⟨c', d', hc', hd', -, em, l, l'⟩ := hinv m s hm
    rw [en, em, ← k, ← k', ← l, ← l', e, e']

/-- **T1, proved: sorted anti-unification** (generated; ledger G1.rel, given S0.*; the statement
`sortedAntiUnification`): the pattern is `antiUnify τ u v` (`isAntiUnifier_antiUnify`). No
`HMGU`, and no choice. -/
theorem sortedAntiUnification_holds : sortedAntiUnification := fun _ _ _ hu hv =>
  let ⟨Γ, h, hθ⟩ := isAntiUnifier_antiUnify hu hv
  ⟨Γ, _, h, hθ⟩

end AntiUnification

/-! ## Per-star arrows: their stars' relations, selected composites, and the pole

The three facts that the track starts from, in the form the proofs use. A star's relation is kept
with its index (`StarRelates`). A selected composite of per-star arrows is a keyed join
(`KeyedJoin`, `keyedJoin_of_selected`): its stars are the pairs of stars whose relations meet, each
once, with the joined relation, whether or not the factors have a star. And the pole sees of a
per-star arrow whether it has a star, whether two of its stars relate one input, and, when none
do, its relation (`equivC_of_pointCover`). -/

section PerStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f f' g g' E E' F F' : RawConstellation signature}

/-- **A star that relates a pair occurs** (support; ledger S0.sequent). -/
theorem StarRelates.occurs {k : Nat} {x z : Term signature} (h : StarRelates κ a b F k x z) :
    Occurs F k := by
  obtain ⟨s, hs, -⟩ := h
  unfold Occurs
  rw [hs]
  rfl

/-- **Stars that are equal relate the same pairs** (support; ledger S0.sequent), whatever their
constellations and indices. -/
theorem starRelates_congr {k k' : Nat} (h : F k = F' k') (x z : Term signature) :
    StarRelates κ a b F k x z ↔ StarRelates κ a b F' k' x z :=
  ⟨fun ⟨s, hs, hr⟩ => ⟨s, h ▸ hs, hr⟩, fun ⟨s, hs, hr⟩ => ⟨s, h.symm ▸ hs, hr⟩⟩

/-- **The relation of an arrow is the union of its stars' relations** (support; ledger
S0.sequent): `jointRel_singleton_iff`, star by star. -/
theorem arrowRel_iff_exists_starRelates (hF : ArrowShape (rootSite 0) (rootSite 1) F)
    {x z : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x z ↔
      ∃ k, StarRelates κ a b F k x z :=
  (jointRel_singleton_iff hF (pairValues x z)).symm.trans
    ⟨fun ⟨k, s, hs, h⟩ => ⟨k, s, hs, h⟩, fun ⟨k, s, hs, h⟩ => ⟨k, s, hs, h⟩⟩

/-- **A star that relates a pair admits its input** (support; ledger S0.sequent):
`admitsInput_of_starJointRel`. -/
theorem StarRelates.admitsInput (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k : Nat}
    {x z : Term signature} (h : StarRelates κ a b F k x z) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k :=
  let ⟨_, hs, hr⟩ := h
  admitsInput_of_starJointRel hF hs hr

/-- **A star that admits an input relates it to some output** (support; ledger S0.sequent):
`exists_starJointRel_of_admitsInput`. -/
theorem exists_starRelates_of_admitsInput (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k : Nat}
    {x : Term signature}
    (h : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k) :
    ∃ z, StarRelates κ a b F k x z :=
  let ⟨s, z, hs, hr⟩ := exists_starJointRel_of_admitsInput hF h
  ⟨z, s, hs, hr⟩

/-- **A typed star of the arrow shape relates the images of its two payloads** (support; ledger
S0.sequent), under any closed sorted substitution for a context that types it. -/
theorem starRelates_of_closedSorted (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p q : Nat}
    {s : RawStar signature} {π t : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hq : F.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    {σ : Nat → Term signature} (hσ : ClosedSorted genSignature Γ σ) :
    StarRelates κ a b F k (Term.subst σ π) (Term.subst σ t) := by
  refine ⟨s, hs, Γ, hΓ, σ, hσ, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
  · rw [hF.star_payload_eq hs hp j hj]
    rfl
  · have hn0 : n = 0 := by
      have h1 : n < 1 := hn
      exact Nat.lt_one_iff.mp h1
    subst hn0
    rw [hF.star_payload_eq hs hq j hj]
    rfl

/-- **Every star of a per-star arrow between generated types relates some pair** (support; ledger
S0.sequent): the sorts are inhabited, so the star's context has a closed sorted substitution, the
generated types' values `genValue` at every sorted variable, as `exists_arrowRel_of_rcShaped`
takes for an R_c-shaped arrow. -/
theorem exists_starRelates_of_occurs (hF : PerStarArrow κ a b F) {k : Nat} (hk : Occurs F k) :
    ∃ x z, StarRelates κ a b F k x z := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hF.typed k s hs
  obtain ⟨p, π, hp⟩ := hF.shape.input k hk
  obtain ⟨q, t, hq⟩ := hF.shape.output k hk
  have hσ : ClosedSorted genSignature Γ fun x => match Γ x with
      | some τ => genValue τ
      | none => .var x := fun x τ hx => by
    show IsValue genSignature τ (match Γ x with | some τ => genValue τ | none => .var x)
    rw [hx]
    exact isValue_genValue τ
  exact ⟨_, _, starRelates_of_closedSorted hF.shape hs hp hq hΓ hσ⟩

/-- **The empty constellation is a per-star arrow** (support; ledger S0.sequent): no star, so
nothing to type or to shape. The domain of the track includes it. -/
theorem perStarArrow_emptyConstellation : PerStarArrow κ a b (emptyConstellation signature) where
  support := ⟨0, fun _ h => by cases h⟩
  typed := typed_empty
  shape := plainArrowShape_empty.shape

/-- **A constellation with no star is the empty constellation** (support; ledger S0.sequent). -/
theorem eq_emptyConstellation_of_forall_not_occurs (h : ∀ k, ¬ Occurs E k) :
    E = emptyConstellation signature := by
  funext k
  cases hk : E k with
  | none => rfl
  | some s => exact absurd (show Occurs E k by unfold Occurs; rw [hk]; rfl) (h k)

/-- **`E` is the join of `f` and `g`, keyed by `key`** (support; ledger S0.exec; HD4e, #58 record
7327782545: "per-output-star joint relation is the existential join of its factor-star relations,
and each compatible pair occurs once"): each star `o` of `E` relates `x` to `z` exactly when the
star `(key o).1` of `f` relates `x` to some `y` that the star `(key o).2` of `g` relates to `z`;
distinct stars of `E` have distinct keys; and every pair of a star of `f` and a star of `g` whose
relations meet is the key of a star of `E`. It reads the stars' relations only, and it holds of the
empty constellation when no two stars meet. -/
def KeyedJoin (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (f g E : RawConstellation signature) (key : Nat → Nat × Nat) : Prop :=
  (∀ o, Occurs E o → ∀ x z, StarRelates κ a c E o x z ↔
      ∃ y, StarRelates κ a b f (key o).1 x y ∧ StarRelates κ b c g (key o).2 y z) ∧
    (∀ o o', Occurs E o → Occurs E o' → key o = key o' → o = o') ∧
    ∀ k j x y z, StarRelates κ a b f k x y → StarRelates κ b c g j y z →
      ∃ o, Occurs E o ∧ key o = (k, j)

/-- **A selected composite of per-star arrows is a per-star arrow and a keyed join** (generated;
ledger G1.comp, given S0.* and S1.wire; the three facts of the track's brief, for the selected
execution; HD4e, #58 record 7327782545; H3c.2, record 7327471280): for per-star
arrows `f : A → B` and `g : B → C` between generated types, with or without a star, every selected
composite `E` is a per-star arrow `A → C`, and the join of `f` and `g` under some key.
- With a star in each, the selected composites are the composites
  (`selectedConservativeNonempty_holds`, through `PlainArrowShape.of_perStarArrow`), whose
  occurrences are the solvable pairs with the joined relations (`composite_perStarArrows`); a pair
  of stars whose relations meet at `y` is solvable (`solvablePair_iff_intermediateValue`).
- With no star in one, the selected composite is the empty constellation
  (`selectedEmptyAbsorbs_holds`), and no two stars meet.
Which case holds is decided classically. -/
theorem keyedJoin_of_selected (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hE : SelectedCompositeExecution b f g E) :
    PerStarArrow κ a c E ∧ ∃ key, KeyedJoin κ a b c f g E key := by
  by_cases hne : (∃ k, Occurs f k) ∧ ∃ j, Occurs g j
  · obtain ⟨hfne, hgne⟩ := hne
    have hE' : CompositeExecution b f g E :=
      ((selectedConservativeNonempty_holds b f g (PlainArrowShape.of_perStarArrow hf)
        (PlainArrowShape.of_perStarArrow hg) hfne hgne).2 E).mp hE
    obtain ⟨hEp, -, pair, hinj, hsolv, hrels⟩ :=
      (composite_perStarArrows ha hb hc hf hfne hg hgne).2 E hE'
    refine ⟨hEp, fun o => if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0),
      fun o ho x z => ?_, fun o o' ho ho' h => ?_, fun k j x y z hxy hyz => ?_⟩
    · have hkey : (if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0)) = pair ⟨o, ho⟩ :=
        dite_eq_left ho
      dsimp only
      rw [hkey]
      obtain ⟨sf, sg, hsf, hsg, hrel⟩ := hrels ⟨o, ho⟩
      have hEo : E o = some (E.starAt ⟨o, ho⟩) := (Option.some_get ho).symm
      constructor
      · rintro ⟨s, hs, h⟩
        obtain rfl : s = E.starAt ⟨o, ho⟩ := Option.some.inj (hs.symm.trans hEo)
        obtain ⟨y, hxy, hyz⟩ := (hrel _).mp h
        exact ⟨y, ⟨sf, hsf, hxy⟩, ⟨sg, hsg, hyz⟩⟩
      · rintro ⟨y, ⟨sf', hsf', hxy⟩, ⟨sg', hsg', hyz⟩⟩
        obtain rfl : sf' = sf := Option.some.inj (hsf'.symm.trans hsf)
        obtain rfl : sg' = sg := Option.some.inj (hsg'.symm.trans hsg)
        exact ⟨_, hEo, (hrel (pairValues x z)).mpr ⟨y, hxy, hyz⟩⟩
    · have h₁ : (if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0)) = pair ⟨o, ho⟩ :=
        dite_eq_left ho
      have h₂ : (if h : (E o').isSome = true then pair ⟨o', h⟩ else (0, 0)) = pair ⟨o', ho'⟩ :=
        dite_eq_left ho'
      exact congrArg Subtype.val (hinj _ _ (h₁.symm.trans (h.trans h₂)))
    · obtain ⟨sf, hsf, hxy'⟩ := hxy
      obtain ⟨sg, hsg, hyz'⟩ := hyz
      have hy : IsValue genSignature B y :=
        (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
          (arrowLocation_sortAt_output.trans hb)
          ((jointRel_singleton_iff hf.shape (pairValues x y)).mp ⟨k, sf, hsf, hxy'⟩)).2
      obtain ⟨o, ho⟩ := (hsolv k j).mp ((solvablePair_iff_intermediateValue hb hf hg).mpr
        ⟨sf, sg, hsf, hsg, y, hy, ⟨x, hxy'⟩, ⟨z, hyz'⟩⟩)
      exact ⟨o.val, o.property, (dite_eq_left o.property).trans ho⟩
  · have hemp : (∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j := by
      by_cases hf0 : ∃ k, Occurs f k
      · exact .inr fun j hj => hne ⟨hf0, j, hj⟩
      · exact .inl fun k hk => hf0 ⟨k, hk⟩
    have hEe : E = emptyConstellation signature :=
      ((selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
        (PlainArrowShape.of_perStarArrow hg) hemp).2 E).mp hE
    subst hEe
    refine ⟨perStarArrow_emptyConstellation, fun _ => (0, 0),
      fun o ho => absurd ho (not_occurs_empty _ o), fun o _ ho => absurd ho (not_occurs_empty _ o),
      fun k j x y z hxy hyz => ?_⟩
    rcases hemp with h | h
    · exact absurd hxy.occurs (h k)
    · exact absurd hyz.occurs (h j)

/-- **`E'` covers `E`, point by point and two stars at a time** (support; ledger S0.sequent): every
pair that a star of `E` relates is related by a star of `E'`; and two pairs that two distinct stars
of `E` relate are related by two distinct stars of `E'`. It compares the stars' relations pointwise,
with no equality of relations and no count: two stars with one relation, three with it, and a
family with a further star inside two others all cover one another. Two arrows that cover each
other are context-equivalent (`contextEquiv_of_pointCover`). -/
def PointCover (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (E E' : RawConstellation signature) : Prop :=
  (∀ k x z, StarRelates κ a b E k x z → ∃ k', StarRelates κ a b E' k' x z) ∧
    ∀ k₁ k₂ x₁ z₁ x₂ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x₁ z₁ → StarRelates κ a b E k₂ x₂ z₂ →
      ∃ k₁' k₂', k₁' ≠ k₂' ∧ StarRelates κ a b E' k₁' x₁ z₁ ∧ StarRelates κ a b E' k₂' x₂ z₂

/-- **A constellation covers itself** (support; ledger S0.sequent). -/
theorem PointCover.refl (E : RawConstellation signature) : PointCover κ a b E E :=
  ⟨fun k _ _ h => ⟨k, h⟩, fun k₁ k₂ _ _ _ _ hne h₁ h₂ => ⟨k₁, k₂, hne, h₁, h₂⟩⟩

/-- **Two stars that relate one input make the splits ill-shaped** (support; ledger S0.H3c; the
lemma the track's brief asks for: "whether a per-star arrow's splits are well-shaped depends only
on which closed inputs each star admits"): both stars admit the input, so their guards have a
common closed instance and unify (`unifiable_of_instanceSet_instanceSet`); both are alternatives of
the split at the input, whose guards `SplitsWellShaped.disjoint` asks not to unify. Such an arrow
fails every test (`not_psh_of_not_splitsWellShaped`). -/
theorem not_splitsWellShaped_of_starRelates (ha : κ a = some A) (hE : PerStarArrow κ a b E)
    {k₁ k₂ : Nat} {x z₁ z₂ : Term signature} (hne : k₁ ≠ k₂) (h₁ : StarRelates κ a b E k₁ x z₁)
    (h₂ : StarRelates κ a b E k₂ x z₂) : ¬ SplitsWellShaped (arrowLocation κ a b) E := by
  intro hsw
  obtain ⟨s₁, Γ₁, p₁, π₁, hs₁, -, hp₁, hx₁⟩ := h₁.admitsInput hE.shape
  obtain ⟨s₂, Γ₂, p₂, π₂, hs₂, -, hp₂, hx₂⟩ := h₂.admitsInput hE.shape
  have hr₁ : E.rayRef k₁ p₁.val = some (LocalisedStellar.siteRay true (rootSite 0) π₁) := by
    rw [rayRef_eq_rayAt hs₁, starRayAt_val, hp₁]
  have hr₂ : E.rayRef k₂ p₂.val = some (LocalisedStellar.siteRay true (rootSite 0) π₂) := by
    rw [rayRef_eq_rayAt hs₂, starRayAt_val, hp₂]
  have hct : (arrowLocation κ a b).IsCaseTyped (rootSite 0) :=
    ⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  exact hsw.disjoint k₁ k₂ (rootSite 0) ⟨hct, ⟨_, _, hr₁⟩, k₂, hne.symm, ⟨_, _, hr₂⟩⟩
    ⟨hct, ⟨_, _, hr₂⟩, k₁, hne, ⟨_, _, hr₁⟩⟩ hne _ _ _ _ hr₁ hr₂
    (unifiable_of_instanceSet_instanceSet hx₁ hx₂)

/-- **A per-star arrow with a star, no two of whose stars relate one input, is R_c-shaped**
(support; ledger S0.sequent): two guards that unify share a closed value that both stars admit
(`exists_admitsInput_of_unifiable`), and each relates it to some output; so the guards are pairwise
non-unifiable, which is what `rcShaped_of_arrowShape` asks beyond the per-star arrow. -/
theorem rcShaped_of_no_overlap (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) (hne : ∃ k, Occurs E k)
    (hno : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x z₁ →
      StarRelates κ a b E k₂ x z₂ → False) : RcShaped κ (arrowPlacement a b) E :=
  rcShaped_of_arrowShape ha hb hE.shape hE.typed hE.support hne
    fun {k k' _ _ _ _} hkk h h' hu => by
      obtain ⟨x, -, hx, hx'⟩ := exists_admitsInput_of_unifiable ha hE.typed h h' hu
      obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hE.shape hx
      obtain ⟨z', hz'⟩ := exists_starRelates_of_admitsInput hE.shape hx'
      exact hno k k' x z z' hkk hz hz'

/-- **The splits of a per-star arrow are well-shaped iff no two of its stars admit one input**
(support; ledger S0.H3c; the lemma the track's brief names: "whether a per-star arrow's splits are
well-shaped depends only on which closed inputs each star admits"): for a per-star arrow between
generated types. (⇒) Two stars that admit one input relate it, each to some output
(`not_splitsWellShaped_of_starRelates`). (⇐) The arrow shape gives one guard per star, one split,
at the input, and even profiles (`ArrowShape.evenProfiles`); and two guards that unify share a
closed value that both stars admit (`exists_admitsInput_of_unifiable`), so the guards are pairwise
non-unifiable. No star is asked, and no choice is used. -/
theorem splitsWellShaped_iff_admitsInput_apart (ha : κ a = some A) (hE : PerStarArrow κ a b E) :
    SplitsWellShaped (arrowLocation κ a b) E ↔
      ∀ k₁ k₂ x, k₁ ≠ k₂ →
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) E x k₁ →
        ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) E x k₂ := by
  constructor
  · intro hsw k₁ k₂ x hne h₁ h₂
    obtain ⟨z₁, hz₁⟩ := exists_starRelates_of_admitsInput hE.shape h₁
    obtain ⟨z₂, hz₂⟩ := exists_starRelates_of_admitsInput hE.shape h₂
    exact not_splitsWellShaped_of_starRelates ha hE hne hz₁ hz₂ hsw
  · intro hno
    have hplus : ∀ {k : Nat} {d : StableSite}, HoldsPlusAt E k d → d = rootSite 0 := by
      rintro k d ⟨p, t, hp⟩
      rcases hE.shape.sign hp with ⟨-, rfl⟩ | ⟨hc, -⟩
      · rfl
      · cases hc
    refine ⟨fun k d _ p p' g g' hg hg' => hE.shape.uniq hg hg',
      fun k k' d hk _ hne p p' g g' hg hg' hu => ?_,
      fun k d d' hd hd' => (hplus hd.2.1).trans (hplus hd'.2.1).symm,
      fun k k' d s s' _ _ hs hs' => hE.shape.evenProfiles hs hs'⟩
    obtain rfl := hplus hk.2.1
    obtain ⟨x, -, hx, hx'⟩ := exists_admitsInput_of_unifiable ha hE.typed hg hg' hu
    exact hno k k' x hne hx hx'

/-- **Data that decide the pole's verdict on a per-star arrow** (generated; ledger G1.eqc, given
S0.*; the three facts of the track's brief, read together): a sufficient condition for `≃_c`, and
not a converse, since two ill-split arrows are `≃_c` whatever their relations and wherever their
stars overlap. Two per-star arrows `E` and `E'` from `A` to `B`, generated types, are `≃_c` when
- they relate the same pairs, each through some star; and
- at each input, two distinct stars of `E` relate it iff two distinct stars of `E'` do.

Then:
- if `E` has no star, neither has `E'`, a star relating some pair, and both are the empty
  constellation;
- if two stars of `E` relate one input, so do two stars of `E'`, and both fail every test
  (`not_splitsWellShaped_of_starRelates`, `equivC_of_not_splitsWellShaped`);
- otherwise both are R_c-shaped with a star (`rcShaped_of_no_overlap`), with one relation, the
  union of their stars', so D1-b applies (`equivC_iff_arrowRel`).
The cases are decided classically. The equality proved is `≃_c` at `⊢ A^⊥, B`. No count of stars
or of classes is read: whether a star relates a pair, and whether two distinct stars relate one
input. -/
theorem equivC_of_poleView (ha : κ a = some A) (hb : κ b = some B) (hE : PerStarArrow κ a b E)
    (hE' : PerStarArrow κ a b E')
    (hrel : ∀ x z, (∃ k, StarRelates κ a b E k x z) ↔ ∃ k, StarRelates κ a b E' k x z)
    (hov : ∀ x, (∃ k₁ k₂ z₁ z₂, k₁ ≠ k₂ ∧ StarRelates κ a b E k₁ x z₁ ∧
        StarRelates κ a b E k₂ x z₂) ↔
      ∃ k₁ k₂ z₁ z₂, k₁ ≠ k₂ ∧ StarRelates κ a b E' k₁ x z₁ ∧ StarRelates κ a b E' k₂ x z₂) :
    EquivC (arrowLocation κ a b) E E' := by
  by_cases hne : ∃ k, Occurs E k
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨x₀, z₀, hr₀⟩ := exists_starRelates_of_occurs hE hk₀
    obtain ⟨k₀', hr₀'⟩ := (hrel x₀ z₀).mp ⟨k₀, hr₀⟩
    by_cases hovE : ∃ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ ∧ StarRelates κ a b E k₁ x z₁ ∧
        StarRelates κ a b E k₂ x z₂
    · obtain ⟨k₁, k₂, x, z₁, z₂, hkk, h₁, h₂⟩ := hovE
      obtain ⟨k₁', k₂', z₁', z₂', hkk', h₁', h₂'⟩ := (hov x).mp ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩
      exact equivC_of_not_splitsWellShaped (not_splitsWellShaped_of_starRelates ha hE hkk h₁ h₂)
        (not_splitsWellShaped_of_starRelates ha hE' hkk' h₁' h₂')
    · have hno : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x z₁ →
          StarRelates κ a b E k₂ x z₂ → False :=
        fun k₁ k₂ x z₁ z₂ hkk h₁ h₂ => hovE ⟨k₁, k₂, x, z₁, z₂, hkk, h₁, h₂⟩
      have hno' : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E' k₁ x z₁ →
          StarRelates κ a b E' k₂ x z₂ → False := fun k₁ k₂ x z₁ z₂ hkk h₁ h₂ => by
        obtain ⟨j₁, j₂, w₁, w₂, hjj, g₁, g₂⟩ := (hov x).mpr ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩
        exact hno j₁ j₂ x w₁ w₂ hjj g₁ g₂
      have hrc := rcShaped_of_no_overlap ha hb hE ⟨k₀, hk₀⟩ hno
      have hrc' := rcShaped_of_no_overlap ha hb hE' ⟨k₀', hr₀'.occurs⟩ hno'
      refine (equivC_iff_arrowRel SortOracle.gen ha hb hrc hrc' ⟨k₀, hk₀⟩
        ⟨k₀', hr₀'.occurs⟩).mpr fun x y => ?_
      rw [arrowRel_iff_exists_starRelates hE.shape, arrowRel_iff_exists_starRelates hE'.shape]
      exact hrel x y
  · have hE0 : E = emptyConstellation signature :=
      eq_emptyConstellation_of_forall_not_occurs fun k hk => hne ⟨k, hk⟩
    have hE0' : E' = emptyConstellation signature :=
      eq_emptyConstellation_of_forall_not_occurs fun k hk => by
        obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hE' hk
        obtain ⟨k', hr'⟩ := (hrel x z).mpr ⟨k, hr⟩
        exact hne ⟨k', hr'.occurs⟩
    rw [hE0, hE0']
    exact fun _ _ => Iff.rfl

/-- **The pole on per-star arrows: two arrows that cover each other are `≃_c`** (generated; ledger
G1.eqc, given S0.*): covering each other, they relate the same pairs, and two distinct stars of
one relate an input iff two distinct stars of the other do, which is enough for the pole's
verdict (`equivC_of_poleView`). The equality proved is `≃_c` at `⊢ A^⊥, B`. -/
theorem equivC_of_pointCover (ha : κ a = some A) (hb : κ b = some B) (hE : PerStarArrow κ a b E)
    (hE' : PerStarArrow κ a b E') (h : PointCover κ a b E E') (h' : PointCover κ a b E' E) :
    EquivC (arrowLocation κ a b) E E' :=
  equivC_of_poleView ha hb hE hE'
    (fun x z => ⟨fun ⟨k, hk⟩ => h.1 k x z hk, fun ⟨k, hk⟩ => h'.1 k x z hk⟩)
    fun x => ⟨fun ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩ =>
        let ⟨j₁, j₂, hjj, g₁, g₂⟩ := h.2 k₁ k₂ x z₁ x z₂ hkk h₁ h₂
        ⟨j₁, j₂, z₁, z₂, hjj, g₁, g₂⟩,
      fun ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩ =>
        let ⟨j₁, j₂, hjj, g₁, g₂⟩ := h'.2 k₁ k₂ x z₁ x z₂ hkk h₁ h₂
        ⟨j₁, j₂, z₁, z₂, hjj, g₁, g₂⟩⟩

/-- **Composition by the selected execution respects covering** (generated; ledger G1.comp, given
S0.* and S1.wire): for per-star arrows `f`, `f'` from `A` to `B` and `g`, `g'` from `B` to `C`,
generated types, with `f'` covering `f` and `g'` covering `g`, every selected composite of `f'`
then `g'` covers every selected composite of `f` then `g`. Both are keyed joins
(`keyedJoin_of_selected`): a pair that a star of the first relates is joined through a star of `f`
and a star of `g`, which the covers send to a star of `f'` and a star of `g'` that meet at the same
middle value, the key of a star of the second; and two distinct stars of the first have distinct
keys, so two distinct stars of `f` or of `g`, which a cover sends to two distinct stars, and those
key two distinct stars of the second. For every selected execution of each; no `HMGU`. -/
theorem pointCover_composite (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hf' : PerStarArrow κ a b f') (hg : PerStarArrow κ b c g)
    (hg' : PerStarArrow κ b c g') (hff : PointCover κ a b f f') (hgg : PointCover κ b c g g')
    (hE : SelectedCompositeExecution b f g E) (hE' : SelectedCompositeExecution b f' g' E') :
    PointCover κ a c E E' := by
  obtain ⟨-, key, hrel, hinj, -⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  obtain ⟨-, key', hrel', -, honto'⟩ := keyedJoin_of_selected ha hb hc hf' hg' hE'
  have one : ∀ {k' j' : Nat} {x y z : Term signature}, StarRelates κ a b f' k' x y →
      StarRelates κ b c g' j' y z → ∃ o', key' o' = (k', j') ∧ StarRelates κ a c E' o' x z := by
    intro k' j' x y z hxy hyz
    obtain ⟨o', ho', hk'⟩ := honto' k' j' x y z hxy hyz
    refine ⟨o', hk', (hrel' o' ho' x z).mpr ⟨y, ?_, ?_⟩⟩
    · rw [hk']
      exact hxy
    · rw [hk']
      exact hyz
  refine ⟨fun o x z ho => ?_, fun o₁ o₂ x₁ z₁ x₂ z₂ hoo h₁ h₂ => ?_⟩
  · obtain ⟨y, hxy, hyz⟩ := (hrel o ho.occurs x z).mp ho
    obtain ⟨k', hxy'⟩ := hff.1 _ x y hxy
    obtain ⟨j', hyz'⟩ := hgg.1 _ y z hyz
    obtain ⟨o', -, ho'⟩ := one hxy' hyz'
    exact ⟨o', ho'⟩
  · obtain ⟨y₁, hxy₁, hyz₁⟩ := (hrel o₁ h₁.occurs x₁ z₁).mp h₁
    obtain ⟨y₂, hxy₂, hyz₂⟩ := (hrel o₂ h₂.occurs x₂ z₂).mp h₂
    have hkey : key o₁ ≠ key o₂ := fun e => hoo (hinj o₁ o₂ h₁.occurs h₂.occurs e)
    by_cases hk : (key o₁).1 = (key o₂).1
    · have hj : (key o₁).2 ≠ (key o₂).2 := fun e => hkey (Prod.ext hk e)
      obtain ⟨j₁', j₂', hjj, g₁, g₂⟩ := hgg.2 _ _ y₁ z₁ y₂ z₂ hj hyz₁ hyz₂
      obtain ⟨k₁', f₁⟩ := hff.1 _ x₁ y₁ hxy₁
      obtain ⟨k₂', f₂⟩ := hff.1 _ x₂ y₂ hxy₂
      obtain ⟨o₁', e₁, r₁⟩ := one f₁ g₁
      obtain ⟨o₂', e₂, r₂⟩ := one f₂ g₂
      exact ⟨o₁', o₂', fun e => hjj (Prod.mk.inj (e₁.symm.trans ((congrArg key' e).trans e₂))).2,
        r₁, r₂⟩
    · obtain ⟨k₁', k₂', hkk, f₁, f₂⟩ := hff.2 _ _ x₁ y₁ x₂ y₂ hk hxy₁ hxy₂
      obtain ⟨j₁', g₁⟩ := hgg.1 _ y₁ z₁ hyz₁
      obtain ⟨j₂', g₂⟩ := hgg.1 _ y₂ z₂ hyz₂
      obtain ⟨o₁', e₁, r₁⟩ := one f₁ g₁
      obtain ⟨o₂', e₂, r₂⟩ := one f₂ g₂
      exact ⟨o₁', o₂', fun e => hkk (Prod.mk.inj (e₁.symm.trans ((congrArg key' e).trans e₂))).1,
        r₁, r₂⟩

/-- **Two per-star arrows that cover each other are context-equivalent** (generated; ledger
G1.comp, given S0.* and S1.wire): `≃_c` (`equivC_of_pointCover`), and in every left, right and
two-sided context, where the selected composites are per-star arrows that cover each other
(`keyedJoin_of_selected`, `pointCover_composite`, with the context covering itself). It is the
soundness that T2, T5 and the fixtures use; T6's hypothesis is weaker. For every selected
execution of each side; no `HMGU`. -/
theorem contextEquiv_of_pointCover (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') (h : PointCover κ a b F F')
    (h' : PointCover κ a b F' F) : ContextEquiv κ a b F F' := by
  refine ⟨equivC_of_pointCover ha hb hF hF' h h', ?_, ?_, ?_⟩
  · intro x X hx p hp E E' hE hE'
    exact equivC_of_pointCover hx hb (keyedJoin_of_selected hx ha hb hp hF hE).1
      (keyedJoin_of_selected hx ha hb hp hF' hE').1
      (pointCover_composite hx ha hb hp hp hF hF' (PointCover.refl p) h hE hE')
      (pointCover_composite hx ha hb hp hp hF' hF (PointCover.refl p) h' hE' hE)
  · intro c C hc g hg E E' hE hE'
    exact equivC_of_pointCover ha hc (keyedJoin_of_selected ha hb hc hF hg hE).1
      (keyedJoin_of_selected ha hb hc hF' hg hE').1
      (pointCover_composite ha hb hc hF hF' hg hg h (PointCover.refl g) hE hE')
      (pointCover_composite ha hb hc hF' hF hg hg h' (PointCover.refl g) hE' hE)
  · intro x c X C hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE'
    have hp₁ := (keyedJoin_of_selected hx ha hb hp hF hE₁).1
    have hp₁' := (keyedJoin_of_selected hx ha hb hp hF' hE₁').1
    have c₁ := pointCover_composite hx ha hb hp hp hF hF' (PointCover.refl p) h hE₁ hE₁'
    have c₁' := pointCover_composite hx ha hb hp hp hF' hF (PointCover.refl p) h' hE₁' hE₁
    exact equivC_of_pointCover hx hc (keyedJoin_of_selected hx hb hc hp₁ hg hE).1
      (keyedJoin_of_selected hx hb hc hp₁' hg hE').1
      (pointCover_composite hx hb hc hp₁ hp₁' hg hg c₁ (PointCover.refl g) hE hE')
      (pointCover_composite hx hb hc hp₁' hp₁ hg hg c₁' (PointCover.refl g) hE' hE)

end PerStar

/-! ## Existence, apart -/

section Existence

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **With a star in each factor and principal unifiers, a selected composite exists** (generated;
ledger G1.comp, given S0.*, S1.wire and L.hMGU): an execution of the wired cut exists at R00's
root relocations (`composite_perStarArrows`), and it is a selected composite
(`selectedConservativeNonempty_holds`). -/
theorem exists_selected_of_occurs (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hfne : ∃ k, Occurs f k) (hgne : ∃ j, Occurs g j) :
    ∃ E, SelectedCompositeExecution b f g E := by
  obtain ⟨E, hE⟩ := (composite_perStarArrows ha hb hc hf hfne hg hgne).1 hMGU _ _
    compositeRelocations_root
  exact ⟨E, ((selectedConservativeNonempty_holds b f g (PlainArrowShape.of_perStarArrow hf)
    (PlainArrowShape.of_perStarArrow hg) hfne hgne).2 E).mpr
    ⟨_, _, compositeRelocations_root, hE⟩⟩

/-- **With no star in one factor, a selected composite exists** (generated; ledger G1.comp, given
S0.* and S1.wire): the empty constellation, with no `HMGU` (`selectedEmptyAbsorbs_holds`). -/
theorem exists_selected_of_not_occurs (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hemp : (∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) :
    ∃ E, SelectedCompositeExecution b f g E :=
  ⟨_, ((selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
    (PlainArrowShape.of_perStarArrow hg) hemp).2 _).mpr rfl⟩

/-- **With principal unifiers, per-star arrows have a selected composite** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU), with or without stars. Which case holds is decided
classically. -/
theorem exists_selected_perStar (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) :
    ∃ E, SelectedCompositeExecution b f g E := by
  by_cases hfne : ∃ k, Occurs f k
  · by_cases hgne : ∃ j, Occurs g j
    · exact exists_selected_of_occurs hMGU ha hb hc hf hg hfne hgne
    · exact exists_selected_of_not_occurs hf hg (.inr fun j hj => hgne ⟨j, hj⟩)
  · exact exists_selected_of_not_occurs hf hg (.inl fun k hk => hfne ⟨k, hk⟩)

/-- **Existence, proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`contextCompositesExist`): `exists_selected_of_occurs` and `exists_selected_of_not_occurs`; and
every selected composite is a per-star arrow and a keyed join (`keyedJoin_of_selected`), whose
relation is the composite of the factors' relations, each the union of its stars'
(`arrowRel_iff_exists_starRelates`). -/
theorem contextCompositesExist_holds : contextCompositesExist := by
  intro κ a b c A B C ha hb hc f g hf hg
  refine ⟨fun ⟨hfne, hgne⟩ hMGU => exists_selected_of_occurs hMGU ha hb hc hf hg hfne hgne,
    fun hemp => exists_selected_of_not_occurs hf hg hemp, fun E hE => ?_⟩
  obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  refine ⟨hEp, fun x z => ?_⟩
  rw [arrowRel_iff_exists_starRelates hEp.shape]
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨y, hxy, hyz⟩ := (hrel o ho.occurs x z).mp ho
    exact ⟨y, (arrowRel_iff_exists_starRelates hf.shape).mpr ⟨_, hxy⟩,
      (arrowRel_iff_exists_starRelates hg.shape).mpr ⟨_, hyz⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates hf.shape).mp hxy
    obtain ⟨j, hj⟩ := (arrowRel_iff_exists_starRelates hg.shape).mp hyz
    obtain ⟨o, ho, hko⟩ := honto k j x y z hk hj
    refine ⟨o, (hrel o ho x z).mpr ⟨y, ?_, ?_⟩⟩
    · rw [hko]
      exact hk
    · rw [hko]
      exact hj

end Existence

/-! ## A star's relation under one typing context, and one-star arrows -/

section TypedStars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F : RawConstellation signature}

/-- **A star's relation does not depend on the context that types it** (support; ledger
S0.sequent): for a star of the arrow shape with the guard `π` and the output `t`, typed under `Γ`,
the star relates `x` to `z` exactly when some closed sorted substitution for `Γ` sends `π` to `x`
and `t` to `z`. `StarJointRel` asks for some typing context; another one agrees with `Γ` on the
variables of `π` and `t` (`InT.ctx_eq`), and off them the generated types' values `genValue`
complete the substitution. -/
theorem starRelates_iff_of_typed (ha : κ a = some A) (hb : κ b = some B)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p q : Nat} {s : RawStar signature}
    {π t : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hq : F.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    (x z : Term signature) :
    StarRelates κ a b F k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = x ∧ Term.subst σ t = z := by
  obtain ⟨jp, hjp, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨jq, hjq, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  constructor
  · rintro ⟨s', hs', Γ₁, hΓ₁, σ₁, hσ₁, hin, hout⟩
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have hπ : InT genSignature Γ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ jp)
    have hπ₁ : InT genSignature Γ₁ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ₁ jp)
    have ht : InT genSignature Γ B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hjq ▸ hΓ jq)
    have ht₁ : InT genSignature Γ₁ B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hjq ▸ hΓ₁ jq)
    refine ⟨fun n => if n ∈ π.varList ++ t.varList then σ₁ n else
      match Γ n with
      | some τ => genValue τ
      | none => .var n, fun n s₀ hn => ?_, ?_, ?_⟩
    · show IsValue genSignature s₀ (if n ∈ π.varList ++ t.varList then σ₁ n else
        match Γ n with
        | some τ => genValue τ
        | none => .var n)
      by_cases hm : n ∈ π.varList ++ t.varList
      · rw [ite_eq_left hm]
        rcases List.mem_append.mp hm with h | h
        · exact hσ₁ n s₀ ((hπ.ctx_eq hπ₁ (Term.hasVar_of_mem_varList h)).symm.trans hn)
        · exact hσ₁ n s₀ ((ht.ctx_eq ht₁ (Term.hasVar_of_mem_varList h)).symm.trans hn)
      · rw [ite_eq_right hm, hn]
        exact isValue_genValue s₀
    · exact (Term.subst_congr_hasVar _ _ fun n hn =>
        ite_eq_left (List.mem_append.mpr (.inl (Term.mem_varList hn)))).trans (hin jp π hjp)
    · exact (Term.subst_congr_hasVar _ _ fun n hn =>
        ite_eq_left (List.mem_append.mpr (.inr (Term.mem_varList hn)))).trans
          (hout 0 Nat.one_pos jq t hjq)
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact starRelates_of_closedSorted hF hs hp hq hΓ hσ

/-- **Admission under one typing context** (support; ledger S0.sequent): a star of the arrow shape
with the guard `π`, typed under `Γ`, admits `x` exactly when `x` is a closed instance of `π` under
`Γ`, whichever context `AdmitsInput` takes (`starRelates_iff_of_typed`). -/
theorem admitsInput_iff_of_typed (ha : κ a = some A) (hb : κ b = some B)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p : Nat} {s : RawStar signature}
    {π : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    (x : Term signature) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
      InstanceSet genSignature Γ π x := by
  have hk : Occurs F k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨q, t, hq⟩ := hF.output k hk
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hF h
    obtain ⟨σ, hσ, hx, -⟩ := (starRelates_iff_of_typed ha hb hF hs hp hq hΓ x z).mp hz
    exact ⟨σ, hσ, hx⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (starRelates_of_closedSorted hF hs hp hq hΓ hσ).admitsInput hF

end TypedStars

section OneStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a : Nat}
  {U A : CaseSort genSignature.Base} {π t : Term signature}

/-- **The star of a one-star arrow** (support; ledger S0.sequent), at index `0`. -/
theorem oneStarArrow_zero (π t : Term signature) :
    oneStarArrow π t 0 = some (groundStar π t) := rfl

/-- **A one-star arrow has its star at `0` alone** (support; ledger S0.sequent). -/
theorem occurs_oneStarArrow {k : Nat} : Occurs (oneStarArrow π t) k ↔ k = 0 := by
  unfold oneStarArrow
  rw [occurs_groundSplit]
  exact Nat.lt_one_iff

/-- **The rays of a one-star arrow** (support; ledger S0.sequent): its guard at `(0, 0)` and its
output at `(0, 1)`. -/
theorem rayRef_oneStarArrow (π t : Term signature) :
    (oneStarArrow π t).rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      (oneStarArrow π t).rayRef 0 1 = some (LocalisedStellar.siteRay false (rootSite 1) t) :=
  ⟨rayRef_groundSplit.mpr ⟨π, rfl, .inl ⟨rfl, rfl⟩⟩,
    rayRef_groundSplit.mpr ⟨π, rfl, .inr ⟨rfl, rfl⟩⟩⟩

/-- **The star `[+i(π), −o(t)]` is typed** (support; ledger S0.universe), at the arrows' location,
under a context that puts `π` in `T_U` and `t` in `T_A`: `rayTyped_groundStar` for a guard that
need not be closed. -/
theorem rayTyped_patternStar (hu : κ u = some U) (ha : κ a = some A) {Γ : SortCtx genSignature}
    (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t) (j : Fin (groundStar π t).1) :
    RayTyped genSignature (arrowLocation κ u a) Γ ((groundStar π t).2 j) := by
  show RayTyped genSignature _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨U, arrowLocation_sortAt_input.trans hu, hπ⟩⟩
  · exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨A, arrowLocation_sortAt_output.trans ha, ht⟩⟩

/-- **A one-star arrow of typed patterns is a per-star arrow** (support; ledger S0.sequent): with
the guard in `T_U` and the output in `T_A` under one context. -/
theorem perStarArrow_oneStarArrow (hu : κ u = some U) (ha : κ a = some A)
    {Γ : SortCtx genSignature} (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t) :
    PerStarArrow κ u a (oneStarArrow π t) where
  support := ⟨_, supportBelow_groundSplit⟩
  typed k s hs := by
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcπ : c = π := by
      have hmem := List.mem_of_getElem? hc
      exact List.mem_singleton.mp hmem
    subst hcπ
    exact ⟨Γ, rayTyped_patternStar hu ha hπ ht⟩
  shape := arrowShape_groundSplit

/-- **The relation of a one-star arrow of typed patterns** (support; ledger S0.sequent): its star,
at `0`, relates `x` to `z` exactly when a closed sorted substitution for its context sends the
guard to `x` and the output to `z` (`starRelates_iff_of_typed`). -/
theorem starRelates_oneStarArrow_iff (hu : κ u = some U) (ha : κ a = some A)
    {Γ : SortCtx genSignature} (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t)
    {k : Nat} (x z : Term signature) :
    StarRelates κ u a (oneStarArrow π t) k x z ↔
      k = 0 ∧ ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = x ∧ Term.subst σ t = z := by
  constructor
  · intro h
    obtain rfl := occurs_oneStarArrow.mp h.occurs
    exact ⟨rfl, (starRelates_iff_of_typed hu ha arrowShape_groundSplit (oneStarArrow_zero π t)
      (rayRef_oneStarArrow π t).1 (rayRef_oneStarArrow π t).2
      (rayTyped_patternStar hu ha hπ ht) x z).mp h⟩
  · rintro ⟨rfl, h⟩
    exact (starRelates_iff_of_typed hu ha arrowShape_groundSplit (oneStarArrow_zero π t)
      (rayRef_oneStarArrow π t).1 (rayRef_oneStarArrow π t).2
      (rayTyped_patternStar hu ha hπ ht) x z).mpr h

end OneStar

/-! ## T5: a third copy of a repeated star -/

section RepeatedStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' : RawConstellation signature}

/-- **A per-star arrow with a further copy of one of its stars is a per-star arrow** (support;
ledger S0.sequent): every star of the new constellation is a star of the old one, at some index,
so it is typed and has the arrow shape, and the support grows by the one index. -/
theorem perStarArrow_addCopy {s : RawStar signature} {k₁ n : Nat} (hF : PerStarArrow κ a b F)
    (h₁ : F k₁ = some s) (hF' : ∀ m, F' m = if m = n then some s else F m) :
    PerStarArrow κ a b F' := by
  have hFn : F' n = F k₁ := by
    rw [hF' n, h₁]
    exact ite_eq_left rfl
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hidx : ∀ m, ∃ m', F' m = F m' := fun m => by
    by_cases hm : m = n
    · exact ⟨k₁, hm ▸ hFn⟩
    · exact ⟨m, hFm m hm⟩
  have hocc : ∀ {m m' : Nat}, F' m = F m' → Occurs F' m → Occurs F m' := fun {m m'} e hm => by
    unfold Occurs at hm ⊢
    rw [← e]
    exact hm
  obtain ⟨N, hN⟩ := hF.support
  refine ⟨⟨N + n + 1, fun m hm => ?_⟩, fun m s' hs' => ?_, ⟨fun {m p _ _ _} h => ?_,
    fun m hm => ?_, fun m hm => ?_, fun {m p p' _ _ _ _} h h' => ?_⟩⟩
  · by_cases hmn : m = n
    · omega
    · have := hN m (hocc (hFm m hmn) hm)
      omega
  · obtain ⟨m', e⟩ := hidx m
    exact hF.typed m' s' (e ▸ hs')
  · obtain ⟨m', e⟩ := hidx m
    exact hF.shape.sign ((rayRef_congr e p).symm.trans h)
  · obtain ⟨m', e⟩ := hidx m
    obtain ⟨p, π, hp⟩ := hF.shape.input m' (hocc e hm)
    exact ⟨p, π, (rayRef_congr e p).trans hp⟩
  · obtain ⟨m', e⟩ := hidx m
    obtain ⟨p, t, hp⟩ := hF.shape.output m' (hocc e hm)
    exact ⟨p, t, (rayRef_congr e p).trans hp⟩
  · obtain ⟨m', e⟩ := hidx m
    exact hF.shape.uniq ((rayRef_congr e p).symm.trans h) ((rayRef_congr e p').symm.trans h')

/-- **T5, proved: a third copy of a repeated star is not observable** (generated; ledger G1.comp,
given S0.* and S1.wire; the statement `contextRepeatedStar`): `F` and `F'` cover each other
(`PointCover`), so they are context-equivalent (`contextEquiv_of_pointCover`). `F'` covers `F` by
the same indices. `F` covers `F'` by sending the new index to the first copy, or to the second
when the other star of a pair is the first copy: the two copies are one star, so they relate the
same pairs. For every selected execution of each side; no `HMGU`. -/
theorem contextRepeatedStar_holds : contextRepeatedStar := by
  intro κ a b A B ha hb F F' s k₁ k₂ n hF hkk h₁ h₂ hn hF'
  have hP' := perStarArrow_addCopy hF h₁ hF'
  have hFn : F' n = F k₁ := by
    rw [hF' n, h₁]
    exact ite_eq_left rfl
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hne : ∀ {m : Nat} {x z : Term signature}, StarRelates κ a b F m x z → m ≠ n :=
    fun {m x z} h e => by
      obtain ⟨s', hs', -⟩ := h
      rw [e, hn] at hs'
      cases hs'
  have img : ∀ {m : Nat} {x z : Term signature}, m ≠ n → StarRelates κ a b F' m x z →
      StarRelates κ a b F m x z := fun hm h => (starRelates_congr (hFm _ hm) _ _).mp h
  have copy₁ : ∀ {x z : Term signature}, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₁ x z := fun h => (starRelates_congr hFn _ _).mp h
  have copy₂ : ∀ {x z : Term signature}, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₂ x z :=
    fun h => (starRelates_congr (hFn.trans (h₁.trans h₂.symm)) _ _).mp h
  refine ⟨hP', contextEquiv_of_pointCover ha hb hF hP'
    ⟨fun m x z h => ⟨m, (starRelates_congr (hFm m (hne h)) x z).mpr h⟩,
      fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ⟨m₁, m₂, hmm,
        (starRelates_congr (hFm m₁ (hne g₁)) x₁ z₁).mpr g₁,
        (starRelates_congr (hFm m₂ (hne g₂)) x₂ z₂).mpr g₂⟩⟩
    ⟨fun m x z h => ?_, fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ?_⟩⟩
  · by_cases hm : m = n
    · rw [hm] at h
      exact ⟨k₁, copy₁ h⟩
    · exact ⟨m, img hm h⟩
  · by_cases hm₁ : m₁ = n
    · have hm₂ : m₂ ≠ n := fun e => hmm (hm₁.trans e.symm)
      rw [hm₁] at g₁
      by_cases hk : m₂ = k₁
      · exact ⟨k₂, m₂, fun e => hkk (hk.symm.trans e.symm), copy₂ g₁, img hm₂ g₂⟩
      · exact ⟨k₁, m₂, fun e => hk e.symm, copy₁ g₁, img hm₂ g₂⟩
    · by_cases hm₂ : m₂ = n
      · rw [hm₂] at g₂
        by_cases hk : m₁ = k₁
        · exact ⟨m₁, k₂, fun e => hkk (hk.symm.trans e), img hm₁ g₁, copy₂ g₂⟩
        · exact ⟨m₁, k₁, hk, img hm₁ g₁, copy₁ g₂⟩
      · exact ⟨m₁, m₂, hmm, img hm₁ g₁, img hm₂ g₂⟩

end RepeatedStar

/-! ## T3: separation by guards -/

section GuardSeparation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b : Nat}
  {U A B : CaseSort genSignature.Base} {G G' F F' : RawConstellation signature}

/-- **`G` covers `x` and `x'` with one star, and `G'` with two** (support; ledger S0.sequent; the
track's brief, T3: "two inputs that one of them covers with one star and the other with two"): one
star of `G` admits both inputs, and two distinct stars of `G'` admit them, one each. -/
def CoversOneTwo (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (G G' : RawConstellation signature) (x x' : Term signature) : Prop :=
  (∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x' k) ∧
    ∃ k k', k ≠ k' ∧ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x' k'

/-- **The separating context, from any type** (generated; ledger G1.comp, given S0.* and S1.wire;
the track's brief, T3, with the context's source and guard left free): let `G`, R_c-shaped, cover
`x` and `x'` with one star, `G'`, a per-star arrow, cover them with two, `ℓ` be an anti-unifier of
`x` and `x'`, and `c` be a closed value of a generated type `U`. Then `p = [+i(c), −o(ℓ)]` is a
per-star arrow `U → A`, and
- every selected composite of `p` then `G` is R_c-shaped with exactly one star, which relates `c`
  to some output: the instances of `ℓ` are instances of the guard of `G`'s covering star
  (minimality, under one typing context: `admitsInput_iff_of_typed`), which no other star of `G`
  admits (`admitsInput_unique_of_rcShaped`), so the composite's stars all have the key of that one
  star (`keyedJoin_of_selected`);
- every selected composite of `p` then `G'` has two distinct stars that relate `c`, one through
  each of the two covering stars of `G'`, so its splits are ill-shaped
  (`not_splitsWellShaped_of_starRelates`).
For every selected execution; existence is apart (`exists_selected_perStar`). -/
theorem guardSeparation_core (hu : κ u = some U) (ha : κ a = some A) (hb : κ b = some B)
    {c : Term signature} (hc : IsValue genSignature U c)
    (hG : RcShaped κ (arrowPlacement a b) G) (hG' : PerStarArrow κ a b G')
    {x x' : Term signature} {Γ : SortCtx genSignature} {ℓ : Term signature}
    (hℓ : IsAntiUnifier A x x' Γ ℓ) {k : Nat}
    (hk : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x k)
    (hk' : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x' k)
    {k₁ k₂ : Nat} (hkk : k₁ ≠ k₂)
    (h₁ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x k₁)
    (h₂ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x' k₂) :
    PerStarArrow κ u a (oneStarArrow c ℓ) ∧
      (∀ E, SelectedCompositeExecution a (oneStarArrow c ℓ) G E →
        RcShaped κ (arrowPlacement u b) E ∧
          ∃ o z, StarRelates κ u b E o c z ∧ ∀ o', Occurs E o' → o' = o) ∧
      ∀ E', SelectedCompositeExecution a (oneStarArrow c ℓ) G' E' →
        ¬ SplitsWellShaped (arrowLocation κ u b) E' := by
  obtain ⟨hℓT, hℓx, hℓx', hmin⟩ := hℓ
  have hcT : InT genSignature Γ U c := InTWith.mono (fun _ _ h => h.elim) hc
  have hp : PerStarArrow κ u a (oneStarArrow c ℓ) := perStarArrow_oneStarArrow hu ha hcT hℓT
  have hGp := perStarArrow_of_rcShaped ha hG
  -- the context's star relates `c`, and nothing else, to exactly the instances of `ℓ`
  have hprel : ∀ {j : Nat} {x₀ y : Term signature},
      StarRelates κ u a (oneStarArrow c ℓ) j x₀ y ↔
        j = 0 ∧ x₀ = c ∧ InstanceSet genSignature Γ ℓ y := by
    intro j x₀ y
    rw [starRelates_oneStarArrow_iff hu ha hcT hℓT]
    constructor
    · rintro ⟨rfl, σ, hσ, rfl, rfl⟩
      exact ⟨rfl, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ, σ, hσ, rfl⟩
    · rintro ⟨rfl, hx₀, σ, hσ, rfl⟩
      exact ⟨rfl, σ, hσ,
        (LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ).trans hx₀.symm, rfl⟩
  refine ⟨hp, fun E hE => ?_, fun E' hE' => ?_⟩
  · obtain ⟨hEp, key, hrel, hinj, honto⟩ := keyedJoin_of_selected hu ha hb hp hGp hE
    -- every instance of `ℓ` is admitted by the star `k` of `G`
    obtain ⟨s, Γk, pk, π, hs, hΓk, hpk, hxk⟩ := id hk
    have hrk : G.rayRef k pk.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hpk]
    have hπ : InT genSignature Γk A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hpk ▸ hΓk pk)
    have hxk' : InstanceSet genSignature Γk π x' :=
      (admitsInput_iff_of_typed ha hb hGp.shape hs hrk hΓk x').mp hk'
    have hadm : ∀ {y : Term signature}, InstanceSet genSignature Γ ℓ y →
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G y k :=
      fun {y} hy => ⟨s, Γk, pk, π, hs, hΓk, hpk, hmin Γk π hπ hxk hxk' y hy⟩
    -- so the key of every star of the composite is `(0, k)`
    have hkey : ∀ o, Occurs E o → key o = (0, k) := fun o ho => by
      obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hEp ho
      obtain ⟨y, hxy, hyz⟩ := (hrel o ho x₀ z).mp hr
      obtain ⟨h0, -, hy⟩ := hprel.mp hxy
      exact Prod.ext h0
        (admitsInput_unique_of_rcShaped ha hG (hyz.admitsInput hGp.shape) (hadm hy))
    obtain ⟨z₀, hz₀⟩ := exists_starRelates_of_admitsInput hGp.shape hk
    obtain ⟨o, ho, hko⟩ := honto 0 k c x z₀ (hprel.mpr ⟨rfl, rfl, hℓx⟩) hz₀
    have huniq : ∀ o', Occurs E o' → o' = o := fun o' ho' =>
      hinj o' o ho' ho ((hkey o' ho').trans hko.symm)
    refine ⟨rcShaped_of_no_overlap hu hb hEp ⟨o, ho⟩ fun k₁ k₂ _ _ _ hne h₁ h₂ =>
      hne ((huniq k₁ h₁.occurs).trans (huniq k₂ h₂.occurs).symm), o, z₀, ?_, huniq⟩
    refine (hrel o ho c z₀).mpr ⟨x, ?_, ?_⟩
    · rw [hko]
      exact hprel.mpr ⟨rfl, rfl, hℓx⟩
    · rw [hko]
      exact hz₀
  · obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected hu ha hb hp hG' hE'
    obtain ⟨z₁, hz₁⟩ := exists_starRelates_of_admitsInput hG'.shape h₁
    obtain ⟨z₂, hz₂⟩ := exists_starRelates_of_admitsInput hG'.shape h₂
    obtain ⟨o₁, ho₁, hk₁⟩ := honto 0 k₁ c x z₁ (hprel.mpr ⟨rfl, rfl, hℓx⟩) hz₁
    obtain ⟨o₂, ho₂, hk₂⟩ := honto 0 k₂ c x' z₂ (hprel.mpr ⟨rfl, rfl, hℓx'⟩) hz₂
    have hoo : o₁ ≠ o₂ := fun e =>
      hkk (Prod.mk.inj (hk₁.symm.trans ((congrArg key e).trans hk₂))).2
    have r₁ : StarRelates κ u b E' o₁ c z₁ := by
      refine (hrel o₁ ho₁ c z₁).mpr ⟨x, ?_, ?_⟩
      · rw [hk₁]
        exact hprel.mpr ⟨rfl, rfl, hℓx⟩
      · rw [hk₁]
        exact hz₁
    have r₂ : StarRelates κ u b E' o₂ c z₂ := by
      refine (hrel o₂ ho₂ c z₂).mpr ⟨x', ?_, ?_⟩
      · rw [hk₂]
        exact hprel.mpr ⟨rfl, rfl, hℓx'⟩
      · rw [hk₂]
        exact hz₂
    exact not_splitsWellShaped_of_starRelates hu hEp hoo r₁ r₂

/-- **The separation at two inputs, from the cover** (generated; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; `GuardSeparatedAt`, from `guardSeparation_core` at `U = 1` and `c = ⋆`): if
`G`, R_c-shaped, covers the values `x` and `x'` of `A` with one star and the per-star arrow `G'`
covers them with two, then, with `ℓ = antiUnify A x x'` (T1) and `p = [+i(⋆), −o(ℓ)]`, every
selected composite of `p` then `G` is a member of `⊢ 1^⊥, B`, being R_c-shaped with a star that
admits `⋆`, the one value of `1` (`arrowSequent_iff_rcShaped_exhaustiveAt`); every selected
composite of `p` then `G'` fails every test (`not_psh_of_not_splitsWellShaped`); and both exist
under `HMGU`. The fixture `fixtureCollapseGuards` is an instance. -/
theorem guardSeparatedAt_of_covers (hu : κ u = some .one) (ha : κ a = some A)
    (hb : κ b = some B) (hG : RcShaped κ (arrowPlacement a b) G) (hG' : PerStarArrow κ a b G')
    {x x' : Term signature} (hx : IsValue genSignature A x) (hx' : IsValue genSignature A x')
    (h : CoversOneTwo κ a b G G' x x') : GuardSeparatedAt κ u a b A G G' x x' := by
  obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := id h
  obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
  obtain ⟨hp, hmem, hfail⟩ := guardSeparation_core hu ha hb
    (InTWith.unit : IsValue genSignature .one unitTerm) hG hG' hℓ hk hk' hkk h₁ h₂
  refine ⟨h.1, h.2, Γ, _, hℓ, hp, fun E hE => ?_,
    fun E' hE' T => not_psh_of_not_splitsWellShaped (hfail E' hE'),
    fun hMGU => ⟨exists_selected_perStar hMGU hu ha hb hp (perStarArrow_of_rcShaped ha hG),
      exists_selected_perStar hMGU hu ha hb hp hG'⟩⟩
  obtain ⟨hrc, o, z, hr, -⟩ := hmem E hE
  refine (arrowSequent_iff_rcShaped_exhaustiveAt hu hb).mpr
    ⟨hrc, exhaustiveAt_iff_admitsInput.mpr fun v hv => ⟨o, ?_⟩⟩
  rw [eq_unitTerm_of_isValue_one hv]
  exact hr.admitsInput (perStarArrow_of_rcShaped hu hrc).shape

/-- **An unmatched star gives two inputs covered with one star and with two** (support; ledger
S0.sequent): for R_c-shaped arrows `F` and `F'` with `R_F ⊆ R_{F'}` and `R_{F'} ⊆ R_F`, if no star
of `F'` admits exactly the inputs that the star `k` of `F` admits, there are two closed inputs
that one of the two arrows covers with one star and the other with two. The star `k` admits some
`x`, which a star `j` of `F'` admits too, the relations being equal; `j` and `k` differ at some
`x'`; and whichever of them does not admit `x'`, another star of its arrow does. Classical. -/
theorem exists_coversOneTwo_of_unmatched (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') {k : Nat} (hk : Occurs F k)
    (hno : ∀ k', Occurs F' k' → ¬ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')) :
    ∃ x x', IsValue genSignature A x ∧ IsValue genSignature A x' ∧
      (CoversOneTwo κ a b F F' x x' ∨ CoversOneTwo κ a b F' F x x') := by
  have hFp := perStarArrow_of_rcShaped ha hF
  have hFp' := perStarArrow_of_rcShaped ha hF'
  -- an input that a star of one admits is a value, and a star of the other admits it
  have move : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      PerStarArrow κ a b G' →
      (∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) G x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) G' x y) →
      ∀ {x : Term signature} {j : Nat},
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x j →
        IsValue genSignature A x ∧
          ∃ j', AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x j' := by
    intro G G' hG hG' h x j hx
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hG.shape hx
    have har := (arrowRel_iff_exists_starRelates hG.shape).mpr ⟨_, hz⟩
    obtain ⟨j', hj'⟩ := (arrowRel_iff_exists_starRelates hG'.shape).mp (h _ _ har)
    exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) har).1, j', hj'.admitsInput hG'.shape⟩
  obtain ⟨x, z, hxz⟩ := exists_starRelates_of_occurs hFp hk
  have hxk := hxz.admitsInput hFp.shape
  obtain ⟨hxv, j, hxj⟩ := move hFp hFp' (fun x y => (hrel x y).mp) hxk
  have hj : Occurs F' j := by
    obtain ⟨s, _, _, _, hs, _⟩ := hxj
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨x', hx'⟩ := Classical.not_forall.mp (hno j hj)
  by_cases hA : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x' k
  · have hnB : ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x' j :=
      fun hB => hx' ⟨fun _ => hB, fun _ => hA⟩
    obtain ⟨hx'v, j', hx'j'⟩ := move hFp hFp' (fun x y => (hrel x y).mp) hA
    refine ⟨x, x', hxv, hx'v, .inl ⟨⟨k, hxk, hA⟩, j, j', fun e => hnB ?_, hxj, hx'j'⟩⟩
    rw [e]
    exact hx'j'
  · have hB : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x' j :=
      Classical.byContradiction fun hnB => hx' ⟨fun h => absurd h hA, fun h => absurd h hnB⟩
    obtain ⟨hx'v, k', hx'k'⟩ := move hFp' hFp (fun x y => (hrel x y).mpr) hB
    refine ⟨x, x', hxv, hx'v, .inr ⟨⟨j, hxj, hB⟩, k, k', fun e => hA ?_, hxk, hx'k'⟩⟩
    rw [e]
    exact hx'k'

/-- **Not the same guards: two inputs covered with one star and with two** (support; ledger
S0.sequent): for R_c-shaped arrows with the same relation and not the same guards, a star of one
has no star of the other admitting the same inputs, so `exists_coversOneTwo_of_unmatched` applies,
one way round or the other. Classical. -/
theorem exists_coversOneTwo_of_not_sameGuards (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') (hng : ¬ SameGuards κ a b F F') :
    ∃ x x', IsValue genSignature A x ∧ IsValue genSignature A x' ∧
      (CoversOneTwo κ a b F F' x x' ∨ CoversOneTwo κ a b F' F x x') := by
  by_cases hP : ∀ k, Occurs F k → ∃ k', Occurs F' k' ∧ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')
  · obtain ⟨k', hk'⟩ := Classical.not_forall.mp fun hQ => hng ⟨hP, hQ⟩
    obtain ⟨hocc, hno⟩ := Classical.not_imp.mp hk'
    obtain ⟨x, x', hx, hx', h⟩ := exists_coversOneTwo_of_unmatched ha hb hF' hF
      (fun x y => (hrel x y).symm) hocc fun k hk hall => hno ⟨k, hk, fun x => (hall x).symm⟩
    exact ⟨x, x', hx, hx', h.symm⟩
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp hP
    obtain ⟨hocc, hno⟩ := Classical.not_imp.mp hk
    exact exists_coversOneTwo_of_unmatched ha hb hF hF' hrel hocc
      fun k' hk' hall => hno ⟨k', hk', hall⟩

/-- **T3, proved: separation by guards** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the statement `guardSeparation`): the two inputs are
`exists_coversOneTwo_of_not_sameGuards`', and the separation is `guardSeparatedAt_of_covers`, with
T1's pattern. For every selected execution; existence under `HMGU`, in `GuardSeparatedAt`. -/
theorem guardSeparation_holds : guardSeparation := by
  intro κ u a b A B hu ha hb F F' hF hF' hrel hng
  obtain ⟨x, x', hx, hx', h | h⟩ := exists_coversOneTwo_of_not_sameGuards ha hb hF hF' hrel hng
  · exact ⟨x, x', hx, hx', .inl (guardSeparatedAt_of_covers hu ha hb hF
      (perStarArrow_of_rcShaped ha hF') hx hx' h)⟩
  · exact ⟨x, x', hx, hx', .inr (guardSeparatedAt_of_covers hu ha hb hF'
      (perStarArrow_of_rcShaped ha hF) hx hx' h)⟩

end GuardSeparation

/-! ## T2 and T4: R_c-shaped arrows -/

section Shaped

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {E E' F F' : RawConstellation signature}

/-- **An R_c-shaped arrow is covered by an arrow with its relation and its guards** (support;
ledger S0.sequent): for `F` R_c-shaped and `F'` a per-star arrow with `R_F ⊆ R_{F'}`, such that
every star of `F'` has a star of `F` admitting the same inputs, `F'` covers `F` (`PointCover`). A
pair that a star of `F` relates is in `R_F`, so a star of `F'` relates it. And two pairs of two
distinct stars of `F` are not related by one star `j` of `F'`: the star of `F` that admits what `j`
admits would admit both inputs, so it would be both stars, an R_c-shaped arrow having one star
that admits each input (`admitsInput_unique_of_rcShaped`). -/
theorem pointCover_of_sameRel_sameGuards (ha : κ a = some A)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : PerStarArrow κ a b F')
    (hrel : ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F' x y)
    (hg : ∀ k', Occurs F' k' → ∃ k, Occurs F k ∧ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')) :
    PointCover κ a b F F' := by
  have hFp := perStarArrow_of_rcShaped ha hF
  have one : ∀ {k : Nat} {x z : Term signature}, StarRelates κ a b F k x z →
      ∃ k', StarRelates κ a b F' k' x z := fun h =>
    (arrowRel_iff_exists_starRelates hF'.shape).mp
      (hrel _ _ ((arrowRel_iff_exists_starRelates hFp.shape).mpr ⟨_, h⟩))
  refine ⟨fun k x z h => one h, fun k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂ => ?_⟩
  obtain ⟨j₁, g₁⟩ := one h₁
  obtain ⟨j₂, g₂⟩ := one h₂
  refine ⟨j₁, j₂, fun e => hkk ?_, g₁, g₂⟩
  obtain ⟨k, -, hk⟩ := hg j₁ g₁.occurs
  have a₁ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x₁ k :=
    (hk x₁).mpr (g₁.admitsInput hF'.shape)
  have a₂ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x₂ k := by
    refine (hk x₂).mpr ?_
    rw [e]
    exact g₂.admitsInput hF'.shape
  exact (admitsInput_unique_of_rcShaped ha hF (h₁.admitsInput hFp.shape) a₁).trans
    (admitsInput_unique_of_rcShaped ha hF (h₂.admitsInput hFp.shape) a₂).symm

/-- **R_c-shaped arrows with the same relation and the same guards are context-equivalent**
(generated; ledger G1.comp, given S0.* and S1.wire): they cover each other
(`pointCover_of_sameRel_sameGuards`, both ways), so `contextEquiv_of_pointCover` applies. For
every selected execution of each side; no `HMGU`. -/
theorem contextEquiv_of_sameRel_sameGuards (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') (hg : SameGuards κ a b F F') : ContextEquiv κ a b F F' :=
  contextEquiv_of_pointCover ha hb (perStarArrow_of_rcShaped ha hF)
    (perStarArrow_of_rcShaped ha hF')
    (pointCover_of_sameRel_sameGuards ha hF (perStarArrow_of_rcShaped ha hF')
      (fun x y => (hrel x y).mp) hg.2)
    (pointCover_of_sameRel_sameGuards ha hF' (perStarArrow_of_rcShaped ha hF)
      (fun x y => (hrel x y).mpr) fun k hk =>
        let ⟨k', hk', h⟩ := hg.1 k hk
        ⟨k', hk', fun x => (h x).symm⟩)

/-- **T2, proved: soundness on R_c-shaped arrows** (generated; ledger G1.comp, given S0.* and
S1.wire; the statement `contextSoundnessShaped`): the three context equivalences of
`contextEquiv_of_sameRel_sameGuards`. -/
theorem contextSoundnessShaped_holds : contextSoundnessShaped :=
  fun _ _ _ _ _ ha hb _ _ hF hF' hrel hg =>
    (contextEquiv_of_sameRel_sameGuards ha hb hF hF' hrel hg).2

/-- **An R_c-shaped arrow with a star is not `≃_c` to an arrow with ill-shaped splits** (support;
ledger S0.H3c): the first has a pair in its relation (`exists_arrowRel_of_rcShaped`), whose graph
probe it passes (`psh_graphProbe_iff`), and the second fails every test
(`not_psh_of_not_splitsWellShaped`). -/
theorem not_equivC_of_rcShaped_of_not_splitsWellShaped (ha : κ a = some A) (hb : κ b = some B)
    (hE : RcShaped κ (arrowPlacement a b) E) (hne : ∃ k, Occurs E k)
    (hE' : ¬ SplitsWellShaped (arrowLocation κ a b) E') :
    ¬ EquivC (arrowLocation κ a b) E E' := by
  obtain ⟨x, y, hxy⟩ := exists_arrowRel_of_rcShaped ha hb hE hne
  obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb) hxy
  intro heq
  exact not_psh_of_not_splitsWellShaped hE' ((heq _ (testUniverse_graphProbe ha hb hx hy)).mp
    ((psh_graphProbe_iff SortOracle.gen ha hb hE hne hx hy).mpr hxy))

/-- **T4, proved: the characterisation on R_c-shaped arrows** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the statement `contextCharacterisationShaped`).
- (⇐) `contextEquiv_of_sameRel_sameGuards`, with no `HMGU`.
- (⇒) `≃_c` gives the same relation (D1-b, `equivC_iff_arrowRel`). If the guards were not the
  same, two inputs would be covered with one star by one arrow and with two by the other
  (`exists_coversOneTwo_of_not_sameGuards`); the context `[+i(c), −o(ℓ)] : A → A`, with `c` a value
  of `A` and `ℓ` their anti-unifier, would have, under `HMGU`, a selected composite with each
  (`exists_selected_perStar`), one R_c-shaped with a star and the other with ill-shaped splits
  (`guardSeparation_core`), which are not `≃_c`
  (`not_equivC_of_rcShaped_of_not_splitsWellShaped`), against the left context equivalence. -/
theorem contextCharacterisationShaped_holds : contextCharacterisationShaped := by
  intro κ a b A B ha hb F F' hF hF' hFne hFne'
  refine ⟨fun ⟨hrel, hg⟩ => contextEquiv_of_sameRel_sameGuards ha hb hF hF' hrel hg,
    fun hMGU hce => ?_⟩
  have hrel : SameRel κ a b F F' :=
    (equivC_iff_arrowRel SortOracle.gen ha hb hF hF' hFne hFne').mp hce.1
  refine ⟨hrel, Classical.byContradiction fun hng => ?_⟩
  have hFp := perStarArrow_of_rcShaped ha hF
  have hFp' := perStarArrow_of_rcShaped ha hF'
  obtain ⟨x, x', hx, hx', h | h⟩ := exists_coversOneTwo_of_not_sameGuards ha hb hF hF' hrel hng
  · obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := h
    obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
    obtain ⟨hp, hone, hill⟩ := guardSeparation_core ha ha hb (isValue_genValue A) hF hFp' hℓ
      hk hk' hkk h₁ h₂
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha ha hb hp hFp
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha ha hb hp hFp'
    obtain ⟨hrc, o, z, hr, -⟩ := hone E hE
    exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha hb hrc ⟨o, hr.occurs⟩ (hill E' hE')
      (hce.2.1 a A ha _ hp E E' hE hE')
  · obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := h
    obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
    obtain ⟨hp, hone, hill⟩ := guardSeparation_core ha ha hb (isValue_genValue A) hF' hFp hℓ
      hk hk' hkk h₁ h₂
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha ha hb hp hFp
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha ha hb hp hFp'
    obtain ⟨hrc, o, z, hr, -⟩ := hone E' hE'
    exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha hb hrc ⟨o, hr.occurs⟩ (hill E hE)
      (hce.2.1 a A ha _ hp E E' hE hE').symm

end Shaped

/-! ## Covering gives the same hitting function; splits of typed patterns -/

section CoverHitting

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **Two arrows that cover each other have the same capped hitting function** (support; ledger
S0.sequent): a star that hits a window does so at a pair, which a star of the other relates; and
two distinct stars that hit it do so at two pairs, which two distinct stars of the other relate.
The converse fails: the hitting function reads product windows only, covering every pair of
points. -/
theorem sameHitting_of_pointCover (h : PointCover κ a b F F') (h' : PointCover κ a b F' F) :
    SameHitting κ a b F F' := by
  intro A B _ _ ΓP P ΓQ Q _ _
  have one : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      WindowHit κ a b G ΓP P ΓQ Q → WindowHit κ a b G' ΓP P ΓQ Q :=
    fun hc ⟨k, x, z, hx, hz, hr⟩ =>
      let ⟨k', hr'⟩ := hc.1 k x z hr
      ⟨k', x, z, hx, hz, hr'⟩
  have two : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      WindowHitTwice κ a b G ΓP P ΓQ Q → WindowHitTwice κ a b G' ΓP P ΓQ Q :=
    fun hc ⟨k₁, k₂, hkk, ⟨x₁, z₁, hx₁, hz₁, hr₁⟩, ⟨x₂, z₂, hx₂, hz₂, hr₂⟩⟩ =>
      let ⟨j₁, j₂, hjj, g₁, g₂⟩ := hc.2 k₁ k₂ x₁ z₁ x₂ z₂ hkk hr₁ hr₂
      ⟨j₁, j₂, hjj, ⟨x₁, z₁, hx₁, hz₁, g₁⟩, ⟨x₂, z₂, hx₂, hz₂, g₂⟩⟩
  exact ⟨⟨one h, one h'⟩, ⟨two h, two h'⟩⟩

/-- **A split of typed patterns is a per-star arrow** (support; ledger S0.sequent): a list of
guards, each with its output, each pair typed under a context of its own, as a ground split
(`groundSplit`) whose guards need not be closed nor disjoint. -/
theorem perStarArrow_groundSplit (ha : κ a = some A) (hb : κ b = some B)
    {dom : List (Term signature)} {u : Term signature → Term signature}
    (h : ∀ c ∈ dom, ∃ Γ : SortCtx genSignature, InT genSignature Γ A c ∧
      InT genSignature Γ B (u c)) : PerStarArrow κ a b (groundSplit dom u) where
  support := ⟨_, supportBelow_groundSplit⟩
  typed k s hs := by
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    obtain ⟨Γ, hπ, ht⟩ := h c (List.mem_of_getElem? hc)
    exact ⟨Γ, rayTyped_patternStar ha hb hπ ht⟩
  shape := arrowShape_groundSplit

/-- **The relation of a star of a split of typed patterns** (support; ledger S0.sequent): the star
at `k`, with the guard `c = dom[k]` and the output `u c`, typed under `Γ`, relates `x` to `z`
exactly when a closed sorted substitution for `Γ` sends `c` to `x` and `u c` to `z`
(`starRelates_iff_of_typed`). -/
theorem starRelates_groundSplit_iff (ha : κ a = some A) (hb : κ b = some B)
    {dom : List (Term signature)} {u : Term signature → Term signature} {k : Nat}
    {c : Term signature} (hc : dom[k]? = some c) {Γ : SortCtx genSignature}
    (hπ : InT genSignature Γ A c) (ht : InT genSignature Γ B (u c)) (x z : Term signature) :
    StarRelates κ a b (groundSplit dom u) k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ c = x ∧ Term.subst σ (u c) = z :=
  starRelates_iff_of_typed ha hb arrowShape_groundSplit (groundSplit_eq_some.mpr ⟨c, hc, rfl⟩)
    (rayRef_groundSplit.mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩)
    (rayRef_groundSplit.mpr ⟨c, hc, .inr ⟨rfl, rfl⟩⟩) (rayTyped_patternStar ha hb hπ ht) x z

end CoverHitting

/-! ## T8: bracketing -/

section Bracketing

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {X A B C : CaseSort genSignature.Base} {p F h E E' E₁ E₂ : RawConstellation signature}

/-- **`E` is the join of `p`, `F` and `h`, keyed by `trip`** (support; ledger S0.exec; HD3a, #58
record 7327598315, the compatible key at `n = 3`): each star `o` of `E` relates `x₀` to `z` exactly
when the stars `(trip o).1` of `p`, `(trip o).2.1` of `F` and `(trip o).2.2` of `h` relate `x₀` to
some `y`, `y` to some `y'`, and `y'` to `z`; distinct stars of `E` have distinct triples; and every
triple of stars whose relations meet is the triple of a star of `E`. Both bracketings of a
two-sided composite have it (`keyedJoin₃_left`, `keyedJoin₃_right`), with flat triples for keys. -/
def KeyedJoin₃ (κ : Nat → Option (CaseSort genSignature.Base)) (x a b c : Nat)
    (p F h E : RawConstellation signature) (trip : Nat → Nat × Nat × Nat) : Prop :=
  (∀ o, Occurs E o → ∀ x₀ z, StarRelates κ x c E o x₀ z ↔
      ∃ y y', StarRelates κ x a p (trip o).1 x₀ y ∧ StarRelates κ a b F (trip o).2.1 y y' ∧
        StarRelates κ b c h (trip o).2.2 y' z) ∧
    (∀ o o', Occurs E o → Occurs E o' → trip o = trip o' → o = o') ∧
    ∀ i k j x₀ y y' z, StarRelates κ x a p i x₀ y → StarRelates κ a b F k y y' →
      StarRelates κ b c h j y' z → ∃ o, Occurs E o ∧ trip o = (i, k, j)

/-- **The left bracketing is a ternary join** (support; ledger S0.exec): if `E₁` is the join of `p`
and `F` under `key₁`, and `E`, a per-star arrow, the join of `E₁` and `h` under `key`, then `E` is
the join of `p`, `F` and `h` under the flattened key. -/
theorem keyedJoin₃_left {key₁ key : Nat → Nat × Nat} (hE : PerStarArrow κ x c E)
    (h₁ : KeyedJoin κ x a b p F E₁ key₁) (h₂ : KeyedJoin κ x b c E₁ h E key) :
    KeyedJoin₃ κ x a b c p F h E
      fun o => ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) := by
  obtain ⟨hrel₁, hinj₁, honto₁⟩ := h₁
  obtain ⟨hrel, hinj, honto⟩ := h₂
  have hocc : ∀ o, Occurs E o → Occurs E₁ (key o).1 := fun o ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
    obtain ⟨y', hy', -⟩ := (hrel o ho x₀ z).mp hr
    exact hy'.occurs
  refine ⟨fun o ho x₀ z => ?_, fun o o' ho ho' e => ?_, fun i k j x₀ y y' z hp hF hh => ?_⟩
  · rw [hrel o ho x₀ z]
    constructor
    · rintro ⟨y', h₁', hh⟩
      obtain ⟨y, hp, hF⟩ := (hrel₁ _ (hocc o ho) x₀ y').mp h₁'
      exact ⟨y, y', hp, hF, hh⟩
    · rintro ⟨y, y', hp, hF, hh⟩
      exact ⟨y', (hrel₁ _ (hocc o ho) x₀ y').mpr ⟨y, hp, hF⟩, hh⟩
  · have e' : ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) =
        ((key₁ (key o').1).1, (key₁ (key o').1).2, (key o').2) := e
    obtain ⟨k₁, k₂₃⟩ := Prod.mk.inj e'
    obtain ⟨k₂, k₃⟩ := Prod.mk.inj k₂₃
    exact hinj o o' ho ho'
      (Prod.ext (hinj₁ _ _ (hocc o ho) (hocc o' ho') (Prod.ext k₁ k₂)) k₃)
  · obtain ⟨o₁, ho₁, hk₁⟩ := honto₁ i k x₀ y y' hp hF
    have hr₁ : StarRelates κ x b E₁ o₁ x₀ y' := by
      refine (hrel₁ o₁ ho₁ x₀ y').mpr ⟨y, ?_, ?_⟩
      · rw [hk₁]
        exact hp
      · rw [hk₁]
        exact hF
    obtain ⟨o, ho, hk⟩ := honto o₁ j x₀ y' z hr₁ hh
    refine ⟨o, ho, ?_⟩
    show ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) = (i, k, j)
    rw [hk, hk₁]

/-- **The right bracketing is a ternary join** (support; ledger S0.exec): if `E₂` is the join of
`F` and `h` under `key₂`, and `E`, a per-star arrow, the join of `p` and `E₂` under `key`, then `E`
is the join of `p`, `F` and `h` under the flattened key. -/
theorem keyedJoin₃_right {key₂ key : Nat → Nat × Nat} (hE : PerStarArrow κ x c E)
    (h₂ : KeyedJoin κ a b c F h E₂ key₂) (h₁ : KeyedJoin κ x a c p E₂ E key) :
    KeyedJoin₃ κ x a b c p F h E
      fun o => ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) := by
  obtain ⟨hrel₂, hinj₂, honto₂⟩ := h₂
  obtain ⟨hrel, hinj, honto⟩ := h₁
  have hocc : ∀ o, Occurs E o → Occurs E₂ (key o).2 := fun o ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
    obtain ⟨y, -, hy⟩ := (hrel o ho x₀ z).mp hr
    exact hy.occurs
  refine ⟨fun o ho x₀ z => ?_, fun o o' ho ho' e => ?_, fun i k j x₀ y y' z hp hF hh => ?_⟩
  · rw [hrel o ho x₀ z]
    constructor
    · rintro ⟨y, hp, h₂'⟩
      obtain ⟨y', hF, hh⟩ := (hrel₂ _ (hocc o ho) y z).mp h₂'
      exact ⟨y, y', hp, hF, hh⟩
    · rintro ⟨y, y', hp, hF, hh⟩
      exact ⟨y, hp, (hrel₂ _ (hocc o ho) y z).mpr ⟨y', hF, hh⟩⟩
  · have e' : ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) =
        ((key o').1, (key₂ (key o').2).1, (key₂ (key o').2).2) := e
    obtain ⟨k₁, k₂₃⟩ := Prod.mk.inj e'
    obtain ⟨k₂, k₃⟩ := Prod.mk.inj k₂₃
    exact hinj o o' ho ho'
      (Prod.ext k₁ (hinj₂ _ _ (hocc o ho) (hocc o' ho') (Prod.ext k₂ k₃)))
  · obtain ⟨o₂, ho₂, hk₂⟩ := honto₂ k j y y' z hF hh
    have hr₂ : StarRelates κ a c E₂ o₂ y z := by
      refine (hrel₂ o₂ ho₂ y z).mpr ⟨y', ?_, ?_⟩
      · rw [hk₂]
        exact hF
      · rw [hk₂]
        exact hh
    obtain ⟨o, ho, hk⟩ := honto i o₂ x₀ y z hp hr₂
    refine ⟨o, ho, ?_⟩
    show ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) = (i, k, j)
    rw [hk, hk₂]

/-- **Two ternary joins of the same three arrows cover each other** (support; ledger S0.exec): a
pair that a star of the first relates is joined through a triple of stars, which is the triple of
a star of the second, relating the same pair; and two distinct stars of the first have distinct
triples, so their two stars of the second are distinct. -/
theorem pointCover_of_keyedJoin₃ {trip trip' : Nat → Nat × Nat × Nat}
    (hE : KeyedJoin₃ κ x a b c p F h E trip) (hE' : KeyedJoin₃ κ x a b c p F h E' trip') :
    PointCover κ x c E E' := by
  obtain ⟨hrel, hinj, -⟩ := hE
  obtain ⟨hrel', -, honto'⟩ := hE'
  have one : ∀ {o : Nat} {x₀ z : Term signature}, StarRelates κ x c E o x₀ z →
      ∃ o', trip' o' = trip o ∧ StarRelates κ x c E' o' x₀ z := by
    intro o x₀ z hr
    obtain ⟨y, y', hp, hF, hh⟩ := (hrel o hr.occurs x₀ z).mp hr
    obtain ⟨o', ho', hk'⟩ := honto' _ _ _ x₀ y y' z hp hF hh
    refine ⟨o', hk', (hrel' o' ho' x₀ z).mpr ⟨y, y', ?_, ?_, ?_⟩⟩
    · rw [hk']
      exact hp
    · rw [hk']
      exact hF
    · rw [hk']
      exact hh
  refine ⟨fun o x₀ z hr => ?_, fun o₁ o₂ x₁ z₁ x₂ z₂ hoo g₁ g₂ => ?_⟩
  · obtain ⟨o', -, hr'⟩ := one hr
    exact ⟨o', hr'⟩
  · obtain ⟨o₁', e₁, r₁⟩ := one g₁
    obtain ⟨o₂', e₂, r₂⟩ := one g₂
    exact ⟨o₁', o₂', fun e => hoo (hinj o₁ o₂ g₁.occurs g₂.occurs
      (e₁.symm.trans ((congrArg trip' e).trans e₂))), r₁, r₂⟩

/-- **T8, proved: the two bracketings of a two-sided composite are `≃_c`** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `contextBracketing`): each bracketing's
composite is a per-star arrow and a ternary join of `p`, `F` and `h` (`keyedJoin_of_selected`
twice, `keyedJoin₃_left`, `keyedJoin₃_right`), so the two cover each other
(`pointCover_of_keyedJoin₃`) and are `≃_c` (`equivC_of_pointCover`), for every selected execution
of each of the four cuts. Under `HMGU` the four exist (`exists_selected_perStar`). The equality
proved is `≃_c` at `⊢ X^⊥, C`; the flattened keys correspond, and nothing is said of the
constellations themselves. -/
theorem contextBracketing_holds : contextBracketing := by
  intro κ x a b c X A B C hx ha hb hc p F h hp hF hh
  refine ⟨fun E₁ E E₂ E' hE₁ hE hE₂ hE' => ?_, fun hMGU => ?_⟩
  · obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hx ha hb hp hF hE₁
    obtain ⟨hpE, key, hk⟩ := keyedJoin_of_selected hx hb hc hp₁ hh hE
    obtain ⟨hp₂, key₂, hk₂⟩ := keyedJoin_of_selected ha hb hc hF hh hE₂
    obtain ⟨hpE', key', hk'⟩ := keyedJoin_of_selected hx ha hc hp hp₂ hE'
    have hL := keyedJoin₃_left hpE hk₁ hk
    have hR := keyedJoin₃_right hpE' hk₂ hk'
    exact equivC_of_pointCover hx hc hpE hpE' (pointCover_of_keyedJoin₃ hL hR)
      (pointCover_of_keyedJoin₃ hR hL)
  · obtain ⟨E₁, hE₁⟩ := exists_selected_perStar hMGU hx ha hb hp hF
    have hp₁ := (keyedJoin_of_selected hx ha hb hp hF hE₁).1
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hx hb hc hp₁ hh
    obtain ⟨E₂, hE₂⟩ := exists_selected_perStar hMGU ha hb hc hF hh
    have hp₂ := (keyedJoin_of_selected ha hb hc hF hh hE₂).1
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU hx ha hc hp hp₂
    exact ⟨E₁, E, E₂, E', hE₁, hE, hE₂, hE'⟩

end Bracketing

/-! ## Windows: the counting step, for any window

A window is any predicate on pairs of closed values. The counting step transports a window along
one star of a context: the stars of a composite that have a pair inside a window are the pairs of
a star of the context and a star of the arrow that has a pair inside the transported window. Typed
patterns do not enter here; they enter where a transported window is shown to be a rectangle of
typed patterns again (the next section). -/

section Windows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {A B : CaseSort genSignature.Base} {p F F' h E E' : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **Star `k` of `F` has a pair inside the window `W`** (support; ledger S0.sequent): the star
relates some `x` to some `z` with `W x z`. `W` is any predicate on pairs; `StarHitsWindow` is the
case of a rectangle of two typed patterns. -/
def StarHits (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) (W : Term signature → Term signature → Prop) (k : Nat) :
    Prop :=
  ∃ x z, W x z ∧ StarRelates κ a b F k x z

/-- **Some star of `F` has a pair inside `W`** (support; ledger S0.sequent). -/
def HitOnce (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) (W : Term signature → Term signature → Prop) : Prop :=
  ∃ k, StarHits κ a b F W k

/-- **Two distinct stars of `F` have a pair inside `W`** (support; ledger S0.sequent): two
indices; two equal stars count twice. -/
def HitTwice (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) (W : Term signature → Term signature → Prop) : Prop :=
  ∃ k k', k ≠ k' ∧ StarHits κ a b F W k ∧ StarHits κ a b F W k'

/-- **`F` and `F'` hit the window `W` alike** (support; ledger S0.sequent): no star for both, one
for both, or several for both, stated without a count as for `SameHitting`. -/
def SameHitsAt (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature) (W : Term signature → Term signature → Prop) : Prop :=
  (HitOnce κ a b F W ↔ HitOnce κ a b F' W) ∧ (HitTwice κ a b F W ↔ HitTwice κ a b F' W)

/-- **The window transported along the star `i` of a left context `p`** (support; ledger
S0.sequent): `(y, z)` is inside when the star relates some `x₀` to `y` with `(x₀, z)` inside `W`.
A star of `F` has a pair inside it exactly when the star of `p ; F` keyed by it and by `i` has a
pair inside `W` (`starHits_keyedJoin_left`). -/
def transportLeft (κ : Nat → Option (CaseSort genSignature.Base)) (x a : Nat)
    (p : RawConstellation signature) (i : Nat) (W : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun y z => ∃ x₀, StarRelates κ x a p i x₀ y ∧ W x₀ z

/-- **The window transported along the star `j` of a right context `h`** (support; ledger
S0.sequent): `(x₀, y)` is inside when the star relates `y` to some `z` with `(x₀, z)` inside
`W`. -/
def transportRight (κ : Nat → Option (CaseSort genSignature.Base)) (b c : Nat)
    (h : RawConstellation signature) (j : Nat) (W : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun x₀ y => ∃ z, StarRelates κ b c h j y z ∧ W x₀ z

/-- **A star that has a pair inside a window occurs** (support; ledger S0.sequent). -/
theorem StarHits.occurs {k : Nat} (hk : StarHits κ a b F W k) : Occurs F k :=
  let ⟨_, _, _, hr⟩ := hk
  hr.occurs

/-- **The counting step, on the left, star by star** (support; ledger S0.exec; the coordinator's
note of 2 December 2026 on T6: "the occurrences of a composite that have a pair inside W correspond
to the pairs (star of the context, star of F) such that the star of F has a pair inside the window
transported along the context's star"): in a keyed join `E` of `p` and `F`, a star `o` has a pair
inside `W` iff its star of `F` has a pair inside `W` transported along its star of `p`. For any
window. -/
theorem starHits_keyedJoin_left {key : Nat → Nat × Nat} (hk : KeyedJoin κ x a b p F E key)
    {o : Nat} (ho : Occurs E o) (W : Term signature → Term signature → Prop) :
    StarHits κ x b E W o ↔ StarHits κ a b F (transportLeft κ x a p (key o).1 W) (key o).2 := by
  constructor
  · rintro ⟨x₀, z, hW, hr⟩
    obtain ⟨y, hp, hF⟩ := (hk.1 o ho x₀ z).mp hr
    exact ⟨y, z, ⟨x₀, hp, hW⟩, hF⟩
  · rintro ⟨y, z, ⟨x₀, hp, hW⟩, hF⟩
    exact ⟨x₀, z, hW, (hk.1 o ho x₀ z).mpr ⟨y, hp, hF⟩⟩

/-- **The counting step, on the right, star by star** (support; ledger S0.exec): in a keyed join
`E` of `F` and `h`, a star `o` has a pair inside `W` iff its star of `F` has a pair inside `W`
transported along its star of `h`. For any window. -/
theorem starHits_keyedJoin_right {key : Nat → Nat × Nat} (hk : KeyedJoin κ a b c F h E key)
    {o : Nat} (ho : Occurs E o) (W : Term signature → Term signature → Prop) :
    StarHits κ a c E W o ↔ StarHits κ a b F (transportRight κ b c h (key o).2 W) (key o).1 := by
  constructor
  · rintro ⟨x₀, z, hW, hr⟩
    obtain ⟨y, hF, hh⟩ := (hk.1 o ho x₀ z).mp hr
    exact ⟨x₀, y, ⟨z, hh, hW⟩, hF⟩
  · rintro ⟨x₀, y, ⟨z, hh, hW⟩, hF⟩
    exact ⟨x₀, z, hW, (hk.1 o ho x₀ z).mpr ⟨y, hF, hh⟩⟩

/-- **A star of `F` inside a window transported on the left is keyed by a star of the join**
(support; ledger S0.exec), which has a pair inside the window. -/
theorem exists_starHits_keyedJoin_left {key : Nat → Nat × Nat}
    (hk : KeyedJoin κ x a b p F E key) {i k : Nat}
    (hi : StarHits κ a b F (transportLeft κ x a p i W) k) :
    ∃ o, Occurs E o ∧ key o = (i, k) ∧ StarHits κ x b E W o := by
  obtain ⟨y, z, ⟨x₀, hp, hW⟩, hF⟩ := id hi
  obtain ⟨o, ho, hko⟩ := hk.2.2 i k x₀ y z hp hF
  refine ⟨o, ho, hko, (starHits_keyedJoin_left hk ho W).mpr ?_⟩
  rw [hko]
  exact hi

/-- **A star of `F` inside a window transported on the right is keyed by a star of the join**
(support; ledger S0.exec), which has a pair inside the window. -/
theorem exists_starHits_keyedJoin_right {key : Nat → Nat × Nat}
    (hk : KeyedJoin κ a b c F h E key) {k j : Nat}
    (hj : StarHits κ a b F (transportRight κ b c h j W) k) :
    ∃ o, Occurs E o ∧ key o = (k, j) ∧ StarHits κ a c E W o := by
  obtain ⟨x₀, y, ⟨z, hh, hW⟩, hF⟩ := id hj
  obtain ⟨o, ho, hko⟩ := hk.2.2 k j x₀ y z hF hh
  refine ⟨o, ho, hko, (starHits_keyedJoin_right hk ho W).mpr ?_⟩
  rw [hko]
  exact hj

/-- **The counting step on the left: some star** (support; ledger S0.exec): a keyed join of `p`
and `F` has a star inside `W` iff, for some star of `p`, `F` has a star inside `W` transported
along it. For any window. -/
theorem hitOnce_keyedJoin_left {key : Nat → Nat × Nat} (hk : KeyedJoin κ x a b p F E key)
    (W : Term signature → Term signature → Prop) :
    HitOnce κ x b E W ↔ ∃ i, HitOnce κ a b F (transportLeft κ x a p i W) := by
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨(key o).1, (key o).2, (starHits_keyedJoin_left hk ho.occurs W).mp ho⟩
  · rintro ⟨i, k, hi⟩
    obtain ⟨o, -, -, ho⟩ := exists_starHits_keyedJoin_left hk hi
    exact ⟨o, ho⟩

/-- **The counting step on the left: two distinct stars** (support; ledger S0.exec): a keyed join
of `p` and `F` has two distinct stars inside `W` iff, for some star of `p`, `F` has two distinct
stars inside `W` transported along it, or, for two distinct stars of `p`, `F` has a star inside
`W` transported along each. Distinct stars of the join have distinct keys, and conversely. For any
window. -/
theorem hitTwice_keyedJoin_left {key : Nat → Nat × Nat} (hk : KeyedJoin κ x a b p F E key)
    (W : Term signature → Term signature → Prop) :
    HitTwice κ x b E W ↔ (∃ i, HitTwice κ a b F (transportLeft κ x a p i W)) ∨
      ∃ i i', i ≠ i' ∧ HitOnce κ a b F (transportLeft κ x a p i W) ∧
        HitOnce κ a b F (transportLeft κ x a p i' W) := by
  constructor
  · rintro ⟨o, o', hoo, ho, ho'⟩
    have h₁ := (starHits_keyedJoin_left hk ho.occurs W).mp ho
    have h₂ := (starHits_keyedJoin_left hk ho'.occurs W).mp ho'
    by_cases hi : (key o).1 = (key o').1
    · refine .inl ⟨(key o).1, (key o).2, (key o').2,
        fun e => hoo (hk.2.1 o o' ho.occurs ho'.occurs (Prod.ext hi e)), h₁, ?_⟩
      rw [hi]
      exact h₂
    · exact .inr ⟨(key o).1, (key o').1, hi, ⟨_, h₁⟩, ⟨_, h₂⟩⟩
  · rintro (⟨i, k, k', hkk, g, g'⟩ | ⟨i, i', hii, ⟨k, g⟩, ⟨k', g'⟩⟩)
    · obtain ⟨o, -, e, ho⟩ := exists_starHits_keyedJoin_left hk g
      obtain ⟨o', -, e', ho'⟩ := exists_starHits_keyedJoin_left hk g'
      exact ⟨o, o', fun eo => hkk (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).2,
        ho, ho'⟩
    · obtain ⟨o, -, e, ho⟩ := exists_starHits_keyedJoin_left hk g
      obtain ⟨o', -, e', ho'⟩ := exists_starHits_keyedJoin_left hk g'
      exact ⟨o, o', fun eo => hii (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).1,
        ho, ho'⟩

/-- **The counting step on the right: some star** (support; ledger S0.exec): a keyed join of `F`
and `h` has a star inside `W` iff, for some star of `h`, `F` has a star inside `W` transported
along it. For any window. -/
theorem hitOnce_keyedJoin_right {key : Nat → Nat × Nat} (hk : KeyedJoin κ a b c F h E key)
    (W : Term signature → Term signature → Prop) :
    HitOnce κ a c E W ↔ ∃ j, HitOnce κ a b F (transportRight κ b c h j W) := by
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨(key o).2, (key o).1, (starHits_keyedJoin_right hk ho.occurs W).mp ho⟩
  · rintro ⟨j, k, hj⟩
    obtain ⟨o, -, -, ho⟩ := exists_starHits_keyedJoin_right hk hj
    exact ⟨o, ho⟩

/-- **The counting step on the right: two distinct stars** (support; ledger S0.exec): a keyed join
of `F` and `h` has two distinct stars inside `W` iff, for some star of `h`, `F` has two distinct
stars inside `W` transported along it, or, for two distinct stars of `h`, `F` has a star inside
`W` transported along each. For any window. -/
theorem hitTwice_keyedJoin_right {key : Nat → Nat × Nat} (hk : KeyedJoin κ a b c F h E key)
    (W : Term signature → Term signature → Prop) :
    HitTwice κ a c E W ↔ (∃ j, HitTwice κ a b F (transportRight κ b c h j W)) ∨
      ∃ j j', j ≠ j' ∧ HitOnce κ a b F (transportRight κ b c h j W) ∧
        HitOnce κ a b F (transportRight κ b c h j' W) := by
  constructor
  · rintro ⟨o, o', hoo, ho, ho'⟩
    have h₁ := (starHits_keyedJoin_right hk ho.occurs W).mp ho
    have h₂ := (starHits_keyedJoin_right hk ho'.occurs W).mp ho'
    by_cases hj : (key o).2 = (key o').2
    · refine .inl ⟨(key o).2, (key o).1, (key o').1,
        fun e => hoo (hk.2.1 o o' ho.occurs ho'.occurs (Prod.ext e hj)), h₁, ?_⟩
      rw [hj]
      exact h₂
    · exact .inr ⟨(key o).2, (key o').2, hj, ⟨_, h₁⟩, ⟨_, h₂⟩⟩
  · rintro (⟨j, k, k', hkk, g, g'⟩ | ⟨j, j', hjj, ⟨k, g⟩, ⟨k', g'⟩⟩)
    · obtain ⟨o, -, e, ho⟩ := exists_starHits_keyedJoin_right hk g
      obtain ⟨o', -, e', ho'⟩ := exists_starHits_keyedJoin_right hk g'
      exact ⟨o, o', fun eo => hkk (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).1,
        ho, ho'⟩
    · obtain ⟨o, -, e, ho⟩ := exists_starHits_keyedJoin_right hk g
      obtain ⟨o', -, e', ho'⟩ := exists_starHits_keyedJoin_right hk g'
      exact ⟨o, o', fun eo => hjj (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).2,
        ho, ho'⟩

/-- **Hitting alike passes through a left context** (support; ledger S0.exec): if `F` and `F'` hit
alike every transport of `W` along a star of `p`, then keyed joins of `p` with `F` and with `F'`
hit `W` alike. For any window: the counting step, twice. Selected composites are keyed joins
(`keyedJoin_of_selected`). -/
theorem sameHitsAt_keyedJoin_left {key key' : Nat → Nat × Nat}
    (hk : KeyedJoin κ x a b p F E key) (hk' : KeyedJoin κ x a b p F' E' key')
    (W : Term signature → Term signature → Prop)
    (hW : ∀ i, SameHitsAt κ a b F F' (transportLeft κ x a p i W)) : SameHitsAt κ x b E E' W := by
  constructor
  · rw [hitOnce_keyedJoin_left hk, hitOnce_keyedJoin_left hk']
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (hW i).1.mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (hW i).1.mpr hi⟩⟩
  · rw [hitTwice_keyedJoin_left hk, hitTwice_keyedJoin_left hk']
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, i', hii, g, g'⟩)
      · exact .inl ⟨i, (hW i).2.mp hi⟩
      · exact .inr ⟨i, i', hii, (hW i).1.mp g, (hW i').1.mp g'⟩
    · rintro (⟨i, hi⟩ | ⟨i, i', hii, g, g'⟩)
      · exact .inl ⟨i, (hW i).2.mpr hi⟩
      · exact .inr ⟨i, i', hii, (hW i).1.mpr g, (hW i').1.mpr g'⟩

/-- **Hitting alike passes through a right context** (support; ledger S0.exec): if `F` and `F'` hit
alike every transport of `W` along a star of `h`, then keyed joins of `F` and of `F'` with `h` hit
`W` alike. For any window. -/
theorem sameHitsAt_keyedJoin_right {key key' : Nat → Nat × Nat}
    (hk : KeyedJoin κ a b c F h E key) (hk' : KeyedJoin κ a b c F' h E' key')
    (W : Term signature → Term signature → Prop)
    (hW : ∀ j, SameHitsAt κ a b F F' (transportRight κ b c h j W)) : SameHitsAt κ a c E E' W := by
  constructor
  · rw [hitOnce_keyedJoin_right hk, hitOnce_keyedJoin_right hk']
    exact ⟨fun ⟨j, hj⟩ => ⟨j, (hW j).1.mp hj⟩, fun ⟨j, hj⟩ => ⟨j, (hW j).1.mpr hj⟩⟩
  · rw [hitTwice_keyedJoin_right hk, hitTwice_keyedJoin_right hk']
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, j', hjj, g, g'⟩)
      · exact .inl ⟨j, (hW j).2.mp hj⟩
      · exact .inr ⟨j, j', hjj, (hW j).1.mp g, (hW j').1.mp g'⟩
    · rintro (⟨j, hj⟩ | ⟨j, j', hjj, g, g'⟩)
      · exact .inl ⟨j, (hW j).2.mpr hj⟩
      · exact .inr ⟨j, j', hjj, (hW j).1.mpr g, (hW j').1.mpr g'⟩

/-- **The window of one pair** (support; ledger S0.sequent): `(x, z)` alone. The pole reads an
arrow's relation at these. -/
def pointWindow (x z : Term signature) : Term signature → Term signature → Prop :=
  fun x' z' => x' = x ∧ z' = z

/-- **The window of one input** (support; ledger S0.sequent): every pair at `x`. The pole reads at
these whether two stars relate one input. -/
def inputWindow (x : Term signature) : Term signature → Term signature → Prop :=
  fun x' _ => x' = x

/-- **A star is inside a pair's window iff it relates the pair** (support; ledger S0.sequent). -/
theorem starHits_pointWindow_iff {k : Nat} {x₀ z₀ : Term signature} :
    StarHits κ a b F (pointWindow x₀ z₀) k ↔ StarRelates κ a b F k x₀ z₀ := by
  constructor
  · rintro ⟨x', z', ⟨rfl, rfl⟩, hr⟩
    exact hr
  · exact fun hr => ⟨x₀, z₀, ⟨rfl, rfl⟩, hr⟩

/-- **A star is inside an input's window iff it relates the input to something** (support; ledger
S0.sequent). -/
theorem starHits_inputWindow_iff {k : Nat} {x₀ : Term signature} :
    StarHits κ a b F (inputWindow x₀) k ↔ ∃ z, StarRelates κ a b F k x₀ z := by
  constructor
  · rintro ⟨x', z', rfl, hr⟩
    exact ⟨z', hr⟩
  · exact fun ⟨z, hr⟩ => ⟨x₀, z, rfl, hr⟩

/-- **Two per-star arrows that hit alike the windows of pairs and of inputs are `≃_c`** (generated;
ledger G1.eqc, given S0.*): `equivC_of_poleView`, the pole reading the relation at the windows of
pairs and the overlaps at the windows of inputs. -/
theorem equivC_of_sameHitsAt_points (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) (hE' : PerStarArrow κ a b E')
    (hpt : ∀ x₀ z₀, SameHitsAt κ a b E E' (pointWindow x₀ z₀))
    (hin : ∀ x₀, SameHitsAt κ a b E E' (inputWindow x₀)) : EquivC (arrowLocation κ a b) E E' := by
  have once : ∀ {G : RawConstellation signature} {x₀ z₀ : Term signature},
      (∃ k, StarRelates κ a b G k x₀ z₀) ↔ HitOnce κ a b G (pointWindow x₀ z₀) :=
    ⟨fun ⟨k, hr⟩ => ⟨k, starHits_pointWindow_iff.mpr hr⟩,
      fun ⟨k, hk⟩ => ⟨k, starHits_pointWindow_iff.mp hk⟩⟩
  have twice : ∀ {G : RawConstellation signature} {x₀ : Term signature},
      (∃ k₁ k₂ z₁ z₂, k₁ ≠ k₂ ∧ StarRelates κ a b G k₁ x₀ z₁ ∧ StarRelates κ a b G k₂ x₀ z₂) ↔
        HitTwice κ a b G (inputWindow x₀) := by
    intro G x₀
    constructor
    · rintro ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩
      exact ⟨k₁, k₂, hkk, starHits_inputWindow_iff.mpr ⟨z₁, h₁⟩,
        starHits_inputWindow_iff.mpr ⟨z₂, h₂⟩⟩
    · rintro ⟨k₁, k₂, hkk, g₁, g₂⟩
      obtain ⟨z₁, h₁⟩ := starHits_inputWindow_iff.mp g₁
      obtain ⟨z₂, h₂⟩ := starHits_inputWindow_iff.mp g₂
      exact ⟨k₁, k₂, z₁, z₂, hkk, h₁, h₂⟩
  exact equivC_of_poleView ha hb hE hE' (fun x₀ z₀ => once.trans ((hpt x₀ z₀).1.trans once.symm))
    fun x₀ => twice.trans ((hin x₀).2.trans twice.symm)

end Windows

/-! ## Typed patterns: the windows the pole reads, transported, are rectangles of typed patterns

The one place where typed patterns enter T6. The pole reads a per-star arrow at the windows of
pairs and of inputs (`equivC_of_sameHitsAt_points`). Transported along a star of a right context,
these are pointed windows: one input, and the instances of one typed pattern, the star's guard or
its fibre over the output (`exists_guard_pattern`, `exists_backwardFibre`). Transported along a
star of a left context, a pointed window is a rectangle of two typed patterns, the first the
star's fibre over the input (`exists_forwardFibre`). The fibres are instance sets because the
input, or the output, is closed: matching instantiates the variables it meets, with no
unification. The transport of an arbitrary rectangle is the image of an instance set under a
star's relation, which is not shown here to be one instance set, and is not needed. -/

section PatternWindows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {X A B C : CaseSort genSignature.Base} {p F F' h : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **A star relates values of its two sorts** (support; ledger S0.sequent): its pairs are pairs of
the arrow's relation (`isValue_of_arrowRel`). -/
theorem StarRelates.isValue (ha : κ a = some A) (hb : κ b = some B)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k : Nat} {x₀ z : Term signature}
    (hr : StarRelates κ a b F k x₀ z) : IsValue genSignature A x₀ ∧ IsValue genSignature B z :=
  isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha) (arrowLocation_sortAt_output.trans hb)
    ((arrowRel_iff_exists_starRelates hF).mpr ⟨k, hr⟩)

/-- **The fibre of one typed term over a closed image of another is an instance set** (support;
ledger S0.pres; DT report l. 15, as `exists_instanceSet_fibre` proves it for a star's output over
its guard): for `π` and `t` typed under `Γ` and a closed sorted `σ₀`, the images of `t` under the
closed sorted substitutions that send `π` where `σ₀` sends it are the closed instances of `t` with
the variables of `π` set to their values under `σ₀`. A substitution that agrees with `σ₀` on `π`
agrees with it on the variables of `π`. No unification: `π`'s image is closed. -/
theorem exists_fibre_pattern {Γ : SortCtx genSignature} {τ τ' : CaseSort genSignature.Base}
    {π t : Term signature} (hπ : InT genSignature Γ τ π) (ht : InT genSignature Γ τ' t)
    {σ₀ : Nat → Term signature} (hσ₀ : ClosedSorted genSignature Γ σ₀) :
    ∃ u, InT genSignature Γ τ' u ∧ ∀ d,
      (∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = Term.subst σ₀ π ∧
        Term.subst σ t = d) ↔ InstanceSet genSignature Γ u d := by
  have hground : ∀ n, n ∈ π.varList → Term.Ground (σ₀ n) := fun n hm => by
    obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hπ (Term.hasVar_of_mem_varList hm)
    exact ground_of_isValue (hσ₀ n s hs.1)
  have key : ∀ θ : Nat → Term signature,
      Term.subst θ (Term.subst (fun n => if n ∈ π.varList then σ₀ n else .var n) t) =
        Term.subst (fun n => if n ∈ π.varList then σ₀ n else θ n) t := by
    intro θ
    rw [SourceDualDescent.subst_subst]
    refine Term.subst_congr_hasVar _ _ fun n _ => ?_
    show Term.subst θ (if n ∈ π.varList then σ₀ n else .var n) =
      (if n ∈ π.varList then σ₀ n else θ n)
    by_cases hm : n ∈ π.varList
    · rw [ite_eq_left hm, ite_eq_left hm,
        LocalisedStellar.subst_eq_self_of_ground (hground n hm)]
    · rw [ite_eq_right hm, ite_eq_right hm]
      rfl
  refine ⟨Term.subst (fun n => if n ∈ π.varList then σ₀ n else .var n) t,
    InTWith.subst ht fun n s hn => ?_, fun d => ⟨?_, ?_⟩⟩
  · show InTWith genSignature (Z2Var genSignature Γ) s (if n ∈ π.varList then σ₀ n else .var n)
    by_cases hm : n ∈ π.varList
    · rw [ite_eq_left hm]
      exact InTWith.mono (fun _ _ k => k.elim) (hσ₀ n s hn.1)
    · rw [ite_eq_right hm]
      exact .var hn
  · rintro ⟨σ, hσ, hπσ, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    rw [key]
    refine Term.subst_congr_hasVar _ _ fun n _ => ?_
    show (if n ∈ π.varList then σ₀ n else σ n) = σ n
    by_cases hm : n ∈ π.varList
    · rw [ite_eq_left hm]
      exact (eq_of_subst_eq_of_hasVar hπσ (Term.hasVar_of_mem_varList hm)).symm
    · exact ite_eq_right hm
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨fun n => if n ∈ π.varList then σ₀ n else θ n, fun n s hn => ?_, ?_, (key θ).symm⟩
    · show IsValue genSignature s (if n ∈ π.varList then σ₀ n else θ n)
      by_cases hm : n ∈ π.varList
      · rw [ite_eq_left hm]
        exact hσ₀ n s hn
      · rw [ite_eq_right hm]
        exact hθ n s hn
    · exact Term.subst_congr_hasVar _ _ fun n hn => ite_eq_left (Term.mem_varList hn)

/-- **The typing of a star of a per-star arrow, with its two payloads** (support; ledger
S0.sequent): a context that types the star, its guard in `T_A` and its output in `T_B` under it,
and the star's relation read under that context (`starRelates_iff_of_typed`). -/
theorem exists_typed_payloads (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) {k : Nat} (hk : Occurs F k) :
    ∃ (Γ : SortCtx genSignature) (π t : Term signature), InT genSignature Γ A π ∧
      InT genSignature Γ B t ∧ ∀ x₀ z, StarRelates κ a b F k x₀ z ↔
        ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = x₀ ∧ Term.subst σ t = z := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hF.typed k s hs
  obtain ⟨pp, π, hpp⟩ := hF.shape.input k hk
  obtain ⟨q, t, hq⟩ := hF.shape.output k hk
  obtain ⟨jp, hjp, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs pp).symm.trans hpp)
  obtain ⟨jq, hjq, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact ⟨Γ, π, t, inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ jp),
    inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hjq ▸ hΓ jq),
    starRelates_iff_of_typed ha hb hF.shape hs hpp hq hΓ⟩

/-- **The outputs that a star relates to one input are the instances of a typed pattern**
(support; ledger S0.sequent; D1-c's first half, star by star, with no split condition): if the
star `i` of a per-star arrow relates `x₀` to something, there is a term of `T_A` whose closed
instances are exactly the outputs it relates `x₀` to (`exists_fibre_pattern`). -/
theorem exists_forwardFibre (hx : κ x = some X) (ha : κ a = some A) (hp : PerStarArrow κ x a p)
    {i : Nat} {x₀ y₀ : Term signature} (h₀ : StarRelates κ x a p i x₀ y₀) :
    ∃ (Γ : SortCtx genSignature) (P : Term signature), InT genSignature Γ A P ∧
      ∀ y, StarRelates κ x a p i x₀ y ↔ InstanceSet genSignature Γ P y := by
  obtain ⟨Γ, π, t, hπ, ht, hiff⟩ := exists_typed_payloads hx ha hp h₀.occurs
  obtain ⟨σ₀, hσ₀, hx₀, -⟩ := (hiff x₀ y₀).mp h₀
  obtain ⟨u, hu, hfib⟩ := exists_fibre_pattern hπ ht hσ₀
  refine ⟨Γ, u, hu, fun y => (hiff x₀ y).trans (Iff.trans ⟨?_, ?_⟩ (hfib y))⟩
  · rintro ⟨σ, hσ, h1, h2⟩
    exact ⟨σ, hσ, h1.trans hx₀.symm, h2⟩
  · rintro ⟨σ, hσ, h1, h2⟩
    exact ⟨σ, hσ, h1.trans hx₀, h2⟩

/-- **The inputs that a star relates to one output are the instances of a typed pattern**
(support; ledger S0.sequent): if the star `j` of a per-star arrow relates something to `z₀`, there
is a term of `T_B` whose closed instances are exactly the inputs it relates to `z₀`
(`exists_fibre_pattern`, the guard over the output). -/
theorem exists_backwardFibre (hb : κ b = some B) (hc : κ c = some C) (hh : PerStarArrow κ b c h)
    {j : Nat} {y₀ z₀ : Term signature} (h₀ : StarRelates κ b c h j y₀ z₀) :
    ∃ (Γ : SortCtx genSignature) (Q : Term signature), InT genSignature Γ B Q ∧
      ∀ y, StarRelates κ b c h j y z₀ ↔ InstanceSet genSignature Γ Q y := by
  obtain ⟨Γ, π, t, hπ, ht, hiff⟩ := exists_typed_payloads hb hc hh h₀.occurs
  obtain ⟨σ₀, hσ₀, -, hz₀⟩ := (hiff y₀ z₀).mp h₀
  obtain ⟨u, hu, hfib⟩ := exists_fibre_pattern ht hπ hσ₀
  refine ⟨Γ, u, hu, fun y => (hiff y z₀).trans (Iff.trans ⟨?_, ?_⟩ (hfib y))⟩
  · rintro ⟨σ, hσ, h1, h2⟩
    exact ⟨σ, hσ, h2.trans hz₀.symm, h1⟩
  · rintro ⟨σ, hσ, h1, h2⟩
    exact ⟨σ, hσ, h2, h1.trans hz₀⟩

/-- **The inputs that a star relates to something are the instances of its guard** (support;
ledger S0.sequent): a term of `T_B`, under a context that types the star. -/
theorem exists_guard_pattern (hb : κ b = some B) (hc : κ c = some C) (hh : PerStarArrow κ b c h)
    {j : Nat} (hj : Occurs h j) :
    ∃ (Γ : SortCtx genSignature) (Q : Term signature), InT genSignature Γ B Q ∧
      ∀ y, (∃ z, StarRelates κ b c h j y z) ↔ InstanceSet genSignature Γ Q y := by
  obtain ⟨Γ, π, t, hπ, -, hiff⟩ := exists_typed_payloads hb hc hh hj
  refine ⟨Γ, π, hπ, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hr⟩
    obtain ⟨σ, hσ, h1, -⟩ := (hiff y z).mp hr
    exact ⟨σ, hσ, h1⟩
  · rintro ⟨σ, hσ, h1⟩
    exact ⟨_, (hiff y _).mpr ⟨σ, hσ, h1, rfl⟩⟩

/-- **A window that is, where it has a pair of values, a rectangle of two typed patterns**
(support; ledger S0.pres): if `W` holds of some pair of values of `A` and `B`, then on such pairs
it is the product of the instance sets of a typed pattern of `T_A` and one of `T_B`. The windows of
`SameHitting`, up to their pairs of values, and the window with no pair. -/
def IsPatternWindow (A B : CaseSort genSignature.Base)
    (W : Term signature → Term signature → Prop) : Prop :=
  ∀ x₁ z₁, IsValue genSignature A x₁ → IsValue genSignature B z₁ → W x₁ z₁ →
    ∃ (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
      (Q : Term signature), InT genSignature ΓP A P ∧ InT genSignature ΓQ B Q ∧
      ∀ x₀ z, IsValue genSignature A x₀ → IsValue genSignature B z →
        (W x₀ z ↔ InstanceSet genSignature ΓP P x₀ ∧ InstanceSet genSignature ΓQ Q z)

/-- **A pointed window** (support; ledger S0.pres): if `W` holds of a pair of values `(x₁, z₁)`,
then on pairs of values it is `x₁` with the instances of one typed pattern of `T_B`. A rectangle
whose first pattern is closed. -/
def IsPointedWindow (A B : CaseSort genSignature.Base)
    (W : Term signature → Term signature → Prop) : Prop :=
  ∀ x₁ z₁, IsValue genSignature A x₁ → IsValue genSignature B z₁ → W x₁ z₁ →
    ∃ (ΓQ : SortCtx genSignature) (Q : Term signature), InT genSignature ΓQ B Q ∧
      ∀ x₀ z, IsValue genSignature A x₀ → IsValue genSignature B z →
        (W x₀ z ↔ x₀ = x₁ ∧ InstanceSet genSignature ΓQ Q z)

/-- **A pointed window is a rectangle of typed patterns** (support; ledger S0.pres): its input, a
closed value, is a pattern with itself as only instance. -/
theorem IsPointedWindow.isPatternWindow (hW : IsPointedWindow A B W) : IsPatternWindow A B W := by
  intro x₁ z₁ hx₁ hz₁ hw
  obtain ⟨ΓQ, Q, hQ, hiff⟩ := hW x₁ z₁ hx₁ hz₁ hw
  exact ⟨fun _ => none, x₁, ΓQ, Q, isValue_iff_inT_none.mp hx₁, hQ, fun x₀ z hx₀ hz =>
    (hiff x₀ z hx₀ hz).trans (and_congr (instanceSet_value_iff hx₁).symm Iff.rfl)⟩

/-- **The same capped hitting function gives hitting alike at every rectangle of typed patterns**
(support; ledger S0.sequent): `SameHitting` is about the windows given by two typed patterns;
a window that is one of them on its pairs of values is hit alike, since stars relate values only
(`StarRelates.isValue`), and a window with no pair of values is hit by no star. Each direction
starts from a star inside the window, whose pair shows which rectangle the window is: no case
distinction on whether the window has a pair. -/
theorem sameHitsAt_of_sameHitting (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') (hSH : SameHitting κ a b F F')
    (hW : IsPatternWindow A B W) : SameHitsAt κ a b F F' W := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      PerStarArrow κ a b G' →
      (∀ (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
        (Q : Term signature), InT genSignature ΓP A P → InT genSignature ΓQ B Q →
          (WindowHit κ a b G ΓP P ΓQ Q → WindowHit κ a b G' ΓP P ΓQ Q) ∧
            (WindowHitTwice κ a b G ΓP P ΓQ Q → WindowHitTwice κ a b G' ΓP P ΓQ Q)) →
      (HitOnce κ a b G W → HitOnce κ a b G' W) ∧ (HitTwice κ a b G W → HitTwice κ a b G' W) := by
    intro G G' hG hG' hGG
    have conv : ∀ {ΓP : SortCtx genSignature} {P : Term signature} {ΓQ : SortCtx genSignature}
        {Q : Term signature},
        (∀ x₀ z, IsValue genSignature A x₀ → IsValue genSignature B z →
          (W x₀ z ↔ InstanceSet genSignature ΓP P x₀ ∧ InstanceSet genSignature ΓQ Q z)) →
        ∀ {H : RawConstellation signature}, PerStarArrow κ a b H → ∀ k,
          StarHits κ a b H W k ↔ StarHitsWindow κ a b H ΓP P ΓQ Q k := by
      intro ΓP P ΓQ Q hiff H hH k
      constructor
      · rintro ⟨x₀, z, hw, hr⟩
        obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hH.shape
        obtain ⟨h₁, h₂⟩ := (hiff x₀ z hx₀ hz).mp hw
        exact ⟨x₀, z, h₁, h₂, hr⟩
      · rintro ⟨x₀, z, h₁, h₂, hr⟩
        obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hH.shape
        exact ⟨x₀, z, (hiff x₀ z hx₀ hz).mpr ⟨h₁, h₂⟩, hr⟩
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨x₀, z, hw, hr⟩ := id hk
      obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hG.shape
      obtain ⟨ΓP, P, ΓQ, Q, hP, hQ, hiff⟩ := hW x₀ z hx₀ hz hw
      obtain ⟨k', hk'⟩ := (hGG ΓP P ΓQ Q hP hQ).1 ⟨k, (conv hiff hG k).mp hk⟩
      exact ⟨k', (conv hiff hG' k').mpr hk'⟩
    · rintro ⟨k₁, k₂, hkk, g₁, g₂⟩
      obtain ⟨x₀, z, hw, hr⟩ := id g₁
      obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hG.shape
      obtain ⟨ΓP, P, ΓQ, Q, hP, hQ, hiff⟩ := hW x₀ z hx₀ hz hw
      obtain ⟨j₁, j₂, hjj, f₁, f₂⟩ := (hGG ΓP P ΓQ Q hP hQ).2
        ⟨k₁, k₂, hkk, (conv hiff hG k₁).mp g₁, (conv hiff hG k₂).mp g₂⟩
      exact ⟨j₁, j₂, hjj, (conv hiff hG' j₁).mpr f₁, (conv hiff hG' j₂).mpr f₂⟩
  have h₁ := key hF hF' fun ΓP P ΓQ Q hP hQ =>
    ⟨(hSH A B ha hb ΓP P ΓQ Q hP hQ).1.mp, (hSH A B ha hb ΓP P ΓQ Q hP hQ).2.mp⟩
  have h₂ := key hF' hF fun ΓP P ΓQ Q hP hQ =>
    ⟨(hSH A B ha hb ΓP P ΓQ Q hP hQ).1.mpr, (hSH A B ha hb ΓP P ΓQ Q hP hQ).2.mpr⟩
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

/-- **The window of one pair is pointed** (support; ledger S0.pres): its output, a closed value,
is a pattern with itself as only instance. -/
theorem isPointedWindow_pointWindow (A B : CaseSort genSignature.Base) (x₀ z₀ : Term signature) :
    IsPointedWindow A B (pointWindow x₀ z₀) := by
  intro x₁ z₁ _ hz₁ hw
  obtain ⟨hx, hz⟩ := id hw
  refine ⟨fun _ => none, z₁, isValue_iff_inT_none.mp hz₁, fun x' z _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨hx', hz'⟩
    exact ⟨hx'.trans hx.symm, (instanceSet_value_iff hz₁).mpr (hz'.trans hz.symm)⟩
  · rintro ⟨hx', hz'⟩
    exact ⟨hx'.trans hx, ((instanceSet_value_iff hz₁).mp hz').trans hz⟩

/-- **The window of one input is pointed** (support; ledger S0.pres): its outputs, all the values
of `B`, are the instances of the generic point (`instanceSet_genericPoint_iff`). -/
theorem isPointedWindow_inputWindow (A B : CaseSort genSignature.Base) (x₀ : Term signature) :
    IsPointedWindow A B (inputWindow x₀) := by
  intro x₁ z₁ _ _ hw
  have hx : x₁ = x₀ := hw
  refine ⟨genericCtx B, .var 0, inT_genericPoint (sortInhabited_gen B), fun x' z _ hz => ⟨?_, ?_⟩⟩
  · intro hx'
    have hx'' : x' = x₀ := hx'
    exact ⟨hx''.trans hx.symm, (instanceSet_genericPoint_iff (sortInhabited_gen B) z).mpr hz⟩
  · rintro ⟨hx', -⟩
    exact hx'.trans hx

/-- **A pair's window, transported along a star of a right context, is pointed** (support; ledger
S0.pres): the same input, and the inputs that the star relates to the pair's output, the
instances of a typed pattern (`exists_backwardFibre`). -/
theorem isPointedWindow_transportRight_pointWindow (X : CaseSort genSignature.Base)
    (hb : κ b = some B) (hc : κ c = some C) (hh : PerStarArrow κ b c h) (j : Nat)
    (x₀ z₀ : Term signature) :
    IsPointedWindow X B (transportRight κ b c h j (pointWindow x₀ z₀)) := by
  intro x₁ y₁ _ _ hw
  obtain ⟨z, hr, hx, hz⟩ := id hw
  have hz' : z = z₀ := hz
  have hx' : x₁ = x₀ := hx
  rw [hz'] at hr
  obtain ⟨Γ, Q, hQ, hfib⟩ := exists_backwardFibre hb hc hh hr
  refine ⟨Γ, Q, hQ, fun x' y _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hrw, hxw, hzw⟩
    have hzw' : w = z₀ := hzw
    have hxw' : x' = x₀ := hxw
    rw [hzw'] at hrw
    exact ⟨hxw'.trans hx'.symm, (hfib y).mp hrw⟩
  · rintro ⟨hxy, hy⟩
    exact ⟨z₀, (hfib y).mpr hy, hxy.trans hx', rfl⟩

/-- **An input's window, transported along a star of a right context, is pointed** (support;
ledger S0.pres): the same input, and the inputs that the star admits, the instances of its guard
(`exists_guard_pattern`). -/
theorem isPointedWindow_transportRight_inputWindow (X : CaseSort genSignature.Base)
    (hb : κ b = some B) (hc : κ c = some C) (hh : PerStarArrow κ b c h) (j : Nat)
    (x₀ : Term signature) :
    IsPointedWindow X B (transportRight κ b c h j (inputWindow x₀)) := by
  intro x₁ y₁ _ _ hw
  obtain ⟨z, hr, hx⟩ := id hw
  have hx' : x₁ = x₀ := hx
  obtain ⟨Γ, Q, hQ, hg⟩ := exists_guard_pattern hb hc hh hr.occurs
  refine ⟨Γ, Q, hQ, fun x' y _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hrw, hxw⟩
    have hxw' : x' = x₀ := hxw
    exact ⟨hxw'.trans hx'.symm, (hg y).mp ⟨w, hrw⟩⟩
  · rintro ⟨hxy, hy⟩
    obtain ⟨w, hrw⟩ := (hg y).mpr hy
    exact ⟨w, hrw, hxy.trans hx'⟩

/-- **A pointed window, transported along a star of a left context, is a rectangle of typed
patterns** (support; ledger S0.pres): the outputs that the star relates to the window's input, the
instances of a typed pattern (`exists_forwardFibre`), with the window's outputs. -/
theorem isPatternWindow_transportLeft (hx : κ x = some X) (ha : κ a = some A)
    (hp : PerStarArrow κ x a p) (i : Nat) (hW : IsPointedWindow X B W) :
    IsPatternWindow A B (transportLeft κ x a p i W) := by
  intro y₁ z₁ _ hz₁ hT
  obtain ⟨x', hr, hw⟩ := id hT
  have hx' : IsValue genSignature X x' := (hr.isValue hx ha hp.shape).1
  obtain ⟨ΓQ, Q, hQ, hiff⟩ := hW x' z₁ hx' hz₁ hw
  obtain ⟨ΓP, P, hP, hfib⟩ := exists_forwardFibre hx ha hp hr
  refine ⟨ΓP, P, ΓQ, Q, hP, hQ, fun y z _ hz => ⟨?_, ?_⟩⟩
  · rintro ⟨x'', hr'', hw''⟩
    have hx'' : IsValue genSignature X x'' := (hr''.isValue hx ha hp.shape).1
    obtain ⟨e, hq⟩ := (hiff x'' z hx'' hz).mp hw''
    rw [e] at hr''
    exact ⟨(hfib y).mp hr'', hq⟩
  · rintro ⟨hy, hq⟩
    exact ⟨x', (hfib y).mpr hy, (hiff x' z hx' hz).mpr ⟨rfl, hq⟩⟩

end PatternWindows

/-! ## T6: soundness of the hitting function -/

section HittingSoundness

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **T6, proved: the same capped hitting function gives context equivalence** (generated; ledger
G1.comp, given S0.* and S1.wire; the statement `contextSoundnessHitting`). The pole reads a
per-star arrow at the windows of pairs and of inputs (`equivC_of_sameHitsAt_points`), and the
counting step carries hitting alike through a context, window by window
(`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`). So it is enough that `F` and `F'` hit
alike the transports of those windows, and these are rectangles of typed patterns, which
`SameHitting` is about (`sameHitsAt_of_sameHitting`):
- `≃_c`: the windows of pairs and of inputs themselves (`isPointedWindow_pointWindow`,
  `isPointedWindow_inputWindow`);
- a left context: their transports along its stars (`isPatternWindow_transportLeft`);
- a right context: their transports along its stars
  (`isPointedWindow_transportRight_pointWindow`, `isPointedWindow_transportRight_inputWindow`);
- a two-sided context: transported along a star of the right context, then along a star of the
  left one.
For every selected execution of each side (`keyedJoin_of_selected`); no `HMGU`. Typed patterns
enter through the last four lemmas only. -/
theorem contextSoundnessHitting_holds : contextSoundnessHitting := by
  intro κ a b A B ha hb F F' hF hF' hSH
  have hpat : ∀ W, IsPatternWindow A B W → SameHitsAt κ a b F F' W :=
    fun W hW => sameHitsAt_of_sameHitting ha hb hF hF' hSH hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact equivC_of_sameHitsAt_points ha hb hF hF'
      (fun x₀ z₀ => hpat _ (isPointedWindow_pointWindow A B x₀ z₀).isPatternWindow)
      (fun x₀ => hpat _ (isPointedWindow_inputWindow A B x₀).isPatternWindow)
  · intro x X hx p hp E E' hE hE'
    obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected hx ha hb hp hF hE
    obtain ⟨hEp', key', hk'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE'
    have hW : ∀ W, IsPointedWindow X B W → SameHitsAt κ x b E E' W := fun W hW =>
      sameHitsAt_keyedJoin_left hk hk' W fun i =>
        hpat _ (isPatternWindow_transportLeft hx ha hp i hW)
    exact equivC_of_sameHitsAt_points hx hb hEp hEp'
      (fun x₀ z₀ => hW _ (isPointedWindow_pointWindow X B x₀ z₀))
      (fun x₀ => hW _ (isPointedWindow_inputWindow X B x₀))
  · intro c C hc h hh E E' hE hE'
    obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected ha hb hc hF hh hE
    obtain ⟨hEp', key', hk'⟩ := keyedJoin_of_selected ha hb hc hF' hh hE'
    exact equivC_of_sameHitsAt_points ha hc hEp hEp'
      (fun x₀ z₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j => hpat _
        (isPointedWindow_transportRight_pointWindow A hb hc hh j x₀ z₀).isPatternWindow)
      (fun x₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j => hpat _
        (isPointedWindow_transportRight_inputWindow A hb hc hh j x₀).isPatternWindow)
  · intro x c X C hx hc p h hp hh E₁ E₁' E E' hE₁ hE₁' hE hE'
    obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hx ha hb hp hF hE₁
    obtain ⟨hp₁', key₁', hk₁'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE₁'
    obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected hx hb hc hp₁ hh hE
    obtain ⟨hEp', key', hk'⟩ := keyedJoin_of_selected hx hb hc hp₁' hh hE'
    have hW₁ : ∀ W, IsPointedWindow X B W → SameHitsAt κ x b E₁ E₁' W := fun W hW =>
      sameHitsAt_keyedJoin_left hk₁ hk₁' W fun i =>
        hpat _ (isPatternWindow_transportLeft hx ha hp i hW)
    exact equivC_of_sameHitsAt_points hx hc hEp hEp'
      (fun x₀ z₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j =>
        hW₁ _ (isPointedWindow_transportRight_pointWindow X hb hc hh j x₀ z₀))
      (fun x₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j =>
        hW₁ _ (isPointedWindow_transportRight_inputWindow X hb hc hh j x₀))

end HittingSoundness

/-! ## T7: separation by the hitting function -/

section HittingSeparation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u x a b c : Nat}
  {A B : CaseSort genSignature.Base} {p F F' h E E' E₁ : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **The counting step through a left context with one star** (support; ledger S0.exec): if the
stars of `p` are all at index `0`, a keyed join of `p` and `F` has a star, or two distinct stars,
inside `W` iff `F` has inside `W` transported along that star. The counting step
(`hitOnce_keyedJoin_left`, `hitTwice_keyedJoin_left`), with no second star of the context. For any
window. -/
theorem hit_keyedJoin_left_oneStar {key : Nat → Nat × Nat} (hk : KeyedJoin κ x a b p F E key)
    (hp0 : ∀ i x₀ y, StarRelates κ x a p i x₀ y → i = 0)
    (W : Term signature → Term signature → Prop) :
    (HitOnce κ x b E W ↔ HitOnce κ a b F (transportLeft κ x a p 0 W)) ∧
      (HitTwice κ x b E W ↔ HitTwice κ a b F (transportLeft κ x a p 0 W)) := by
  have h0 : ∀ {i k : Nat}, StarHits κ a b F (transportLeft κ x a p i W) k → i = 0 :=
    fun ⟨_, _, ⟨_, hr, _⟩, _⟩ => hp0 _ _ _ hr
  constructor
  · rw [hitOnce_keyedJoin_left hk]
    constructor
    · rintro ⟨i, k, hi⟩
      obtain rfl := h0 hi
      exact ⟨k, hi⟩
    · exact fun hF => ⟨0, hF⟩
  · rw [hitTwice_keyedJoin_left hk]
    constructor
    · rintro (⟨i, k, k', hkk, g, g'⟩ | ⟨i, i', hii, ⟨k, g⟩, ⟨k', g'⟩⟩)
      · obtain rfl := h0 g
        exact ⟨k, k', hkk, g, g'⟩
      · exact absurd ((h0 g).trans (h0 g').symm) hii
    · exact fun hF => .inl ⟨0, hF⟩

/-- **The counting step through a right context with one star** (support; ledger S0.exec): if the
stars of `h` are all at index `0`, a keyed join of `F` and `h` has a star, or two distinct stars,
inside `W` iff `F` has inside `W` transported along that star. For any window. -/
theorem hit_keyedJoin_right_oneStar {key : Nat → Nat × Nat} (hk : KeyedJoin κ a b c F h E key)
    (hh0 : ∀ j y z, StarRelates κ b c h j y z → j = 0)
    (W : Term signature → Term signature → Prop) :
    (HitOnce κ a c E W ↔ HitOnce κ a b F (transportRight κ b c h 0 W)) ∧
      (HitTwice κ a c E W ↔ HitTwice κ a b F (transportRight κ b c h 0 W)) := by
  have h0 : ∀ {j k : Nat}, StarHits κ a b F (transportRight κ b c h j W) k → j = 0 :=
    fun ⟨_, _, ⟨_, hr, _⟩, _⟩ => hh0 _ _ _ hr
  constructor
  · rw [hitOnce_keyedJoin_right hk]
    constructor
    · rintro ⟨j, k, hj⟩
      obtain rfl := h0 hj
      exact ⟨k, hj⟩
    · exact fun hF => ⟨0, hF⟩
  · rw [hitTwice_keyedJoin_right hk]
    constructor
    · rintro (⟨j, k, k', hkk, g, g'⟩ | ⟨j, j', hjj, ⟨k, g⟩, ⟨k', g'⟩⟩)
      · obtain rfl := h0 g
        exact ⟨k, k', hkk, g, g'⟩
      · exact absurd ((h0 g).trans (h0 g').symm) hjj
    · exact fun hF => .inl ⟨0, hF⟩

/-- **The stars of the composite between `[+i(⋆), −o(P)]` and `[+i(Q), −o(⋆)]` are the stars of
`F` inside the window of `P` and `Q`** (generated; ledger G1.comp, given S0.* and S1.wire; the
track's brief, T7, its counting half, by the coordinator's note): for a per-star arrow `F : A → B`
between generated types, typed patterns `P` of `T_A` and `Q` of `T_B`, and an atom `u` of sort `1`,
every selected composite `E` of (a selected composite of `[+i(⋆), −o(P)]` then `F`) then
`[+i(Q), −o(⋆)]` is a per-star arrow `1 → 1` that has a star relating `⋆` to `⋆` iff some star of
`F` hits the window, and two distinct such stars iff two distinct stars of `F` hit it. The
counting step, through the one star of each context
(`hit_keyedJoin_right_oneStar`, `hit_keyedJoin_left_oneStar`): the pair's window `(⋆, ⋆)`,
transported along the right star and then the left one, is the rectangle of `P` and `Q`. -/
theorem hits_between_oneStars (hu : κ u = some .one) (ha : κ a = some A) (hb : κ b = some B)
    {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature} (hP : InT genSignature ΓP A P)
    (hQ : InT genSignature ΓQ B Q) (hF : PerStarArrow κ a b F)
    (hE₁ : SelectedCompositeExecution a (oneStarArrow unitTerm P) F E₁)
    (hE : SelectedCompositeExecution b E₁ (oneStarArrow Q unitTerm) E) :
    PerStarArrow κ u u E ∧
      (HitOnce κ u u E (pointWindow unitTerm unitTerm) ↔ WindowHit κ a b F ΓP P ΓQ Q) ∧
      (HitTwice κ u u E (pointWindow unitTerm unitTerm) ↔ WindowHitTwice κ a b F ΓP P ΓQ Q) := by
  have hp : PerStarArrow κ u a (oneStarArrow unitTerm P) :=
    perStarArrow_oneStarArrow hu ha InTWith.unit hP
  have hh : PerStarArrow κ b u (oneStarArrow Q unitTerm) :=
    perStarArrow_oneStarArrow hb hu hQ InTWith.unit
  obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hu ha hb hp hF hE₁
  obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected hu hb hu hp₁ hh hE
  obtain ⟨r₁, r₂⟩ := hit_keyedJoin_right_oneStar hk
    (fun j _ _ hr => occurs_oneStarArrow.mp hr.occurs) (pointWindow unitTerm unitTerm)
  obtain ⟨l₁, l₂⟩ := hit_keyedJoin_left_oneStar hk₁
    (fun i _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (transportRight κ b u (oneStarArrow Q unitTerm) 0 (pointWindow unitTerm unitTerm))
  -- the pair's window, transported along the two stars, is the rectangle of `P` and `Q`
  have hwin : ∀ y z, transportLeft κ u a (oneStarArrow unitTerm P) 0
      (transportRight κ b u (oneStarArrow Q unitTerm) 0 (pointWindow unitTerm unitTerm)) y z ↔
        InstanceSet genSignature ΓP P y ∧ InstanceSet genSignature ΓQ Q z := by
    intro y z
    constructor
    · rintro ⟨x₀, hpr, z', hhr, -⟩
      obtain ⟨-, σ, hσ, -, hy⟩ := (starRelates_oneStarArrow_iff hu ha InTWith.unit hP x₀ y).mp hpr
      obtain ⟨-, τ, hτ, hz, -⟩ := (starRelates_oneStarArrow_iff hb hu hQ InTWith.unit z z').mp hhr
      exact ⟨⟨σ, hσ, hy⟩, ⟨τ, hτ, hz⟩⟩
    · rintro ⟨⟨σ, hσ, hy⟩, ⟨τ, hτ, hz⟩⟩
      exact ⟨unitTerm, (starRelates_oneStarArrow_iff hu ha InTWith.unit hP unitTerm y).mpr
          ⟨rfl, σ, hσ, subst_unitTerm σ, hy⟩,
        unitTerm, (starRelates_oneStarArrow_iff hb hu hQ InTWith.unit z unitTerm).mpr
          ⟨rfl, τ, hτ, hz, subst_unitTerm τ⟩, rfl, rfl⟩
  have hstar : ∀ k, StarHits κ a b F (transportLeft κ u a (oneStarArrow unitTerm P) 0
      (transportRight κ b u (oneStarArrow Q unitTerm) 0 (pointWindow unitTerm unitTerm))) k ↔
        StarHitsWindow κ a b F ΓP P ΓQ Q k := fun k =>
    ⟨fun ⟨y, z, hw, hr⟩ =>
        let ⟨h₁, h₂⟩ := (hwin y z).mp hw
        ⟨y, z, h₁, h₂, hr⟩,
      fun ⟨y, z, h₁, h₂, hr⟩ => ⟨y, z, (hwin y z).mpr ⟨h₁, h₂⟩, hr⟩⟩
  exact ⟨hEp,
    r₁.trans (l₁.trans ⟨fun ⟨k, g⟩ => ⟨k, (hstar k).mp g⟩, fun ⟨k, g⟩ => ⟨k, (hstar k).mpr g⟩⟩),
    r₂.trans (l₂.trans
      ⟨fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (hstar k).mp g, (hstar k').mp g'⟩,
        fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (hstar k).mpr g, (hstar k').mpr g'⟩⟩)⟩

/-- **The empty constellation passes a test** (support; ledger S0.psh): against the point
`[−i(x₀)]`, `x₀` a value of `A`, at `⊢ A^⊥, B`. The union is the point alone, whose ray has no
partner, so its one-star diagram is the one correct saturated diagram, one shadow class
(`noLink_probe_of_empty`, `shadowIsoSingle`), as `ε` passes `∅` (`psh_discardStar_empty`). The
point is an interface test. So the empty constellation is not `≃_c` to a constellation that fails
every test. -/
theorem psh_empty_point (ha : κ a = some A) {x₀ : Term signature}
    (hx₀ : IsValue genSignature A x₀) :
    TestUniverse (arrowLocation κ a b) (point (rootSite 0) x₀) ∧
      PSh (arrowLocation κ a b) (emptyConstellation signature) (point (rootSite 0) x₀) := by
  have hM₀ : ∀ k, ¬ Occurs (emptyConstellation signature) k := not_occurs_empty signature
  have hR : LinkEdge (pairUnion (emptyConstellation signature) (point (rootSite 0) x₀))
      (DualC (arrowLocation κ a b)) → False := noLink_probe_of_empty hM₀
  have h1 : Occurs (pairUnion (emptyConstellation signature) (point (rootSite 0) x₀)) 1 :=
    occurs_pairUnion_odd (k := 0) rfl
  have hocc : ∀ {n : Nat},
      Occurs (pairUnion (emptyConstellation signature) (point (rootSite 0) x₀)) n → n = 1 :=
    fun {n} hn => by
      rcases occurs_probeUnion hn with ⟨-, h0⟩ | hn1
      · exact absurd h0 (hM₀ _)
      · exact hn1
  have hray : ∀ {n q : Nat} {r : Term signature},
      (pairUnion (emptyConstellation signature) (point (rootSite 0) x₀)).rayRef n q = some r →
        r = LocalisedStellar.siteRay false (rootSite 0) x₀ := fun {n q r} hr => by
    rcases rayRef_probeUnion hr with ⟨-, hm⟩ | ⟨-, -, hrr⟩
    · exact absurd (RawConstellation.isSome_of_rayRef hm) (hM₀ _)
    · exact hrr
  have hnp : ∀ k q j q', ¬ PartnerC (arrowLocation κ a b)
      (pairUnion (emptyConstellation signature) (point (rootSite 0) x₀)) k q j q' := by
    rintro k q j q' ⟨r, r', hr, hr', hd⟩
    rw [hray hr, hray hr'] at hd
    exact not_dualC_self hd
  have hone : ShadowClassCount (arrowLocation κ a b) (emptyConstellation signature)
      (point (rootSite 0) x₀) 1 :=
    ⟨fun _ => LinkDiagram.single _ _ 1 h1, fun _ => LinkDiagram.single_correctSaturated hR 1 h1,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ 1 h1
        (hocc (δ.map.vertexDefined _))⟩⟩⟩
  have hTU : UniverseOne (arrowLocation κ a b) (point (rootSite 0) x₀) :=
    ⟨typed_point_of_caseTypedAt
      ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
      (isValue_iff_inT_none.mp hx₀), 1, fun n hn => by
        have := RawConstellation.ofList_isSome_iff.mp hn
        simp at this
        omega⟩
  have hnoAltE : ∀ k d,
      ¬ IsAlternative (arrowLocation κ a b) (emptyConstellation signature) k d :=
    fun _ _ ⟨_, ⟨_, _, hq⟩, _⟩ => by cases hq
  have hnoAltT : ∀ k d, ¬ IsAlternative (arrowLocation κ a b) (point (rootSite 0) x₀) k d := by
    rintro k d ⟨-, ⟨q, t, hq⟩, -⟩
    exact absurd (LocalisedStellar.siteRay_inj (LocalisedStellar.oneRay_rayRef hq).2.2).1
      (by decide)
  refine ⟨⟨hTU, fun k q j q' r r' hr hr' hd => ?_⟩,
    ⟨⟨⟨typed_empty, 0, fun _ hk => by cases hk⟩, hTU,
      h3c_of_noPartner (splitsWellShaped_of_noAlt hnoAltE) (splitsWellShaped_of_noAlt hnoAltT)
        hnp⟩, 1, hone⟩, hone⟩
  rw [(LocalisedStellar.oneRay_rayRef hr).2.2, (LocalisedStellar.oneRay_rayRef hr').2.2] at hd
  exact not_dualC_self hd

/-- **A star of a per-star arrow `1 → 1` is inside the window `(⋆, ⋆)`** (support; ledger
S0.sequent): it relates values of `1`, and `⋆` is the only one. -/
theorem starHits_unit_iff (hu : κ u = some .one) (hE : PerStarArrow κ u u E) {o : Nat} :
    StarHits κ u u E (pointWindow unitTerm unitTerm) o ↔ Occurs E o := by
  refine ⟨fun ho => ho.occurs, fun ho => ?_⟩
  obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
  obtain ⟨hx₀, hz⟩ := hr.isValue hu hu hE.shape
  exact ⟨x₀, z, ⟨eq_unitTerm_of_isValue_one hx₀, eq_unitTerm_of_isValue_one hz⟩, hr⟩

/-- **A per-star arrow `1 → 1` with no star, one star or several** (support; ledger S0.sequent):
with no star it is the empty constellation; with exactly one it is a member of `⊢ 1^⊥, 1`,
R_c-shaped with a star that admits `⋆` (`arrowSequent_iff_rcShaped_exhaustiveAt`); with two
distinct stars its splits are ill-shaped, both relating `⋆` (`not_splitsWellShaped_of_starRelates`).
Stated by the window `(⋆, ⋆)`, in which every star lies (`starHits_unit_iff`). -/
theorem unit_arrow_cases (hu : κ u = some .one) (hE : PerStarArrow κ u u E) :
    (¬ HitOnce κ u u E (pointWindow unitTerm unitTerm) → E = emptyConstellation signature) ∧
      (HitOnce κ u u E (pointWindow unitTerm unitTerm) →
        ¬ HitTwice κ u u E (pointWindow unitTerm unitTerm) → arrowSequent κ u u E) ∧
      (HitTwice κ u u E (pointWindow unitTerm unitTerm) →
        ¬ SplitsWellShaped (arrowLocation κ u u) E) := by
  refine ⟨fun hno => eq_emptyConstellation_of_forall_not_occurs fun k hk =>
      hno ⟨k, (starHits_unit_iff hu hE).mpr hk⟩, fun ⟨o, ho⟩ hnot => ?_,
    fun ⟨o, o', hoo, ho, ho'⟩ => ?_⟩
  · obtain ⟨x₀, z, ⟨hx₀, hz⟩, hr⟩ := id ho
    have hx₀' : x₀ = unitTerm := hx₀
    rw [hx₀'] at hr
    have hrc : RcShaped κ (arrowPlacement u u) E :=
      rcShaped_of_no_overlap hu hu hE ⟨o, hr.occurs⟩ fun k₁ k₂ _ _ _ hkk h₁ h₂ =>
        hnot ⟨k₁, k₂, hkk, (starHits_unit_iff hu hE).mpr h₁.occurs,
          (starHits_unit_iff hu hE).mpr h₂.occurs⟩
    refine (arrowSequent_iff_rcShaped_exhaustiveAt hu hu).mpr
      ⟨hrc, exhaustiveAt_iff_admitsInput.mpr fun v hv => ⟨o, ?_⟩⟩
    rw [eq_unitTerm_of_isValue_one hv]
    exact hr.admitsInput hE.shape
  · obtain ⟨x₁, z₁, ⟨hx₁, -⟩, h₁⟩ := id ho
    obtain ⟨x₂, z₂, ⟨hx₂, -⟩, h₂⟩ := id ho'
    have hx₁' : x₁ = unitTerm := hx₁
    have hx₂' : x₂ = unitTerm := hx₂
    rw [hx₁'] at h₁
    rw [hx₂'] at h₂
    exact not_splitsWellShaped_of_starRelates hu hE hoo h₁ h₂

/-- **Two per-star arrows `1 → 1` that are `≃_c` have none, one or several stars alike**
(generated; ledger G1.eqc, given S0.*): the three cases of `unit_arrow_cases` are told apart by the
pole. A member is `≃_c` to members only (`arrowSequent_of_equivC`), and neither the empty
constellation nor an arrow with ill-shaped splits is a member; the empty constellation passes a
test (`psh_empty_point`) and an arrow with ill-shaped splits passes none
(`not_psh_of_not_splitsWellShaped`). Classical. -/
theorem sameHitsAt_unit_of_equivC (hu : κ u = some .one) (hE : PerStarArrow κ u u E)
    (hE' : PerStarArrow κ u u E') (heq : EquivC (arrowLocation κ u u) E E') :
    SameHitsAt κ u u E E' (pointWindow unitTerm unitTerm) := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ u u G →
      PerStarArrow κ u u G' → EquivC (arrowLocation κ u u) G G' →
      (HitOnce κ u u G (pointWindow unitTerm unitTerm) →
        HitOnce κ u u G' (pointWindow unitTerm unitTerm)) ∧
      (HitTwice κ u u G (pointWindow unitTerm unitTerm) →
        HitTwice κ u u G' (pointWindow unitTerm unitTerm)) := by
    intro G G' hG hG' hGG
    obtain ⟨-, mG, iG⟩ := unit_arrow_cases hu hG
    obtain ⟨eG', mG', -⟩ := unit_arrow_cases hu hG'
    obtain ⟨hT₀, hpass⟩ := psh_empty_point (κ := κ) (b := u) hu
      (InTWith.unit : IsValue genSignature .one unitTerm)
    -- the empty constellation is no member
    have hnomem : ¬ arrowSequent κ u u (emptyConstellation signature) := fun hm => by
      obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped (rcShaped_of_arrowSequent hu hu hm)
      exact not_occurs_empty signature k hk
    -- an arrow with ill-shaped splits is no member
    have hill : ∀ {H : RawConstellation signature},
        ¬ SplitsWellShaped (arrowLocation κ u u) H → ¬ arrowSequent κ u u H :=
      fun hH hm => hH (rcShaped_of_arrowSequent hu hu hm).splits
    constructor
    · intro h1
      refine Classical.byContradiction fun hno => ?_
      have hG'e := eG' hno
      by_cases h2 : HitTwice κ u u G (pointWindow unitTerm unitTerm)
      · refine not_psh_of_not_splitsWellShaped (iG h2) ((hGG _ hT₀).mpr ?_)
        rw [hG'e]
        exact hpass
      · have hmem := mG h1 h2
        have hmem' := arrowSequent_of_equivC hu hu hmem hGG.symm
        rw [hG'e] at hmem'
        exact hnomem hmem'
    · intro h2
      refine Classical.byContradiction fun hno => ?_
      by_cases h1' : HitOnce κ u u G' (pointWindow unitTerm unitTerm)
      · exact hill (iG h2) (arrowSequent_of_equivC hu hu (mG' h1' hno) hGG)
      · refine not_psh_of_not_splitsWellShaped (iG h2) ((hGG _ hT₀).mpr ?_)
        rw [eG' h1']
        exact hpass
  obtain ⟨a₁, a₂⟩ := key hE hE' heq
  obtain ⟨b₁, b₂⟩ := key hE' hE heq.symm
  exact ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩

/-- **T7, proved: a different capped hitting function gives a separating context of one star on
each side** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`hittingSeparation`): the two arrows differ at a window of two typed patterns `P` and `Q`
(classically). Between `[+i(⋆), −o(P)]` and `[+i(Q), −o(⋆)]`, every selected composite has a star,
or two distinct stars, iff its arrow has a star, or two, inside that window
(`hits_between_oneStars`), and two per-star arrows `1 → 1` that are `≃_c` agree on both
(`sameHitsAt_unit_of_equivC`). Under `HMGU` the four composites exist
(`exists_selected_perStar`). -/
theorem hittingSeparation_holds : hittingSeparation := by
  intro κ u a b A B hu ha hb F F' hF hF' hnSH
  obtain ⟨A', hn⟩ := Classical.not_forall.mp hnSH
  obtain ⟨B', hn⟩ := Classical.not_forall.mp hn
  obtain ⟨ha', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hb', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨ΓP, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨P, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨ΓQ, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨Q, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨hP, hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hQ, hdiff⟩ := Classical.not_imp.mp hn
  obtain rfl : A' = A := Option.some.inj (ha'.symm.trans ha)
  obtain rfl : B' = B := Option.some.inj (hb'.symm.trans hb)
  have hp : PerStarArrow κ u a (oneStarArrow unitTerm P) :=
    perStarArrow_oneStarArrow hu ha InTWith.unit hP
  have hh : PerStarArrow κ b u (oneStarArrow Q unitTerm) :=
    perStarArrow_oneStarArrow hb hu hQ InTWith.unit
  refine ⟨ΓP, P, ΓQ, Q, hP, hQ, hp, hh, fun E₁ E₁' E E' hE₁ hE₁' hE hE' heq => ?_,
    fun hMGU => ?_⟩
  · obtain ⟨hEp, o₁, o₂⟩ := hits_between_oneStars hu ha hb hP hQ hF hE₁ hE
    obtain ⟨hEp', o₁', o₂'⟩ := hits_between_oneStars hu ha hb hP hQ hF' hE₁' hE'
    obtain ⟨s₁, s₂⟩ := sameHitsAt_unit_of_equivC hu hEp hEp' heq
    exact hdiff ⟨o₁.symm.trans (s₁.trans o₁'), o₂.symm.trans (s₂.trans o₂')⟩
  · obtain ⟨E₁, hE₁⟩ := exists_selected_perStar hMGU hu ha hb hp hF
    obtain ⟨E₁', hE₁'⟩ := exists_selected_perStar hMGU hu ha hb hp hF'
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hu hb hu
      (keyedJoin_of_selected hu ha hb hp hF hE₁).1 hh
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU hu hb hu
      (keyedJoin_of_selected hu ha hb hp hF' hE₁').1 hh
    exact ⟨E₁, E₁', E, E', hE₁, hE₁', hE, hE'⟩

/-- **On all per-star arrows, context equivalence is the same capped hitting function** (generated;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; T6 and T7 together, as T4 is on R_c-shaped arrows):
with principal unifiers and an atom `u` of sort `1`, two per-star arrows `A → B` between generated
types, with or without a star, are context-equivalent iff they have the same capped hitting
function. (⇐) is T6, with neither hypothesis. (⇒) is T7: the separating composites exist under
`HMGU`, and the two-sided context equivalence says they are `≃_c`. It characterises
`ContextEquiv` as defined, one context on each side; that composition keeps this relation
is `contextEquiv_selected_left` and `contextEquiv_selected_right`, below. -/
theorem contextEquiv_iff_sameHitting (hMGU : HMGU) (hu : κ u = some .one) (ha : κ a = some A)
    (hb : κ b = some B) (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') :
    ContextEquiv κ a b F F' ↔ SameHitting κ a b F F' := by
  constructor
  · intro hce
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨ΓP, P, ΓQ, Q, -, -, hp, hh, hsep, hex⟩ :=
      hittingSeparation_holds κ u a b A B hu ha hb F F' hF hF' hn
    obtain ⟨E₁, E₁', E, E', hE₁, hE₁', hE, hE'⟩ := hex hMGU
    exact hsep E₁ E₁' E E' hE₁ hE₁' hE hE'
      (hce.2.2.2 u u .one .one hu hu _ _ hp hh E₁ E₁' E E' hE₁ hE₁' hE hE')
  · exact contextSoundnessHitting_holds κ a b A B ha hb F F' hF hF'

end HittingSeparation

/-! ## Composition respects context equivalence

The track's question, closed up: context equivalence, with one context on each side, is itself
kept by composition by the selected execution, on either side, under `HMGU`. A context of a
composite is a composite of contexts, up to `≃_c`: by T8, and by the fact that the two bracketings
of three arrows cover each other, which composition keeps. `HMGU` is used for the existence of the
rebracketed composites, through which the `≃_c` are chained. -/

section Congruence

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x y a b c : Nat}
  {X Y A B C : CaseSort genSignature.Base}
  {p F F' h E E' E₁ E₂ G G₁ H H₁ : RawConstellation signature}

/-- **The two bracketings of three per-star arrows cover each other** (support; ledger S0.exec):
both are per-star arrows and ternary joins of the three (`keyedJoin_of_selected`,
`keyedJoin₃_left`, `keyedJoin₃_right`, `pointCover_of_keyedJoin₃`). T8 is its reading by the
pole. -/
theorem pointCover_bracketings (hx : κ x = some X) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hp : PerStarArrow κ x a p) (hF : PerStarArrow κ a b F)
    (hh : PerStarArrow κ b c h) (hE₁ : SelectedCompositeExecution a p F E₁)
    (hE : SelectedCompositeExecution b E₁ h E) (hE₂ : SelectedCompositeExecution b F h E₂)
    (hE' : SelectedCompositeExecution a p E₂ E') :
    PointCover κ x c E E' ∧ PointCover κ x c E' E ∧ PerStarArrow κ x c E ∧
      PerStarArrow κ x c E' := by
  obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hx ha hb hp hF hE₁
  obtain ⟨hpE, key, hk⟩ := keyedJoin_of_selected hx hb hc hp₁ hh hE
  obtain ⟨hp₂, key₂, hk₂⟩ := keyedJoin_of_selected ha hb hc hF hh hE₂
  obtain ⟨hpE', key', hk'⟩ := keyedJoin_of_selected hx ha hc hp hp₂ hE'
  have hL := keyedJoin₃_left hpE hk₁ hk
  have hR := keyedJoin₃_right hpE' hk₂ hk'
  exact ⟨pointCover_of_keyedJoin₃ hL hR, pointCover_of_keyedJoin₃ hR hL, hpE, hpE'⟩

/-- **Two per-star arrows that cover each other, each then composed with one arrow, give `≃_c`
composites** (generated; ledger G1.comp, given S0.* and S1.wire): `pointCover_composite`, with the
arrow covering itself, and `equivC_of_pointCover`. For every selected execution of each. -/
theorem equivC_selected_right_of_pointCover (hy : κ y = some Y) (hb : κ b = some B)
    (hc : κ c = some C) (hG₁ : PerStarArrow κ y b G₁) (hH₁ : PerStarArrow κ y b H₁)
    (hh : PerStarArrow κ b c h) (c₁ : PointCover κ y b G₁ H₁) (c₂ : PointCover κ y b H₁ G₁)
    (hG : SelectedCompositeExecution b G₁ h G) (hH : SelectedCompositeExecution b H₁ h H) :
    EquivC (arrowLocation κ y c) G H :=
  equivC_of_pointCover hy hc (keyedJoin_of_selected hy hb hc hG₁ hh hG).1
    (keyedJoin_of_selected hy hb hc hH₁ hh hH).1
    (pointCover_composite hy hb hc hG₁ hH₁ hh hh c₁ (PointCover.refl h) hG hH)
    (pointCover_composite hy hb hc hH₁ hG₁ hh hh c₂ (PointCover.refl h) hH hG)

/-- **Composition on the left respects context equivalence** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): with principal unifiers, if `F` and `F'`, per-star arrows `A → B`
between generated types, are context-equivalent, then so are every selected composite of `p` then
`F` and every selected composite of `p` then `F'`, for every per-star `p : X → A`.
- `≃_c`, and in right contexts: the left and the two-sided equivalences of `F` and `F'`.
- In a left context `q`: by T8, each composite is `≃_c` to a composite of (a composite of `q` then
  `p`) then `F`, or `F'`, and those are `≃_c` by the left equivalence of `F` and `F'`.
- In a two-sided context: the two bracketings of `q`, `p` and `F` cover each other
  (`pointCover_bracketings`), which the right context keeps
  (`equivC_selected_right_of_pointCover`); then the two-sided equivalence of `F` and `F'`.
`HMGU` gives the rebracketed composites, through which the `≃_c` are chained. -/
theorem contextEquiv_selected_left (hMGU : HMGU) (hx : κ x = some X) (ha : κ a = some A)
    (hb : κ b = some B) (hp : PerStarArrow κ x a p) (hF : PerStarArrow κ a b F)
    (hF' : PerStarArrow κ a b F') (hce : ContextEquiv κ a b F F')
    (hE : SelectedCompositeExecution a p F E) (hE' : SelectedCompositeExecution a p F' E') :
    ContextEquiv κ x b E E' := by
  obtain ⟨-, hL, -, hT⟩ := hce
  refine ⟨hL x X hx p hp E E' hE hE', ?_,
    fun c C hc h hh G G' hG hG' => hT x c X C hx hc p h hp hh E E' G G' hE hE' hG hG', ?_⟩
  · intro y Y hy q hq G G' hG hG'
    obtain ⟨Eqp, hqp⟩ := exists_selected_perStar hMGU hy hx ha hq hp
    have hqpP := (keyedJoin_of_selected hy hx ha hq hp hqp).1
    obtain ⟨H, hH⟩ := exists_selected_perStar hMGU hy ha hb hqpP hF
    obtain ⟨H', hH'⟩ := exists_selected_perStar hMGU hy ha hb hqpP hF'
    have t := (contextBracketing_holds κ y x a b Y X A B hy hx ha hb q p F hq hp hF).1
      Eqp H E G hqp hH hE hG
    have t' := (contextBracketing_holds κ y x a b Y X A B hy hx ha hb q p F' hq hp hF').1
      Eqp H' E' G' hqp hH' hE' hG'
    exact t.symm.trans ((hL y Y hy Eqp hqpP H H' hH hH').trans t')
  · intro y c Y C hy hc q h hq hh G₁ G₁' G G' hG₁ hG₁' hG hG'
    obtain ⟨Eqp, hqp⟩ := exists_selected_perStar hMGU hy hx ha hq hp
    have hqpP := (keyedJoin_of_selected hy hx ha hq hp hqp).1
    obtain ⟨H₁, hH₁⟩ := exists_selected_perStar hMGU hy ha hb hqpP hF
    obtain ⟨H₁', hH₁'⟩ := exists_selected_perStar hMGU hy ha hb hqpP hF'
    obtain ⟨c₁, c₂, pH₁, pG₁⟩ := pointCover_bracketings hy hx ha hb hq hp hF hqp hH₁ hE hG₁
    obtain ⟨c₁', c₂', pH₁', pG₁'⟩ :=
      pointCover_bracketings hy hx ha hb hq hp hF' hqp hH₁' hE' hG₁'
    obtain ⟨H, hH⟩ := exists_selected_perStar hMGU hy hb hc pH₁ hh
    obtain ⟨H', hH'⟩ := exists_selected_perStar hMGU hy hb hc pH₁' hh
    have e := equivC_selected_right_of_pointCover hy hb hc pG₁ pH₁ hh c₂ c₁ hG hH
    have e' := equivC_selected_right_of_pointCover hy hb hc pG₁' pH₁' hh c₂' c₁' hG' hH'
    exact e.trans ((hT y c Y C hy hc Eqp h hqpP hh H₁ H₁' H H' hH₁ hH₁' hH hH').trans e'.symm)

/-- **Composition on the right respects context equivalence** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): with principal unifiers, if `F` and `F'`, per-star arrows `A → B`
between generated types, are context-equivalent, then so are every selected composite of `F` then
`h` and every selected composite of `F'` then `h`, for every per-star `h : B → C`.
- `≃_c`: the right equivalence of `F` and `F'`.
- In a left context `q`: by T8, each composite is `≃_c` to a composite of (a composite of `q` then
  `F`, or `F'`) then `h`, and those are `≃_c` by the two-sided equivalence.
- In a right context `h₂`: by T8, each composite is `≃_c` to a composite of `F`, or `F'`, then (a
  composite of `h` then `h₂`), and those are `≃_c` by the right equivalence.
- In a two-sided context: the two bracketings of `q`, `F` and `h` cover each other, which `h₂`
  keeps; then T8 moves `h` to `h₂`, and the two-sided equivalence applies.
`HMGU` gives the rebracketed composites. -/
theorem contextEquiv_selected_right (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F')
    (hh : PerStarArrow κ b c h) (hce : ContextEquiv κ a b F F')
    (hE : SelectedCompositeExecution b F h E) (hE' : SelectedCompositeExecution b F' h E') :
    ContextEquiv κ a c E E' := by
  obtain ⟨-, -, hR, hT⟩ := hce
  refine ⟨hR c C hc h hh E E' hE hE', ?_, ?_, ?_⟩
  · intro y Y hy q hq G G' hG hG'
    obtain ⟨K₁, hK₁⟩ := exists_selected_perStar hMGU hy ha hb hq hF
    obtain ⟨K₁', hK₁'⟩ := exists_selected_perStar hMGU hy ha hb hq hF'
    have pK₁ := (keyedJoin_of_selected hy ha hb hq hF hK₁).1
    have pK₁' := (keyedJoin_of_selected hy ha hb hq hF' hK₁').1
    obtain ⟨K, hK⟩ := exists_selected_perStar hMGU hy hb hc pK₁ hh
    obtain ⟨K', hK'⟩ := exists_selected_perStar hMGU hy hb hc pK₁' hh
    have t := (contextBracketing_holds κ y a b c Y A B C hy ha hb hc q F h hq hF hh).1
      K₁ K E G hK₁ hK hE hG
    have t' := (contextBracketing_holds κ y a b c Y A B C hy ha hb hc q F' h hq hF' hh).1
      K₁' K' E' G' hK₁' hK' hE' hG'
    exact t.symm.trans ((hT y c Y C hy hc q h hq hh K₁ K₁' K K' hK₁ hK₁' hK hK').trans t')
  · intro d D hd h₂ hh₂ G G' hG hG'
    obtain ⟨Ehh, hhh⟩ := exists_selected_perStar hMGU hb hc hd hh hh₂
    have pEhh := (keyedJoin_of_selected hb hc hd hh hh₂ hhh).1
    obtain ⟨K, hK⟩ := exists_selected_perStar hMGU ha hb hd hF pEhh
    obtain ⟨K', hK'⟩ := exists_selected_perStar hMGU ha hb hd hF' pEhh
    have t := (contextBracketing_holds κ a b c d A B C D ha hb hc hd F h h₂ hF hh hh₂).1
      E G Ehh K hE hG hhh hK
    have t' := (contextBracketing_holds κ a b c d A B C D ha hb hc hd F' h h₂ hF' hh hh₂).1
      E' G' Ehh K' hE' hG' hhh hK'
    exact t.trans ((hR d D hd Ehh pEhh K K' hK hK').trans t'.symm)
  · intro y d Y D hy hd q h₂ hq hh₂ G₁ G₁' G G' hG₁ hG₁' hG hG'
    obtain ⟨K₁, hK₁⟩ := exists_selected_perStar hMGU hy ha hb hq hF
    obtain ⟨K₁', hK₁'⟩ := exists_selected_perStar hMGU hy ha hb hq hF'
    have pK₁ := (keyedJoin_of_selected hy ha hb hq hF hK₁).1
    have pK₁' := (keyedJoin_of_selected hy ha hb hq hF' hK₁').1
    obtain ⟨K₂, hK₂⟩ := exists_selected_perStar hMGU hy hb hc pK₁ hh
    obtain ⟨K₂', hK₂'⟩ := exists_selected_perStar hMGU hy hb hc pK₁' hh
    obtain ⟨c₁, c₂, pK₂, pG₁⟩ := pointCover_bracketings hy ha hb hc hq hF hh hK₁ hK₂ hE hG₁
    obtain ⟨c₁', c₂', pK₂', pG₁'⟩ :=
      pointCover_bracketings hy ha hb hc hq hF' hh hK₁' hK₂' hE' hG₁'
    obtain ⟨M, hM⟩ := exists_selected_perStar hMGU hy hc hd pK₂ hh₂
    obtain ⟨M', hM'⟩ := exists_selected_perStar hMGU hy hc hd pK₂' hh₂
    have e := equivC_selected_right_of_pointCover hy hc hd pG₁ pK₂ hh₂ c₂ c₁ hG hM
    have e' := equivC_selected_right_of_pointCover hy hc hd pG₁' pK₂' hh₂ c₂' c₁' hG' hM'
    obtain ⟨Ehh, hhh⟩ := exists_selected_perStar hMGU hb hc hd hh hh₂
    have pEhh := (keyedJoin_of_selected hb hc hd hh hh₂ hhh).1
    obtain ⟨N, hN⟩ := exists_selected_perStar hMGU hy hb hd pK₁ pEhh
    obtain ⟨N', hN'⟩ := exists_selected_perStar hMGU hy hb hd pK₁' pEhh
    have t := (contextBracketing_holds κ y b c d Y B C D hy hb hc hd K₁ h h₂ pK₁ hh hh₂).1
      K₂ M Ehh N hK₂ hM hhh hN
    have t' := (contextBracketing_holds κ y b c d Y B C D hy hb hc hd K₁' h h₂ pK₁' hh hh₂).1
      K₂' M' Ehh N' hK₂' hM' hhh hN'
    have m := hT y d Y D hy hd q Ehh hq pEhh K₁ K₁' N N' hK₁ hK₁' hN hN'
    exact e.trans (t.trans (m.trans (t'.symm.trans e'.symm)))

end Congruence

/-! ## Context equivalence is an equivalence relation that composition respects

On per-star arrows between generated types. Reflexivity and symmetry take no hypothesis;
transitivity takes `HMGU`, for the selected composites of the middle arrow. No quotient is taken,
and no category is claimed. -/

section CongruenceLaws

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {F F' F'' G G' E E' : RawConstellation signature}

/-- **Context equivalence is reflexive on per-star arrows** (generated; ledger G1.comp, given S0.*
and S1.wire): a per-star arrow covers itself (`contextEquiv_of_pointCover`). So any two selected
executions of one composite, in any context, are `≃_c`. No `HMGU`. -/
theorem contextEquiv_refl (ha : κ a = some A) (hb : κ b = some B) (hF : PerStarArrow κ a b F) :
    ContextEquiv κ a b F F :=
  contextEquiv_of_pointCover ha hb hF hF (PointCover.refl F) (PointCover.refl F)

/-- **Context equivalence is symmetric** (support; ledger S0.interface): `≃_c` is. -/
theorem contextEquiv_symm (h : ContextEquiv κ a b F F') : ContextEquiv κ a b F' F :=
  ⟨h.1.symm, fun x X hx p hp E E' hE hE' => (h.2.1 x X hx p hp E' E hE' hE).symm,
    fun c C hc g hg E E' hE hE' => (h.2.2.1 c C hc g hg E' E hE' hE).symm,
    fun x c X C hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE' =>
      (h.2.2.2 x c X C hx hc p g hp hg E₁' E₁ E' E hE₁' hE₁ hE' hE).symm⟩

/-- **Context equivalence is transitive through a per-star arrow, with principal unifiers**
(generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU): `≃_c` is, and `HMGU` gives the
selected composites of the middle arrow in each context (`exists_selected_perStar`), through which
the `≃_c` are chained. -/
theorem contextEquiv_trans (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hF' : PerStarArrow κ a b F') (h₁ : ContextEquiv κ a b F F')
    (h₂ : ContextEquiv κ a b F' F'') : ContextEquiv κ a b F F'' := by
  refine ⟨h₁.1.trans h₂.1, ?_, ?_, ?_⟩
  · intro x X hx p hp E E'' hE hE''
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU hx ha hb hp hF'
    exact (h₁.2.1 x X hx p hp E E' hE hE').trans (h₂.2.1 x X hx p hp E' E'' hE' hE'')
  · intro c C hc g hg E E'' hE hE''
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha hb hc hF' hg
    exact (h₁.2.2.1 c C hc g hg E E' hE hE').trans (h₂.2.2.1 c C hc g hg E' E'' hE' hE'')
  · intro x c X C hx hc p g hp hg E₁ E₁'' E E'' hE₁ hE₁'' hE hE''
    obtain ⟨E₁', hE₁'⟩ := exists_selected_perStar hMGU hx ha hb hp hF'
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU hx hb hc
      (keyedJoin_of_selected hx ha hb hp hF' hE₁').1 hg
    exact (h₁.2.2.2 x c X C hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE').trans
      (h₂.2.2.2 x c X C hx hc p g hp hg E₁' E₁'' E' E'' hE₁' hE₁'' hE' hE'')

/-- **Composition respects context equivalence, on both sides at once** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU): with principal unifiers, for per-star arrows
`F, F' : A → B` and `G, G' : B → C` between generated types, if `F` and `F'` are
context-equivalent and so are `G` and `G'`, then every selected composite of `F` then `G` is
context-equivalent to every selected composite of `F'` then `G'`: through a selected composite of
`F'` then `G` (`contextEquiv_selected_right`, `contextEquiv_selected_left`,
`contextEquiv_trans`). -/
theorem contextEquiv_selected (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F')
    (hG : PerStarArrow κ b c G) (hG' : PerStarArrow κ b c G')
    (hFF : ContextEquiv κ a b F F') (hGG : ContextEquiv κ b c G G')
    (hE : SelectedCompositeExecution b F G E) (hE' : SelectedCompositeExecution b F' G' E') :
    ContextEquiv κ a c E E' := by
  obtain ⟨M, hM⟩ := exists_selected_perStar hMGU ha hb hc hF' hG
  exact contextEquiv_trans hMGU ha hc (keyedJoin_of_selected ha hb hc hF' hG hM).1
    (contextEquiv_selected_right hMGU ha hb hc hF hF' hG hFF hE hM)
    (contextEquiv_selected_left hMGU ha hb hc hF' hG hG' hGG hM hE')

/-- **Context equivalence contains every relation inside `≃_c` that composition respects**
(support; ledger S0.interface): if a relation `R` between constellations, at each pair of
interfaces, is inside `≃_c`, and every selected composite with a per-star arrow, on the left and
on the right, keeps it, then `R` is inside context equivalence. By the form of the definition; no
hypothesis on the related constellations, and no `HMGU`. Conversely, under `HMGU`, context
equivalence of per-star arrows between generated types is such a relation
(`contextEquiv_selected_left`, `contextEquiv_selected_right`, with `keyedJoin_of_selected` for the
composites being per-star arrows); that instance is not assembled as one statement. -/
theorem contextEquiv_of_respected
    {R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop}
    (hsub : ∀ a b F F', R a b F F' → EquivC (arrowLocation κ a b) F F')
    (hleft : ∀ x a b X p F F' E E', κ x = some X → PerStarArrow κ x a p → R a b F F' →
      SelectedCompositeExecution a p F E → SelectedCompositeExecution a p F' E' → R x b E E')
    (hright : ∀ a b c C g F F' E E', κ c = some C → PerStarArrow κ b c g → R a b F F' →
      SelectedCompositeExecution b F g E → SelectedCompositeExecution b F' g E' → R a c E E')
    (h : R a b F F') : ContextEquiv κ a b F F' :=
  ⟨hsub _ _ _ _ h,
    fun x X hx p hp E E' hE hE' => hsub _ _ _ _ (hleft x a b X p F F' E E' hx hp h hE hE'),
    fun c C hc g hg E E' hE hE' => hsub _ _ _ _ (hright a b c C g F F' E E' hc hg h hE hE'),
    fun x c X C hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE' =>
      hsub _ _ _ _ (hright x b c C g E₁ E₁' E E' hc hg
        (hleft x a b X p F F' E₁ E₁' hx hp h hE₁ hE₁') hE hE')⟩

end CongruenceLaws

end TranscendentalSyntax.MLL.CaseTyped
