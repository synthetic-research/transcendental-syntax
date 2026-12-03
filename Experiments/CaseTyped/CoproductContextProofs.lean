import Experiments.CaseTyped.CoproductContexts
import Experiments.CaseTyped.ContextualCongruenceProofs
import Experiments.CaseTyped.NegativeGuardProofs

/-!
# R_c⁺: the copairing under the contextual congruence, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the general statements that
`CaseTyped.CoproductContexts` states first, after the review of #529 (items 7 and 1): where
#529's copairing stands under #526's contextual congruence. It proves (a), (b) with its converse,
(c) with its two companions, and the unit at members. No statement of that module is changed here.
The fixture (d) is proved in `CaseTyped.CoproductContextCalibration`, and the absence of an initial
object in `CaseTyped.NoInitialObject`.

**What it proves.**
- *A typing is read through the sorts of its two atoms* (`starRelates_typing`,
  `perStarArrow_typing`, `pointCover_typing`, `sameHitting_typing`): `StarRelates`, `PerStarArrow`,
  `PointCover` and `SameHitting` mention a typing only in the arrows' location and in the two
  sorts. This is the transport between the typings of the operands and of the copairing.
- *The capped hitting function* is an equivalence (`sameHitting_refl`, `sameHitting_symm`,
  `sameHitting_trans`), covering is transitive (`pointCover_trans`), and a window of two typed
  patterns is read as #526's counting step reads a window (`rectWindow`,
  `starHitsWindow_iff_starHits`, `windowHit_iff_hitOnce`, `windowHitTwice_iff_hitTwice`,
  `sameHitsAt_rectWindow`, `sameHitting_of_sameHitsAt_rectWindow`, `starHits_congr`).
- *The stars of a copairing, by their relations* (`starRelates_tagged`, `TaggedJoin`,
  `taggedJoin_of_copairOf`, with `instanceSet_injTerm_iff`): a copairing of two per-star arrows is
  their tagged sum. Each of its stars relates `inl u`, or `inr u`, to what its source star relates
  `u` to; the tags and sources name its stars one to one; and every star of an operand is a
  source. It is to a copairing what #526's `KeyedJoin` is to a selected composite.
- *The counting step for a copairing, for any window* (`summandWindow`, `starHits_taggedJoin`,
  `exists_starHits_taggedJoin`, `hitOnce_taggedJoin`, `hitTwice_taggedJoin`,
  `sameHitsAt_taggedJoin`): the stars of a copairing inside a window are the stars of `f` inside
  its restriction to `inl` together with the stars of `g` inside its restriction to `inr`. So two
  copairings hit a window alike when their operands hit its two restrictions alike.
- *(a)* (`copairSameHitting_holds`, with `sameHitting_copair_iff`): typed patterns enter in two
  lemmas. A rectangle of typed patterns at `B + C`, restricted to a summand, is a rectangle of
  typed patterns there (`isPatternWindow_summand`), by the three forms of a pattern at a sum; and
  the rectangle under `inl`, or `inr`, restricted to its own summand is the rectangle underneath,
  and is empty on the other (`summandWindow_rectWindow_injTerm`, `hit_taggedJoin_injTerm`).
  `sameHitting_copair_typing` is (a) at a typing for each arrow.
- *(b)* (`copairContextEquiv_holds`, `copairContextEquivReflects_holds`, with
  `copairOf_perStarArrow_typing`): (a) at the three typings, #526's T6
  (`contextSoundnessHitting_holds`) for the conclusion, and #526's iff
  (`contextEquiv_iff_sameHitting`) where a hypothesis is a context equivalence.
- *(c)* (`pointCover_copairBeta`, `copairBetaHitting_holds`, `copairBetaContext_holds`,
  `copairBetaExists_holds`, with `starRelates_injArrow`, `perStarArrow_twoRayStar`, `cutTyping`
  and `perStarArrow_injArrow_copair`): a selected composite of an injection then a copairing is a
  keyed join (`keyedJoin_of_selected`) of the injection's one star with the stars of a tagged sum,
  so its stars are the operand's, one for one, with the same relations: the two cover each other
  (`PointCover`). That gives the same capped hitting function (`sameHitting_of_pointCover`) and
  context equivalence (`contextEquiv_of_pointCover`), with no `HMGU`; existence is under `HMGU`
  (`exists_selected_perStar`).
- *The unit at members* (`unitUniquenessMembers_holds`): `CaseTyped.TerminalObject`'s
  `equivC_toUnitArrow_of_member_at`.

**Source contract.** The statements are `CaseTyped.CoproductContexts`', from the review of #529
(6164738061), items 7 and 1, and the brief of this step (porter R7D, wave 6); its source contract
is theirs. The shape of (a)'s proof follows #526's T6, as the coordinator's note of 2 December
2026 set it: the counting step for an arbitrary window, typed patterns in one place. The library
facts used are named in each docstring.

**What is not claimed.**
- Anything beyond the statements proved: no universal property, coproduct or terminal object up
  to `ContextEquiv`, no category up to it, nothing about pairing or products, no identity type and
  nothing about univalence. (b) and (c) are two laws of the construction.
- That (c)'s correspondence of stars is an equality of constellations or of stars: it is a
  bijection of occurrences with equal relations, which `PointCover` records pointwise.
- Anything among all members beyond `unitUniquenessMembers_holds`, and anything for
  constellations that are not per-star arrows.
- A new pole, a new contextual relation or a class count: #526's definitions are used as they
  are, and no existing statement changes.

**Choices made here.**
- *The two operands are read as one family* `cond c₀ g f`, indexed by the side, as
  `CopairOf.sides` reads them, so that each lemma is proved once; the statements read it at `inl`
  and at `inr`.
- *The tagged sum is stated at the fixed typing*, where #529's copairing lives; the typings of (b)
  are carried to it.
- *(a) goes through windows that are any predicate on pairs*, #526's `StarHits`, `HitOnce`,
  `HitTwice` and `SameHitsAt`, and through its `IsPatternWindow` and `sameHitsAt_of_sameHitting`.
- *(c) goes through covering*, not through T6: the proof gives the star-for-star correspondence,
  from which both conclusions follow at once.
- *The typing of a cut is named* (`cutTyping`), three atoms of three sorts, as
  `CaseTyped.ArrowCategory` and `CaseTyped.Coproducts` write it in a `let`.
- *Namespace.* Every declaration here is in `CoproductContexts`, general helpers included, so
  that none meets a name of the parallel work on #526's follow-ups. Candidates to move, none with
  a second consumer yet: the four `_typing` lemmas, the equivalence laws of `SameHitting` and
  `pointCover_trans`, and the window lemmas, beside `sameHitting_of_pointCover` in
  `CaseTyped.ContextualCongruenceProofs`; `instanceSet_injTerm_iff`, beside `injTerm`;
  `perStarArrow_twoRayStar`, beside `caseArrow_twoRayStar`; `starRelates_injArrow`, beside
  `arrowRel_injArrow`; and `cutTyping`, beside `arrowTyping`.

**Choice.** Seven declarations use `Classical.choice`: the six that mention a selected composite
or a context equivalence, whose definitions depend on it in the library (`pointCover_copairBeta`,
`copairBetaHitting_holds`, `copairBetaContext_holds`, `copairBetaExists_holds`,
`copairContextEquiv_holds`, `copairContextEquivReflects_holds`), and
`unitUniquenessMembers_holds`, through D1-a, IC6 and D1-b. Everything else uses `propext` and
`Quot.sound` at most, or no axiom: the transport of typings, the hitting function's laws and
windows, the tagged sum and its counting step, `isPatternWindow_summand`,
`sameHitting_copair_iff`, `sameHitting_copair_typing`, `copairOf_perStarArrow_typing`,
`starRelates_injArrow`, `perStarArrow_twoRayStar`, `perStarArrow_injArrow_copair`, and (a) itself,
`copairSameHitting_holds`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing.
- Generated here, proved: `copairSameHitting_holds` and `sameHitting_copair_typing` (G1.comp,
  given S0.* and S1.syntax); `copairContextEquiv_holds`, `copairContextEquivReflects_holds` and
  `copairBetaExists_holds` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
  `pointCover_copairBeta`, `copairBetaHitting_holds` and `copairBetaContext_holds` (G1.comp, given
  S0.*, S1.syntax and S1.wire); `unitUniquenessMembers_holds` (G1.comp, given S0.* and S1.syntax).
- Support, proved: the transport of typings, the hitting function's laws, covering's
  transitivity, the windows, the tagged sum and its counting step, `sameHitting_copair_iff`,
  `copairOf_perStarArrow_typing`, `starRelates_injArrow`, `perStarArrow_twoRayStar`, `cutTyping`
  and `perStarArrow_injArrow_copair` (S0.sequent); `instanceSet_injTerm_iff`,
  `isPatternWindow_summand` and `summandWindow_rectWindow_injTerm` (S0.pres).

**Imports.** `CaseTyped.CoproductContexts`, for the statements; through it `CaseTyped.Coproducts`
(`CopairOf.sides`, `copairOf_perStarArrow`, `rayTyped_tagRay_iff`, `rayRef_of_tagged`,
`injTerm_inj`, `subst_injTerm`, `inTWith_injTerm_iff`, `arrowRel_injArrow`) and
`CaseTyped.TerminalObject` (`twoRayStar_apply`, `arrowShape_twoRayStar`, `twoRayStar_rayTyped`,
`equivC_toUnitArrow_of_member_at`). `CaseTyped.ContextualCongruenceProofs`, for #526's toolkit
(`starRelates_iff_of_typed`, `keyedJoin_of_selected`, `PointCover`, `sameHitting_of_pointCover`,
`contextEquiv_of_pointCover`, `StarHits`, `HitOnce`, `HitTwice`, `SameHitsAt`, `IsPatternWindow`,
`sameHitsAt_of_sameHitting`, `contextSoundnessHitting_holds`, `contextEquiv_iff_sameHitting`,
`exists_selected_perStar`). `CaseTyped.NegativeGuardProofs`, for the instances of a pattern
(`instanceSet_inlTerm_iff`, `instanceSet_inrTerm_iff`, `instanceSet_var_of_isValue`). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductContexts

/-! ## A typing is read through the sorts of the two atoms -/

section Typings

variable {κ κ' : Nat → Option (CaseSort genSignature.Base)} {a b a' b' : Nat}
  {F F' F'' : RawConstellation signature}

/-- **A star's relation reads the typing through the sorts of the two atoms** (support; ledger
S0.sequent): `StarRelates` mentions the typing in the arrows' location only, which is the same at
two typings that agree at the two atoms (`arrowLocation_congr`). No choice. -/
theorem starRelates_typing (ha : κ a = κ' a') (hb : κ b = κ' b') (k : Nat)
    (x z : Term signature) :
    StarRelates κ a b F k x z ↔ StarRelates κ' a' b' F k x z := by
  unfold StarRelates
  rw [arrowLocation_congr ha hb]

/-- **So does a per-star arrow** (support; ledger S0.sequent): its typing is at the arrows'
location, and its support and shape read no typing. No choice. -/
theorem perStarArrow_typing (ha : κ a = κ' a') (hb : κ b = κ' b') :
    PerStarArrow κ a b F ↔ PerStarArrow κ' a' b' F :=
  ⟨fun h => ⟨h.support, arrowLocation_congr ha hb ▸ h.typed, h.shape⟩,
    fun h => ⟨h.support, (arrowLocation_congr ha hb).symm ▸ h.typed, h.shape⟩⟩

/-- **So does covering** (support; ledger S0.sequent): `PointCover` compares stars' relations. No
choice. -/
theorem pointCover_typing (ha : κ a = κ' a') (hb : κ b = κ' b') :
    PointCover κ a b F F' ↔ PointCover κ' a' b' F F' := by
  unfold PointCover StarRelates
  rw [arrowLocation_congr ha hb]

/-- **So does the capped hitting function** (support; ledger S0.sequent): `SameHitting` reads the
typing through the two sorts, which type the windows, and through the stars' relations. This is
the transport of (b). No choice. -/
theorem sameHitting_typing (ha : κ a = κ' a') (hb : κ b = κ' b') :
    SameHitting κ a b F F' ↔ SameHitting κ' a' b' F F' := by
  unfold SameHitting WindowHit WindowHitTwice StarHitsWindow StarRelates
  rw [arrowLocation_congr ha hb, ha, hb]

end Typings

/-! ## The capped hitting function: an equivalence, and its windows -/

section Hitting

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' F'' : RawConstellation signature} {W W' : Term signature → Term signature → Prop}

/-- **The same capped hitting function, reflexively** (support; ledger S0.sequent). No choice. -/
theorem sameHitting_refl (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) : SameHitting κ a b F F :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩

/-- **The same capped hitting function, symmetrically** (support; ledger S0.sequent). No
choice. -/
theorem sameHitting_symm (h : SameHitting κ a b F F') : SameHitting κ a b F' F :=
  fun A B ha hb ΓP P ΓQ Q hP hQ =>
    ⟨(h A B ha hb ΓP P ΓQ Q hP hQ).1.symm, (h A B ha hb ΓP P ΓQ Q hP hQ).2.symm⟩

/-- **The same capped hitting function, transitively** (support; ledger S0.sequent). No
choice. -/
theorem sameHitting_trans (h : SameHitting κ a b F F') (h' : SameHitting κ a b F' F'') :
    SameHitting κ a b F F'' :=
  fun A B ha hb ΓP P ΓQ Q hP hQ =>
    ⟨(h A B ha hb ΓP P ΓQ Q hP hQ).1.trans (h' A B ha hb ΓP P ΓQ Q hP hQ).1,
      (h A B ha hb ΓP P ΓQ Q hP hQ).2.trans (h' A B ha hb ΓP P ΓQ Q hP hQ).2⟩

/-- **Covering is transitive** (support; ledger S0.sequent): a pair goes from star to star, and
two pairs of two distinct stars to two distinct stars. No choice. -/
theorem pointCover_trans (h : PointCover κ a b F F') (h' : PointCover κ a b F' F'') :
    PointCover κ a b F F'' :=
  ⟨fun k x z hr =>
      let ⟨k', hr'⟩ := h.1 k x z hr
      h'.1 k' x z hr',
    fun k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂ =>
      let ⟨j₁, j₂, hjj, g₁, g₂⟩ := h.2 k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂
      h'.2 j₁ j₂ x₁ z₁ x₂ z₂ hjj g₁ g₂⟩

/-- **The window of two typed patterns** (support; ledger S0.sequent): the product of their
instance sets, as a predicate on pairs, the form in which #526's counting step reads a window
(`StarHits`). `SameHitting`'s windows are these. -/
def rectWindow (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
    (Q : Term signature) : Term signature → Term signature → Prop :=
  fun x z => InstanceSet genSignature ΓP P x ∧ InstanceSet genSignature ΓQ Q z

/-- **A star hits the window of two patterns iff it has a pair inside their rectangle** (support;
ledger S0.sequent): `StarHitsWindow` is `StarHits` at `rectWindow`. No choice. -/
theorem starHitsWindow_iff_starHits {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature}
    {k : Nat} :
    StarHitsWindow κ a b F ΓP P ΓQ Q k ↔ StarHits κ a b F (rectWindow ΓP P ΓQ Q) k :=
  ⟨fun ⟨x, z, h₁, h₂, hr⟩ => ⟨x, z, ⟨h₁, h₂⟩, hr⟩, fun ⟨x, z, ⟨h₁, h₂⟩, hr⟩ => ⟨x, z, h₁, h₂, hr⟩⟩

/-- **`WindowHit` is `HitOnce` at the rectangle** (support; ledger S0.sequent). No choice. -/
theorem windowHit_iff_hitOnce {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature} :
    WindowHit κ a b F ΓP P ΓQ Q ↔ HitOnce κ a b F (rectWindow ΓP P ΓQ Q) :=
  ⟨fun ⟨k, hk⟩ => ⟨k, starHitsWindow_iff_starHits.mp hk⟩,
    fun ⟨k, hk⟩ => ⟨k, starHitsWindow_iff_starHits.mpr hk⟩⟩

/-- **`WindowHitTwice` is `HitTwice` at the rectangle** (support; ledger S0.sequent). No
choice. -/
theorem windowHitTwice_iff_hitTwice {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature} :
    WindowHitTwice κ a b F ΓP P ΓQ Q ↔ HitTwice κ a b F (rectWindow ΓP P ΓQ Q) :=
  ⟨fun ⟨k, k', hkk, hk, hk'⟩ =>
      ⟨k, k', hkk, starHitsWindow_iff_starHits.mp hk, starHitsWindow_iff_starHits.mp hk'⟩,
    fun ⟨k, k', hkk, hk, hk'⟩ =>
      ⟨k, k', hkk, starHitsWindow_iff_starHits.mpr hk, starHitsWindow_iff_starHits.mpr hk'⟩⟩

/-- **The same capped hitting function is hitting alike at every rectangle** (support; ledger
S0.sequent): `SameHitting`, read on `SameHitsAt`. No choice. -/
theorem sameHitsAt_rectWindow {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (hb : κ b = some B) (h : SameHitting κ a b F F') {ΓP ΓQ : SortCtx genSignature}
    {P Q : Term signature} (hP : InT genSignature ΓP A P) (hQ : InT genSignature ΓQ B Q) :
    SameHitsAt κ a b F F' (rectWindow ΓP P ΓQ Q) :=
  ⟨windowHit_iff_hitOnce.symm.trans ((h A B ha hb ΓP P ΓQ Q hP hQ).1.trans windowHit_iff_hitOnce),
    windowHitTwice_iff_hitTwice.symm.trans
      ((h A B ha hb ΓP P ΓQ Q hP hQ).2.trans windowHitTwice_iff_hitTwice)⟩

/-- **Hitting alike at every rectangle is the same capped hitting function** (support; ledger
S0.sequent): the converse of `sameHitsAt_rectWindow`. No choice. -/
theorem sameHitting_of_sameHitsAt_rectWindow
    (h : ∀ (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
      ∀ (ΓP : SortCtx genSignature) (P : Term signature) (ΓQ : SortCtx genSignature)
        (Q : Term signature), InT genSignature ΓP A P → InT genSignature ΓQ B Q →
          SameHitsAt κ a b F F' (rectWindow ΓP P ΓQ Q)) : SameHitting κ a b F F' :=
  fun A B ha hb ΓP P ΓQ Q hP hQ =>
    ⟨windowHit_iff_hitOnce.trans ((h A B ha hb ΓP P ΓQ Q hP hQ).1.trans windowHit_iff_hitOnce.symm),
      windowHitTwice_iff_hitTwice.trans
        ((h A B ha hb ΓP P ΓQ Q hP hQ).2.trans windowHitTwice_iff_hitTwice.symm)⟩

/-- **A star's hits read a window up to equivalence** (support; ledger S0.sequent). No choice. -/
theorem starHits_congr (h : ∀ x z, W x z ↔ W' x z) (k : Nat) :
    StarHits κ a b F W k ↔ StarHits κ a b F W' k :=
  ⟨fun ⟨x, z, hw, hr⟩ => ⟨x, z, (h x z).mp hw, hr⟩,
    fun ⟨x, z, hw, hr⟩ => ⟨x, z, (h x z).mpr hw, hr⟩⟩

end Hitting

/-! ## The stars of a copairing, by their relations

A copairing's stars are its operands' stars with their guards tagged (`CopairOf.sides`). Read on
the stars' relations (`StarRelates`), as #526 reads a selected composite (`KeyedJoin`): the star
tagged `inl`, or `inr`, from a star of an operand relates `inl u`, or `inr u`, to what that star
relates `u` to; the tags and source stars name the copairing's stars one to one; and every star
of an operand is the source of one. The two operands are read as one family `cond c₀ g f`, as
`CopairOf.sides` reads them. -/

section TaggedStars

variable {A B C : CaseSort genSignature.Base} {f g F : RawConstellation signature}

/-- **The instances of `inl(a)`, or of `inr(a)`** (support; ledger S0.pres): `inl`, or `inr`, of
the instances of `a`; `instanceSet_inlTerm_iff` and `instanceSet_inrTerm_iff`, for either side. No
choice. -/
theorem instanceSet_injTerm_iff {S : SortSignature} {Γ : SortCtx S} (c : Bool)
    {t w : Term signature} :
    InstanceSet S Γ (injTerm c t) w ↔ ∃ u, w = injTerm c u ∧ InstanceSet S Γ t u := by
  cases c
  · exact instanceSet_inlTerm_iff
  · exact instanceSet_inrTerm_iff

/-- **The relation of a tagged star** (support; ledger S0.sequent): where `F` holds the star `k`
of a per-star arrow `Φ` with its guard tagged, that star of `F` relates `x` to `z` exactly when
`x` is `inl u`, or `inr u`, and the star `k` of `Φ` relates `u` to `z`. Both stars are typed under
one sort context (`rayTyped_tagRay_iff`), under which each relation is read
(`starRelates_iff_of_typed`), and substitution goes under the tag (`subst_injTerm`). No choice. -/
theorem starRelates_tagged (c₀ : Bool) {Φ : RawConstellation signature}
    (hΦ : PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 Φ)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {n k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) (hFs : F n = some (s.mapRays (tagRay c₀ (rootSite 0))))
    (x z : Term signature) :
    StarRelates (arrowTyping (.sum B C) A) 0 1 F n x z ↔
      ∃ u, x = injTerm c₀ u ∧
        StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 Φ k u z := by
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨Γ, hΓ⟩ := hΦ.typed k s hs
  obtain ⟨p, π, hp⟩ := hΦ.shape.input k hk
  obtain ⟨q, t, hq⟩ := hΦ.shape.output k hk
  have hΓ' : ∀ j, RayTyped genSignature (arrowLocation (arrowTyping (.sum B C) A) 0 1) Γ
      ((s.mapRays (tagRay c₀ (rootSite 0))).2 j) := fun j =>
    (rayTyped_tagRay_iff c₀ (hΦ.arrowRay (rayRef_of_lt hs j.isLt))).mpr (hΓ j)
  have hp' : F.rayRef n p =
      some (LocalisedStellar.siteRay true (rootSite 0) (injTerm c₀ π)) := by
    rw [rayRef_of_tagged hs hFs, hp]
    exact congrArg some (tagRay_siteRay_true c₀ _ π)
  have hq' : F.rayRef n q = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
    rw [rayRef_of_tagged hs hFs, hq]
    rfl
  have hΦrel := starRelates_iff_of_typed (κ := arrowTyping (projSort c₀ B C) A) (a := 0) (b := 1)
    rfl rfl hΦ.shape hs hp hq hΓ
  rw [starRelates_iff_of_typed (κ := arrowTyping (.sum B C) A) (a := 0) (b := 1) rfl rfl hF hFs
    hp' hq' hΓ' x z]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨Term.subst σ π, subst_injTerm σ c₀ π, (hΦrel _ _).mpr ⟨σ, hσ, rfl, rfl⟩⟩
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨σ, hσ, rfl, rfl⟩ := (hΦrel _ _).mp hu
    exact ⟨σ, hσ, subst_injTerm σ c₀ π, rfl⟩

/-- **`F` is the tagged sum of `f` and `g`, by `src`** (support; ledger S0.sequent; the review of
#529, item 2: "CopairOf … is a bijection from actual occurrences to the disjoint sum of operand
occurrences, with literal tagged stars"): `src` gives each star of `F` its tag, `false` for `inl`
and `true` for `inr`, and its source star in `f` or in `g`, such that
- the source star occurs, and the star of `F` relates `x` to `z` exactly when `x` is `inl u`, or
  `inr u`, and its source star relates `u` to `z`;
- distinct stars of `F` have distinct tags or sources;
- every star of `f` and of `g` is the source of a star of `F`.

It reads the stars' relations only, as `KeyedJoin` does for a selected composite, at the fixed
typing. -/
def TaggedJoin (A B C : CaseSort genSignature.Base) (f g F : RawConstellation signature)
    (src : Nat → Bool × Nat) : Prop :=
  (∀ n c₀ k, Occurs F n → src n = (c₀, k) → Occurs (cond c₀ g f) k ∧ ∀ x z,
      StarRelates (arrowTyping (.sum B C) A) 0 1 F n x z ↔
        ∃ u, x = injTerm c₀ u ∧
          StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) k u z) ∧
    (∀ n n', Occurs F n → Occurs F n' → src n = src n' → n = n') ∧
    ∀ c₀ k, Occurs (cond c₀ g f) k → ∃ n, Occurs F n ∧ src n = (c₀, k)

/-- **A copairing of two per-star arrows is their tagged sum** (support; ledger S0.sequent): the
branches of `CopairOf.sides`, with the relation of each tagged star (`starRelates_tagged`). No
split condition, and no choice. -/
theorem taggedJoin_of_copairOf (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    ∃ src, TaggedJoin A B C f g F src := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  have hFp := copairOf_perStarArrow hf hg hF
  obtain ⟨src, hinj, hstar, hsurj⟩ := hF.sides
  have hsrc : ∀ {n : Nat} (hn : (F n).isSome = true),
      (if h : (F n).isSome = true then src ⟨n, h⟩ else (false, 0)) = src ⟨n, hn⟩ :=
    fun hn => dite_eq_left hn
  refine ⟨fun n => if h : (F n).isSome = true then src ⟨n, h⟩ else (false, 0),
    fun n c₀ k hn hnk => ?_, fun n n' hn hn' h => ?_, fun c₀ k hk => ?_⟩
  · obtain ⟨s, hs, hFs⟩ := hstar ⟨n, hn⟩ c₀ k ((hsrc hn).symm.trans hnk)
    refine ⟨?_, starRelates_tagged c₀ (hop c₀) hFp.shape hs hFs⟩
    unfold Occurs
    rw [hs]
    rfl
  · exact congrArg Subtype.val (hinj ⟨n, hn⟩ ⟨n', hn'⟩ ((hsrc hn).symm.trans (h.trans (hsrc hn'))))
  · obtain ⟨c, hc⟩ := hsurj c₀ k hk
    exact ⟨c.val, c.property, (hsrc c.property).trans hc⟩

end TaggedStars

/-! ## The counting step for a copairing, for any window

As #526's counting step transports a window along a star of a context, a window at `B + C` is
restricted to each summand. The stars of a copairing that have a pair inside a window are the
stars of `f` that have one inside its restriction to `inl`, together with the stars of `g` that
have one inside its restriction to `inr`. Typed patterns do not enter here. -/

section Counting

variable {A B C : CaseSort genSignature.Base} {f g F f' g' F' : RawConstellation signature}
  {src src' : Nat → Bool × Nat} {W : Term signature → Term signature → Prop}

/-- **A window at `B + C`, restricted to a summand** (support; ledger S0.sequent): `(u, z)` is
inside when `(inl u, z)`, or `(inr u, z)`, is inside `W`. -/
def summandWindow (c₀ : Bool) (W : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun u z => W (injTerm c₀ u) z

/-- **The counting step for a copairing, star by star** (support; ledger S0.sequent): a star of a
tagged sum has a pair inside `W` iff its source star has one inside `W` restricted to its summand.
For any window. No choice. -/
theorem starHits_taggedJoin (h : TaggedJoin A B C f g F src) {n : Nat} {c₀ : Bool} {k : Nat}
    (hn : Occurs F n) (hs : src n = (c₀, k)) (W : Term signature → Term signature → Prop) :
    StarHits (arrowTyping (.sum B C) A) 0 1 F W n ↔
      StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) (summandWindow c₀ W) k := by
  obtain ⟨-, hrel⟩ := h.1 n c₀ k hn hs
  constructor
  · rintro ⟨x, z, hW, hr⟩
    obtain ⟨u, rfl, hu⟩ := (hrel x z).mp hr
    exact ⟨u, z, hW, hu⟩
  · rintro ⟨u, z, hW, hu⟩
    exact ⟨injTerm c₀ u, z, hW, (hrel _ z).mpr ⟨u, rfl, hu⟩⟩

/-- **A star of an operand inside a restricted window is the source of a star of the copairing
inside the window** (support; ledger S0.sequent). No choice. -/
theorem exists_starHits_taggedJoin (h : TaggedJoin A B C f g F src) {c₀ : Bool} {k : Nat}
    (hk : StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) (summandWindow c₀ W) k) :
    ∃ n, Occurs F n ∧ src n = (c₀, k) ∧ StarHits (arrowTyping (.sum B C) A) 0 1 F W n := by
  obtain ⟨n, hn, hs⟩ := h.2.2 c₀ k hk.occurs
  exact ⟨n, hn, hs, (starHits_taggedJoin h hn hs W).mpr hk⟩

/-- **The counting step for a copairing: some star** (support; ledger S0.sequent): a tagged sum
has a star inside `W` iff one of its operands has a star inside `W` restricted to its summand. For
any window. No choice. -/
theorem hitOnce_taggedJoin (h : TaggedJoin A B C f g F src)
    (W : Term signature → Term signature → Prop) :
    HitOnce (arrowTyping (.sum B C) A) 0 1 F W ↔
      ∃ c₀, HitOnce (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) (summandWindow c₀ W) := by
  constructor
  · rintro ⟨n, hn⟩
    rcases hs : src n with ⟨c₀, k⟩
    exact ⟨c₀, k, (starHits_taggedJoin h hn.occurs hs W).mp hn⟩
  · rintro ⟨c₀, k, hk⟩
    obtain ⟨n, -, -, hn⟩ := exists_starHits_taggedJoin h hk
    exact ⟨n, hn⟩

/-- **The counting step for a copairing: two distinct stars** (support; ledger S0.sequent; the
brief of this step: "none, one, several of a disjoint union is determined by none, one, several of
each part"): a tagged sum has two distinct stars inside `W` iff one of its operands has two
distinct stars inside `W` restricted to its summand, or each operand has a star inside its
restriction. Distinct stars of the sum have distinct tags or sources, and conversely. For any
window. No choice. -/
theorem hitTwice_taggedJoin (h : TaggedJoin A B C f g F src)
    (W : Term signature → Term signature → Prop) :
    HitTwice (arrowTyping (.sum B C) A) 0 1 F W ↔
      (∃ c₀, HitTwice (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (summandWindow c₀ W)) ∨
      (HitOnce (arrowTyping B A) 0 1 f (summandWindow false W) ∧
        HitOnce (arrowTyping C A) 0 1 g (summandWindow true W)) := by
  constructor
  · rintro ⟨n, n', hnn, hn, hn'⟩
    rcases hs : src n with ⟨c₀, k⟩
    rcases hs' : src n' with ⟨c₀', k'⟩
    have h₁ := (starHits_taggedJoin h hn.occurs hs W).mp hn
    have h₂ := (starHits_taggedJoin h hn'.occurs hs' W).mp hn'
    have hkk : c₀ = c₀' → k ≠ k' := fun hc e =>
      hnn (h.2.1 n n' hn.occurs hn'.occurs (hs.trans ((Prod.ext hc e).trans hs'.symm)))
    cases c₀ <;> cases c₀'
    · exact .inl ⟨false, k, k', hkk rfl, h₁, h₂⟩
    · exact .inr ⟨⟨k, h₁⟩, ⟨k', h₂⟩⟩
    · exact .inr ⟨⟨k', h₂⟩, ⟨k, h₁⟩⟩
    · exact .inl ⟨true, k, k', hkk rfl, h₁, h₂⟩
  · rintro (⟨c₀, k, k', hkk, hk, hk'⟩ | ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩)
    · obtain ⟨n, -, e, hn⟩ := exists_starHits_taggedJoin h hk
      obtain ⟨n', -, e', hn'⟩ := exists_starHits_taggedJoin h hk'
      exact ⟨n, n', fun en => hkk (Prod.mk.inj (e.symm.trans ((congrArg src en).trans e'))).2,
        hn, hn'⟩
    · obtain ⟨n, -, e, hn⟩ := exists_starHits_taggedJoin h (c₀ := false) hk
      obtain ⟨n', -, e', hn'⟩ := exists_starHits_taggedJoin h (c₀ := true) hk'
      exact ⟨n, n', fun en => absurd
        (Prod.mk.inj (e.symm.trans ((congrArg src en).trans e'))).1 (by decide), hn, hn'⟩

/-- **Hitting alike passes through a copairing** (support; ledger S0.sequent): if the operands hit
alike the two restrictions of `W`, the tagged sums hit `W` alike. For any window: the counting
step, twice. No choice. -/
theorem sameHitsAt_taggedJoin (h : TaggedJoin A B C f g F src)
    (h' : TaggedJoin A B C f' g' F' src') (W : Term signature → Term signature → Prop)
    (hW : ∀ c₀, SameHitsAt (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) (cond c₀ g' f')
      (summandWindow c₀ W)) :
    SameHitsAt (arrowTyping (.sum B C) A) 0 1 F F' W := by
  constructor
  · rw [hitOnce_taggedJoin h, hitOnce_taggedJoin h']
    exact ⟨fun ⟨c, hc⟩ => ⟨c, (hW c).1.mp hc⟩, fun ⟨c, hc⟩ => ⟨c, (hW c).1.mpr hc⟩⟩
  · rw [hitTwice_taggedJoin h, hitTwice_taggedJoin h']
    constructor
    · rintro (⟨c, hc⟩ | ⟨hl, hr⟩)
      · exact .inl ⟨c, (hW c).2.mp hc⟩
      · exact .inr ⟨(hW false).1.mp hl, (hW true).1.mp hr⟩
    · rintro (⟨c, hc⟩ | ⟨hl, hr⟩)
      · exact .inl ⟨c, (hW c).2.mpr hc⟩
      · exact .inr ⟨(hW false).1.mpr hl, (hW true).1.mpr hr⟩

end Counting

/-! ## (a): the copairing respects and reflects the capped hitting function

Typed patterns enter here. A rectangle of typed patterns at `B + C`, restricted to a summand, is a
rectangle of typed patterns there, or empty, by the three forms of a pattern at a sum; and the
rectangle under `inl`, or `inr`, restricted to its summand is the rectangle underneath, and is
empty on the other summand. -/

section SameHitting

variable {A B C : CaseSort genSignature.Base} {f g F f' g' F' : RawConstellation signature}
  {src : Nat → Bool × Nat}

/-- **A rectangle of typed patterns at `B + C`, restricted to a summand, is a rectangle of typed
patterns** (support; ledger S0.pres; the brief of this step: "A typed pattern at B + C is a
variable, or inl of a pattern at B, or inr of a pattern at C"), where it has a pair of values
(`IsPatternWindow`): a variable restricts to the variable of the summand, the generic point;
`inl P₀` restricts to `P₀` on the first summand and to nothing on the second; and `inr P₀` the
other way. By cases on the pattern's derivation. No choice. -/
theorem isPatternWindow_summand (c₀ : Bool) {ΓP ΓQ : SortCtx genSignature}
    {P Q : Term signature} (hP : InT genSignature ΓP (.sum B C) P)
    (hQ : InT genSignature ΓQ A Q) :
    IsPatternWindow (projSort c₀ B C) A (summandWindow c₀ (rectWindow ΓP P ΓQ Q)) := by
  intro u₁ z₁ _ _ hw
  cases hP with
  | var hv =>
      refine ⟨genericCtx (projSort c₀ B C), .var 0, ΓQ, Q,
        inT_genericPoint (sortInhabited_gen _), hQ, fun u z hu _ => and_congr ⟨fun _ => ?_,
          fun _ => ?_⟩ Iff.rfl⟩
      · exact (instanceSet_genericPoint_iff (sortInhabited_gen _) u).mpr hu
      · exact instanceSet_var_of_isValue hv.1 ((inTWith_injTerm_iff c₀).mpr hu)
  | inl hb =>
      cases c₀ with
      | false =>
          refine ⟨ΓP, _, ΓQ, Q, hb, hQ, fun u z _ _ => and_congr ⟨fun h => ?_, fun h => ?_⟩
            Iff.rfl⟩
          · obtain ⟨w, hw', hi⟩ := instanceSet_inlTerm_iff.mp h
            rwa [← inlTerm_inj hw'] at hi
          · exact instanceSet_inlTerm_iff.mpr ⟨u, rfl, h⟩
      | true =>
          obtain ⟨w, hw', -⟩ := instanceSet_inlTerm_iff.mp hw.1
          exact absurd hw'.symm inlTerm_ne_inrTerm
  | inr hc =>
      cases c₀ with
      | false =>
          obtain ⟨w, hw', -⟩ := instanceSet_inrTerm_iff.mp hw.1
          exact absurd hw' inlTerm_ne_inrTerm
      | true =>
          refine ⟨ΓP, _, ΓQ, Q, hc, hQ, fun u z _ _ => and_congr ⟨fun h => ?_, fun h => ?_⟩
            Iff.rfl⟩
          · obtain ⟨w, hw', hi⟩ := instanceSet_inrTerm_iff.mp h
            rwa [← inrTerm_inj hw'] at hi
          · exact instanceSet_inrTerm_iff.mpr ⟨u, rfl, h⟩

/-- **The rectangle under a tag, restricted to a summand** (support; ledger S0.pres): the window of
`inl P₀`, or `inr P₀`, and `Q`, restricted to a summand, is the window of `P₀` and `Q` on its own
summand, and has no pair on the other. No choice. -/
theorem summandWindow_rectWindow_injTerm (c c₀ : Bool) {ΓP ΓQ : SortCtx genSignature}
    {P₀ Q : Term signature} (u z : Term signature) :
    summandWindow c₀ (rectWindow ΓP (injTerm c P₀) ΓQ Q) u z ↔
      c₀ = c ∧ rectWindow ΓP P₀ ΓQ Q u z := by
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨w, hw, hi⟩ := (instanceSet_injTerm_iff c).mp h
    obtain ⟨hc, rfl⟩ := injTerm_inj hw
    exact ⟨hc, hi, hz⟩
  · rintro ⟨rfl, h, hz⟩
    exact ⟨(instanceSet_injTerm_iff c₀).mpr ⟨u, rfl, h⟩, hz⟩

/-- **The stars of a copairing inside a window under a tag are its operand's stars inside the
window underneath** (support; ledger S0.sequent; the brief of this step: "at a window under inl
only the tagged stars of f hit, and they hit as f's stars do"): a tagged sum has a star, or two
distinct stars, inside the window of `inl P₀`, or `inr P₀`, and `Q` iff that operand has inside the
window of `P₀` and `Q`. The counting step (`hitOnce_taggedJoin`, `hitTwice_taggedJoin`), the other
operand's restriction being empty. No choice. -/
theorem hit_taggedJoin_injTerm (h : TaggedJoin A B C f g F src) (c : Bool)
    (ΓP : SortCtx genSignature) (P₀ : Term signature) (ΓQ : SortCtx genSignature)
    (Q : Term signature) :
    (HitOnce (arrowTyping (.sum B C) A) 0 1 F (rectWindow ΓP (injTerm c P₀) ΓQ Q) ↔
        HitOnce (arrowTyping (projSort c B C) A) 0 1 (cond c g f) (rectWindow ΓP P₀ ΓQ Q)) ∧
      (HitTwice (arrowTyping (.sum B C) A) 0 1 F (rectWindow ΓP (injTerm c P₀) ΓQ Q) ↔
        HitTwice (arrowTyping (projSort c B C) A) 0 1 (cond c g f) (rectWindow ΓP P₀ ΓQ Q)) := by
  have down : ∀ {c₀ : Bool} {k : Nat},
      StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (summandWindow c₀ (rectWindow ΓP (injTerm c P₀) ΓQ Q)) k →
      c₀ = c ∧ StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (rectWindow ΓP P₀ ΓQ Q) k := fun ⟨u, z, hw, hr⟩ =>
    let ⟨hc, hw'⟩ := (summandWindow_rectWindow_injTerm c _ u z).mp hw
    ⟨hc, u, z, hw', hr⟩
  have up : ∀ {k : Nat},
      StarHits (arrowTyping (projSort c B C) A) 0 1 (cond c g f) (rectWindow ΓP P₀ ΓQ Q) k →
      StarHits (arrowTyping (projSort c B C) A) 0 1 (cond c g f)
        (summandWindow c (rectWindow ΓP (injTerm c P₀) ΓQ Q)) k := fun ⟨u, z, hw, hr⟩ =>
    ⟨u, z, (summandWindow_rectWindow_injTerm c c u z).mpr ⟨rfl, hw⟩, hr⟩
  constructor
  · rw [hitOnce_taggedJoin h]
    constructor
    · rintro ⟨c₀, k, hk⟩
      obtain ⟨rfl, hk'⟩ := down hk
      exact ⟨k, hk'⟩
    · rintro ⟨k, hk⟩
      exact ⟨c, k, up hk⟩
  · rw [hitTwice_taggedJoin h]
    constructor
    · rintro (⟨c₀, k, k', hkk, hk, hk'⟩ | ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩)
      · obtain ⟨rfl, g₁⟩ := down hk
        exact ⟨k, k', hkk, g₁, (down hk').2⟩
      · exact absurd ((down (c₀ := false) hk).1.trans (down (c₀ := true) hk').1.symm) (by decide)
    · rintro ⟨k, k', hkk, hk, hk'⟩
      exact .inl ⟨c, k, k', hkk, up hk, up hk'⟩

/-- **(a), on the family of the two operands** (support; ledger S0.sequent): a copairing of `f`
and `g` and a copairing of `f'` and `g'` have the same capped hitting function iff, on each side,
the operands have.
- (⇐) The copairings hit a rectangle alike when the operands hit its two restrictions alike
  (`sameHitsAt_taggedJoin`), and those are rectangles of typed patterns
  (`isPatternWindow_summand`), where `SameHitting` applies (`sameHitsAt_of_sameHitting`).
- (⇒) The window of `P₀` and `Q` at a summand is read at the window of `inl P₀`, or `inr P₀`, and
  `Q` (`hit_taggedJoin_injTerm`).

No `HMGU`, no split condition, and no choice. -/
theorem sameHitting_copair_iff (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hf' : PerStarArrow (arrowTyping B A) 0 1 f') (hg : PerStarArrow (arrowTyping C A) 0 1 g)
    (hg' : PerStarArrow (arrowTyping C A) 0 1 g') (hF : CopairOf (rootSite 0) f g F)
    (hF' : CopairOf (rootSite 0) f' g' F') :
    SameHitting (arrowTyping (.sum B C) A) 0 1 F F' ↔
      ∀ c₀ : Bool, SameHitting (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (cond c₀ g' f') := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  have hop' : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g' f') :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, hT⟩ := taggedJoin_of_copairOf hf hg hF
  obtain ⟨src', hT'⟩ := taggedJoin_of_copairOf hf' hg' hF'
  constructor
  · intro h c₀
    refine sameHitting_of_sameHitsAt_rectWindow fun A' B' ha' hb' ΓP P₀ ΓQ Q hP₀ hQ => ?_
    obtain rfl : projSort c₀ B C = A' := Option.some.inj ha'
    obtain rfl : A = B' := Option.some.inj hb'
    have hS := sameHitsAt_rectWindow (κ := arrowTyping (.sum B C) A) (a := 0) (b := 1) rfl rfl h
      ((inTWith_injTerm_iff c₀).mpr hP₀) hQ
    obtain ⟨o, t⟩ := hit_taggedJoin_injTerm hT c₀ ΓP P₀ ΓQ Q
    obtain ⟨o', t'⟩ := hit_taggedJoin_injTerm hT' c₀ ΓP P₀ ΓQ Q
    exact ⟨o.symm.trans (hS.1.trans o'), t.symm.trans (hS.2.trans t')⟩
  · intro h
    refine sameHitting_of_sameHitsAt_rectWindow fun A' B' ha' hb' ΓP P ΓQ Q hP hQ => ?_
    obtain rfl : CaseSort.sum B C = A' := Option.some.inj ha'
    obtain rfl : A = B' := Option.some.inj hb'
    exact sameHitsAt_taggedJoin hT hT' _ fun c₀ =>
      sameHitsAt_of_sameHitting rfl rfl (hop c₀) (hop' c₀) (h c₀) (isPatternWindow_summand c₀ hP hQ)

/-- **(a), proved: the copairing respects and reflects the capped hitting function** (generated;
ledger G1.comp, given S0.* and S1.syntax; the statement `copairSameHitting`):
`sameHitting_copair_iff`, with the family of the two operands read at `inl` and at `inr`. No
`HMGU`, no split condition, and no choice. -/
theorem copairSameHitting_holds : copairSameHitting := by
  intro A B C f f' g g' F F' hf hf' hg hg' hF hF'
  rw [sameHitting_copair_iff hf hf' hg hg' hF hF']
  exact ⟨fun h => ⟨h false, h true⟩, fun ⟨h₁, h₂⟩ c₀ => by cases c₀ <;> assumption⟩

end SameHitting

/-! ## (b): the copairing respects context equivalence, at a typing for each arrow

The three arrows have typings of their own. They are linked through `SameHitting` and
`PerStarArrow`, which read a typing through the sorts of the two atoms (`sameHitting_typing`,
`perStarArrow_typing`): the hypotheses are carried to the fixed typing, where #529's copairing
lives, (a) is read there, and its conclusion is carried to the copairing's typing. -/

section ContextEquiv

variable {κf κg κF : Nat → Option (CaseSort genSignature.Base)} {af bf ag bg aF bF : Nat}
  {A B C : CaseSort genSignature.Base} {f f' g g' F F' : RawConstellation signature}

/-- **A copairing of two per-star arrows is a per-star arrow, at every typing** (support; ledger
S0.sequent): `copairOf_perStarArrow`, carried from the operands' typings to the fixed typing and
from there to the copairing's (`perStarArrow_typing`). No choice. -/
theorem copairOf_perStarArrow_typing (hfa : κf af = some B) (hfb : κf bf = some A)
    (hga : κg ag = some C) (hgb : κg bg = some A) (hFa : κF aF = some (.sum B C))
    (hFb : κF bF = some A) (hf : PerStarArrow κf af bf f) (hg : PerStarArrow κg ag bg g)
    (hF : CopairOf (rootSite 0) f g F) : PerStarArrow κF aF bF F :=
  (perStarArrow_typing (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) hFa hFb).mpr
    (copairOf_perStarArrow
      ((perStarArrow_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mp hf)
      ((perStarArrow_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mp hg) hF)

/-- **(a), at a typing for each arrow** (generated; ledger G1.comp, given S0.* and S1.syntax): for
per-star arrows `f, f' : B → A` at `κf`, `g, g' : C → A` at `κg`, and copairings `F` and `F'` read
at `κF`, `SameHitting F F'` iff `SameHitting f f'` and `SameHitting g g'`.
`copairSameHitting_holds`, with the three typings carried to the fixed one (`sameHitting_typing`,
`perStarArrow_typing`). No `HMGU` and no choice. -/
theorem sameHitting_copair_typing (hfa : κf af = some B) (hfb : κf bf = some A)
    (hga : κg ag = some C) (hgb : κg bg = some A) (hFa : κF aF = some (.sum B C))
    (hFb : κF bF = some A) (hf : PerStarArrow κf af bf f) (hf' : PerStarArrow κf af bf f')
    (hg : PerStarArrow κg ag bg g) (hg' : PerStarArrow κg ag bg g')
    (hF : CopairOf (rootSite 0) f g F) (hF' : CopairOf (rootSite 0) f' g' F') :
    SameHitting κF aF bF F F' ↔ SameHitting κf af bf f f' ∧ SameHitting κg ag bg g g' := by
  have ef : ∀ {Φ : RawConstellation signature}, PerStarArrow κf af bf Φ →
      PerStarArrow (arrowTyping B A) 0 1 Φ := fun h => (perStarArrow_typing hfa hfb).mp h
  have eg : ∀ {Φ : RawConstellation signature}, PerStarArrow κg ag bg Φ →
      PerStarArrow (arrowTyping C A) 0 1 Φ := fun h => (perStarArrow_typing hga hgb).mp h
  rw [sameHitting_typing (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) hFa hFb,
    sameHitting_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb,
    sameHitting_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb]
  exact copairSameHitting_holds A B C f f' g g' F F' (ef hf) (ef hf') (eg hg) (eg hg') hF hF'

/-- **(b), proved: the copairing respects context equivalence in each argument** (generated;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `copairContextEquiv`).
- The copairings are per-star arrows at their typing (`copairOf_perStarArrow_typing`).
- From the operands' hitting functions: (a) at the three typings (`sameHitting_copair_typing`),
  then #526's T6 (`contextSoundnessHitting_holds`), with neither `HMGU` nor an atom of sort `1`.
- From the operands' context equivalence: #526's iff (`contextEquiv_iff_sameHitting`), read from
  `ContextEquiv` to `SameHitting` at each operand's typing, where `HMGU` and its atom of sort `1`
  enter; then the clause above. -/
theorem copairContextEquiv_holds : copairContextEquiv := by
  intro κf κg κF af bf ag bg aF bF A B C hfa hfb hga hgb hFa hFb f f' g g' F F' hf hf' hg hg'
    hF hF'
  have hFp := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf hg hF
  have hFp' := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf' hg' hF'
  have sound : SameHitting κf af bf f f' → SameHitting κg ag bg g g' →
      ContextEquiv κF aF bF F F' := fun hSf hSg =>
    contextSoundnessHitting_holds κF aF bF (.sum B C) A hFa hFb F F' hFp hFp'
      ((sameHitting_copair_typing hfa hfb hga hgb hFa hFb hf hf' hg hg' hF hF').mpr ⟨hSf, hSg⟩)
  exact ⟨⟨hFp, hFp'⟩, sound, fun hMGU uf ug huf hug hCf hCg =>
    sound ((contextEquiv_iff_sameHitting hMGU huf hfa hfb hf hf').mp hCf)
      ((contextEquiv_iff_sameHitting hMGU hug hga hgb hg hg').mp hCg)⟩

/-- **(b), conversely, proved: the copairing reflects context equivalence** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `copairContextEquivReflects`):
#526's iff, read from `ContextEquiv` to `SameHitting` at the copairing's typing, where `HMGU` and
the atom of sort `1` enter; (a)'s "only if" at the three typings (`sameHitting_copair_typing`); and
T6 at each operand's typing (`contextSoundnessHitting_holds`). -/
theorem copairContextEquivReflects_holds : copairContextEquivReflects := by
  intro κf κg κF af bf ag bg aF bF A B C hfa hfb hga hgb hFa hFb f f' g g' F F' hf hf' hg hg'
    hF hF' hMGU uF huF hC
  have hFp := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf hg hF
  have hFp' := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf' hg' hF'
  obtain ⟨hSf, hSg⟩ := (sameHitting_copair_typing hfa hfb hga hgb hFa hFb hf hf' hg hg' hF hF').mp
    ((contextEquiv_iff_sameHitting hMGU huF hFa hFb hFp hFp').mp hC)
  exact ⟨contextSoundnessHitting_holds κf af bf B A hfa hfb f f' hf hf' hSf,
    contextSoundnessHitting_holds κg ag bg C A hga hgb g g' hg hg' hSg⟩

end ContextEquiv

/-! ## (c): β, for the capped hitting function

A selected composite of an injection then a copairing is a join keyed by pairs of stars whose
relations meet (`keyedJoin_of_selected`), and the copairing is a tagged sum (`TaggedJoin`). The
injection's one star meets the stars tagged with its own side, and no other: so the composite's
stars are the operand's, one for one, with the same relations, and the two cover each other. -/

section Beta

variable {A B C : CaseSort genSignature.Base} {f g F E : RawConstellation signature}

/-- **The relation of the injection's star** (support; ledger S0.sequent): `ι₁`, or `ι₂`, has one
star, at `0`, which relates each closed value `x` of the summand to `inl x`, or `inr x`, and
nothing else: `arrowRel_injArrow`, read on the star. No choice. -/
theorem starRelates_injArrow (c : Bool) {j : Nat} (x y : Term signature) :
    StarRelates (arrowTyping (projSort c B C) (.sum B C)) 0 1 (injArrow c) j x y ↔
      j = 0 ∧ IsValue genSignature (projSort c B C) x ∧ y = injTerm c x := by
  have hsh : ArrowShape (rootSite 0) (rootSite 1) (injArrow c) := arrowShape_twoRayStar
  constructor
  · intro h
    exact ⟨twoRayStar_isSome h.occurs,
      (arrowRel_injArrow c x y).mp ((arrowRel_iff_exists_starRelates hsh).mpr ⟨j, h⟩)⟩
  · rintro ⟨rfl, hx, rfl⟩
    obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates hsh).mp
      ((arrowRel_injArrow (B := B) (C := C) c x _).mpr ⟨hx, rfl⟩)
    obtain rfl : k = 0 := twoRayStar_isSome hk.occurs
    exact hk

/-- **A one-star arrow `[+i(s), −o(t)]` of typed patterns is a per-star arrow** (support; ledger
S0.sequent): with its guard in `T_A` and its output in `T_B` under one sort context
(`twoRayStar_rayTyped`, `arrowShape_twoRayStar`). `caseArrow_twoRayStar` gives more under more
hypotheses, through IC6; this needs no choice. `perStarArrow_oneStarArrow` is the same for #526's
`oneStarArrow`, a ground split of one guard. -/
theorem perStarArrow_twoRayStar {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {A B : CaseSort genSignature.Base} {s t : Term signature} (ha : κ a = some A)
    (hb : κ b = some B) {Γ : SortCtx genSignature} (hs : InT genSignature Γ A s)
    (ht : InT genSignature Γ B t) :
    PerStarArrow κ a b (twoRayStar (rootSite 0) s (rootSite 1) t) where
  support := ⟨1, fun k hk => by rw [twoRayStar_isSome hk]; decide⟩
  typed k st hst := by
    obtain ⟨rfl, rfl⟩ := twoRayStar_apply hst
    exact ⟨Γ, twoRayStar_rayTyped ha hb hs ht⟩
  shape := arrowShape_twoRayStar

/-- **The typing of a cut** (support; ledger S0.sequent): three atoms, `0`, `1` and `2`, of the
sorts `X`, `Y` and `Z`, and no other atom typed; the typing at which `CaseTyped.ArrowCategory`
and `CaseTyped.Coproducts` read a composite of an arrow `X → Y` then an arrow `Y → Z`, cut at the
atom `1`. -/
def cutTyping (X Y Z : CaseSort genSignature.Base) : Nat → Option (CaseSort genSignature.Base) :=
  fun n => [X, Y, Z][n]?

/-- **An injection and a copairing, at one typing of the cut** (support; ledger S0.sequent): at the
typing `[B, B + C, A]`, or `[C, B + C, A]`, of three atoms, the injection is a per-star arrow from
the atom `0` to the atom `1`, and a copairing of two per-star arrows one from `1` to `2`
(`perStarArrow_twoRayStar`; `copairOf_perStarArrow`, carried by `perStarArrow_typing`). So #526's
composition lemmas apply to them, cut at the atom `1`. No choice. -/
theorem perStarArrow_injArrow_copair (c₀ : Bool) (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    PerStarArrow (cutTyping (projSort c₀ B C) (.sum B C) A) 0 1 (injArrow c₀) ∧
      PerStarArrow (cutTyping (projSort c₀ B C) (.sum B C) A) 1 2 F :=
  ⟨perStarArrow_twoRayStar (A := projSort c₀ B C) (B := .sum B C) rfl rfl
      (inT_genericPoint (sortInhabited_gen _))
      ((inTWith_injTerm_iff c₀).mpr (inT_genericPoint (sortInhabited_gen _))),
    (perStarArrow_typing (κ := cutTyping (projSort c₀ B C) (.sum B C) A) (a := 1) (b := 2)
      (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) rfl rfl).mpr
      (copairOf_perStarArrow hf hg hF)⟩

/-- **β, star for star: a selected composite of an injection then a copairing and the operand
cover each other** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of
this step, (c): "the composite's stars are keyed by the pairs of stars whose relations meet. The
injection's star meets each tagged star of f and no tagged star of g"): for per-star arrows
`f : B → A` and `g : C → A`, a copairing `F` of them, and a selected composite `E` of `ι₁`, or
`ι₂`, then `F`: `E` is a per-star arrow from the summand to `A`, and `E` and the operand cover each
other (`PointCover`).
- Each star of `E` is keyed by the injection's star and a star of `F`
  (`keyedJoin_of_selected`), which is tagged with the injection's side, since the injection
  relates `x` to `inl x`, or `inr x`, only (`starRelates_injArrow`); it relates what its source
  star in the operand relates (`TaggedJoin`).
- Distinct stars of `E` have distinct keys, so distinct stars of `F`, so distinct source stars.
- Every star of the operand relates some pair, and so keys a star of `E`.

So the correspondence is one to one, with the same relations: more than the same capped hitting
function. For every selected execution; no `HMGU`. -/
theorem pointCover_copairBeta (c₀ : Bool) (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (hE : SelectedCompositeExecution 1 (injArrow c₀) F E) :
    PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 E ∧
      PointCover (arrowTyping (projSort c₀ B C) A) 0 1 E (cond c₀ g f) ∧
      PointCover (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) E := by
  have hop : ∀ c : Bool, PerStarArrow (arrowTyping (projSort c B C) A) 0 1 (cond c g f) :=
    fun c => by cases c <;> assumption
  obtain ⟨src, hrelT, hinjT, hsurjT⟩ := taggedJoin_of_copairOf hf hg hF
  obtain ⟨hι, hFκ⟩ := perStarArrow_injArrow_copair c₀ hf hg hF
  obtain ⟨hEκ, key, hrel, hinj, honto⟩ :=
    keyedJoin_of_selected (A := projSort c₀ B C) (B := .sum B C) (C := A) rfl rfl rfl hι hFκ hE
  -- the three relations, read at the fixed typings
  have rι : ∀ {j : Nat} {x y : Term signature},
      StarRelates (cutTyping (projSort c₀ B C) (.sum B C) A) 0 1 (injArrow c₀) j x y ↔
        j = 0 ∧ IsValue genSignature (projSort c₀ B C) x ∧ y = injTerm c₀ x := fun {j x y} =>
    (starRelates_typing (κ := cutTyping (projSort c₀ B C) (.sum B C) A) (a := 0) (b := 1)
      (κ' := arrowTyping (projSort c₀ B C) (.sum B C)) (a' := 0) (b' := 1) rfl rfl j x y).trans
      (starRelates_injArrow c₀ x y)
  have rF : ∀ {n : Nat} {x z : Term signature},
      StarRelates (cutTyping (projSort c₀ B C) (.sum B C) A) 1 2 F n x z ↔
        StarRelates (arrowTyping (.sum B C) A) 0 1 F n x z := fun {n x z} =>
    starRelates_typing rfl rfl n x z
  have rE : ∀ {o : Nat} {x z : Term signature},
      StarRelates (cutTyping (projSort c₀ B C) (.sum B C) A) 0 2 E o x z ↔
        StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 E o x z := fun {o x z} =>
    starRelates_typing rfl rfl o x z
  -- every star of the composite is keyed by the injection's star and a star of `F` on its side
  have hkey : ∀ o, Occurs E o →
      ∃ k, (key o).1 = 0 ∧ Occurs F (key o).2 ∧ src (key o).2 = (c₀, k) := by
    intro o ho
    obtain ⟨x₀, z₀, hr⟩ := exists_starRelates_of_occurs hEκ ho
    obtain ⟨y, hxy, hyz⟩ := (hrel o ho x₀ z₀).mp hr
    obtain ⟨h0, -, rfl⟩ := rι.mp hxy
    rcases hs : src (key o).2 with ⟨c₁, k⟩
    obtain ⟨u, hu, -⟩ := ((hrelT _ c₁ k hyz.occurs hs).2 _ z₀).mp (rF.mp hyz)
    obtain ⟨rfl, -⟩ := injTerm_inj hu
    exact ⟨k, h0, hyz.occurs, rfl⟩
  -- and relates what its source star relates
  have hstar : ∀ o k, Occurs E o → src (key o).2 = (c₀, k) → ∀ x z,
      StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 E o x z ↔
        StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) k x z := by
    intro o k ho hs x z
    obtain ⟨-, h0, hj, -⟩ := hkey o ho
    obtain ⟨-, hiff⟩ := hrelT _ c₀ k hj hs
    constructor
    · intro h
      obtain ⟨y, hxy, hyz⟩ := (hrel o ho x z).mp (rE.mpr h)
      obtain ⟨-, -, rfl⟩ := rι.mp hxy
      obtain ⟨u, hu, hr⟩ := (hiff _ z).mp (rF.mp hyz)
      rwa [← (injTerm_inj hu).2] at hr
    · intro h
      have hx := (h.isValue (A := projSort c₀ B C) (B := A) rfl rfl (hop c₀).shape).1
      refine rE.mp ((hrel o ho x z).mpr ⟨injTerm c₀ x, ?_, rF.mpr ((hiff _ z).mpr ⟨x, rfl, h⟩)⟩)
      rw [h0]
      exact rι.mpr ⟨rfl, hx, rfl⟩
  -- every pair of a star of the operand is a pair of a star of the composite, keyed by it
  have hlift : ∀ k x z, StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) k x z →
      ∃ o n, key o = (0, n) ∧ src n = (c₀, k) ∧
        StarRelates (arrowTyping (projSort c₀ B C) A) 0 1 E o x z := by
    intro k x z h
    obtain ⟨n, hn, hs⟩ := hsurjT c₀ k h.occurs
    have hx := (h.isValue (A := projSort c₀ B C) (B := A) rfl rfl (hop c₀).shape).1
    obtain ⟨o, ho, hko⟩ := honto 0 n x (injTerm c₀ x) z (rι.mpr ⟨rfl, hx, rfl⟩)
      (rF.mpr (((hrelT n c₀ k hn hs).2 _ z).mpr ⟨x, rfl, h⟩))
    refine ⟨o, n, hko, hs, (hstar o k ho ?_ x z).mpr h⟩
    rw [hko]
    exact hs
  refine ⟨(perStarArrow_typing (κ := cutTyping (projSort c₀ B C) (.sum B C) A) (a := 0) (b := 2)
    (κ' := arrowTyping (projSort c₀ B C) A) (a' := 0) (b' := 1) rfl rfl).mp hEκ,
    ⟨fun o x z h => ?_, fun o₁ o₂ x₁ z₁ x₂ z₂ hoo h₁ h₂ => ?_⟩,
    ⟨fun k x z h => ?_, fun k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂ => ?_⟩⟩
  · obtain ⟨k, -, -, hs⟩ := hkey o h.occurs
    exact ⟨k, (hstar o k h.occurs hs x z).mp h⟩
  · obtain ⟨k₁, e₁, j₁, s₁⟩ := hkey o₁ h₁.occurs
    obtain ⟨k₂, e₂, j₂, s₂⟩ := hkey o₂ h₂.occurs
    refine ⟨k₁, k₂, fun e => hoo ?_, (hstar o₁ k₁ h₁.occurs s₁ x₁ z₁).mp h₁,
      (hstar o₂ k₂ h₂.occurs s₂ x₂ z₂).mp h₂⟩
    have hj : (key o₁).2 = (key o₂).2 :=
      hinjT _ _ j₁ j₂ (s₁.trans ((congrArg (Prod.mk c₀) e).trans s₂.symm))
    exact hinj o₁ o₂ h₁.occurs h₂.occurs (Prod.ext (e₁.trans e₂.symm) hj)
  · obtain ⟨o, -, -, -, ho⟩ := hlift k x z h
    exact ⟨o, ho⟩
  · obtain ⟨o₁, n₁, e₁, s₁, r₁⟩ := hlift k₁ x₁ z₁ h₁
    obtain ⟨o₂, n₂, e₂, s₂, r₂⟩ := hlift k₂ x₂ z₂ h₂
    refine ⟨o₁, o₂, fun e => hkk ?_, r₁, r₂⟩
    have hn : n₁ = n₂ := (Prod.mk.inj (e₁.symm.trans ((congrArg key e).trans e₂))).2
    exact (Prod.mk.inj (s₁.symm.trans ((congrArg src hn).trans s₂))).2

/-- **(c), proved: β holds for the capped hitting function** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the statement `copairBetaHitting`): a selected composite of an
injection then a copairing and the operand cover each other (`pointCover_copairBeta`), so they
have the same capped hitting function (`sameHitting_of_pointCover`). For every selected execution;
no `HMGU`. -/
theorem copairBetaHitting_holds : copairBetaHitting := by
  intro A B C f g F hf hg hF
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta false hf hg hF hE
    exact ⟨hEp, sameHitting_of_pointCover c₁ c₂⟩
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta true hf hg hF hE
    exact ⟨hEp, sameHitting_of_pointCover c₁ c₂⟩

/-- **(c), read through covering, proved: β holds for context equivalence** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the statement `copairBetaContext`): the composite and
the operand cover each other (`pointCover_copairBeta`), at the operand's typing
(`pointCover_typing`), so they are context-equivalent (`contextEquiv_of_pointCover`), with no
`HMGU` and no atom of sort `1`. Through covering rather than T6: both give `ContextEquiv` from
what (c) proves. -/
theorem copairBetaContext_holds : copairBetaContext := by
  intro κf κg af bf ag bg A B C hfa hfb hga hgb f g F hf hg hF
  have hf0 := (perStarArrow_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mp hf
  have hg0 := (perStarArrow_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mp hg
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta false hf0 hg0 hF hE
    exact contextEquiv_of_pointCover hfa hfb
      ((perStarArrow_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr hEp) hf
      ((pointCover_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr c₁)
      ((pointCover_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr c₂)
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta true hf0 hg0 hF hE
    exact contextEquiv_of_pointCover hga hgb
      ((perStarArrow_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr hEp) hg
      ((pointCover_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr c₁)
      ((pointCover_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr c₂)

/-- **β's composites exist, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the statement `copairBetaExists`): at the typing of the cut, the injection and the
copairing are per-star arrows (`perStarArrow_injArrow_copair`), which have a selected composite
under `HMGU`, with or without stars (`exists_selected_perStar`). -/
theorem copairBetaExists_holds : copairBetaExists := by
  intro hMGU A B C f g F hf hg hF
  have ex : ∀ c₀ : Bool, ∃ E, SelectedCompositeExecution 1 (injArrow c₀) F E := fun c₀ =>
    exists_selected_perStar hMGU (A := projSort c₀ B C) (B := .sum B C) (C := A) rfl rfl rfl
      (perStarArrow_injArrow_copair c₀ hf hg hF).1 (perStarArrow_injArrow_copair c₀ hf hg hF).2
  exact ⟨ex false, ex true⟩

end Beta

/-! ## Unit uniqueness at every member -/

/-- **Unit uniqueness at every member, proved** (generated; ledger G1.comp, given S0.* and
S1.syntax; the statement `unitUniquenessMembers`): `CaseTyped.TerminalObject`'s
`equivC_toUnitArrow_of_member_at`, which rests on D1-a, IC6 and D1-b. About `≃_c` only. -/
theorem unitUniquenessMembers_holds : unitUniquenessMembers :=
  fun _ _ _ _ ha hu _ hf => equivC_toUnitArrow_of_member_at ha hu hf

end CoproductContexts

end TranscendentalSyntax.MLL.CaseTyped
