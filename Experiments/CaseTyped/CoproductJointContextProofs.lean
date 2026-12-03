import Experiments.CaseTyped.CoproductJointContexts
import Experiments.CaseTyped.PairingContextReadingProofs

/-!
# R_c⁺: the copairing against the capped hitting function on joint patterns, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.CoproductJointContexts`, after the review of #537 (review 6169025961), item 9: where
#534's copairing stands under #537's invariant for contexts with pairing. It proves all eight.
None was found false, and no statement of that module, of #534 or of #537 is changed here. Every
declaration is in the namespace `CoproductJointContexts`.

**What it proves.**
- *The interpolation lemma* (`summandInterpolation_holds`, `summandWindowClosure_holds`, from
  `isTwoPointPatternWindow_summand_jointWindow`, `isTwoPointPatternWindow_summandWindow` and
  `antiUnify_tagged`): the window of a typed joint pattern of `(B + C) × A`, restricted to the
  inputs under one tag, has the two-point property; so #537's window class is closed under
  #534's restriction to a summand. **The two-point property is the one proved, not "one
  pattern's window".** Two pairs of the restriction, tagged, are two instances of the pattern;
  their anti-unifier at `(B + C) × A` is a pair whose first component is under that tag, both
  being under it; its instances are instances of the pattern, by T1's minimality; so the pair of
  the two components' anti-unifiers at the summand is a typed pattern through the two pairs whose
  window is inside the restriction. The brief's hand argument, that the restriction is one typed
  pattern's window by substituting the tagged variable, is not formalised: it needs a
  substitution under the sort context, and the counting does not need it. By hand, not in
  Lean: it can hold only where the restriction has a pair, the restriction of
  `pair(inl P₀, Q)` to `inr` being empty, and no typed pattern at generated types having an
  empty window.
- *A window under one tag* (`taggedWindow`, `summandWindow_taggedWindow`,
  `hit_taggedJoin_taggedWindow`, `jointWindow_injTerm`): the stars of a copairing inside a
  window that holds inputs under one tag only are that operand's stars inside the window
  underneath, for any window; and the window of `pair(inl P₀, Q)` is the window of `pair(P₀, Q)`
  under `inl`. #534's `hit_taggedJoin_injTerm` is the case of a rectangle.
- *(a′)* (`copairSameJointHitting_holds`, from `sameJointHitting_copair_iff`): #534's counting
  step for a copairing (`CoproductContexts.sameHitsAt_taggedJoin`), which is for any window, at
  the windows of joint patterns; the interpolation lemma stands where #534's
  `isPatternWindow_summand` stands for rectangles. No `HMGU`, no split condition and no
  `Classical.choice`.
- *(b′)* (`copairPairingContextEquiv_holds`, `copairPairingContextEquivReflects_holds`, with
  `sameJointHitting_typing` and `sameJointHitting_copair_typing`): (a′) at a typing for each
  arrow, #537's soundness for the conclusion, and the completeness with no atom of sort `1`
  (`pairingContextCompletenessClosedEndpoints_holds`) where a hypothesis is an equivalence in
  every context.
- *(c′)* (`copairBetaJointHitting_holds`, `copairBetaPairingContext_holds`): #534's
  `pointCover_copairBeta` gives that the composite and the operand cover each other, and #537's
  (J7) that two arrows that cover each other have the invariant; then soundness.
- *The restrictions of a copairing of restrictions* (`copairRestrictionsPairingContext_holds`):
  a composite of an injection then `h` and the restriction on that side are two composites of
  one arrow in one context, which have the invariant by #537's (J3); a composite of the
  injection then the copairing `F` of the restrictions has the restriction's, by (c′); the
  invariant is transitive, and gives the equivalence by soundness. So `h` and `F` are not told
  apart through the injections, up to `PairingContextEquiv`.

**Where `HMGU` and the atoms enter.** `HMGU` and an atom of a product sort enter the third
clause of (b′) and its converse only, through `pairingContextCompletenessClosedEndpoints_holds`.
The interpolation lemma, its closure, (a′), the first two clauses of (b′) and (c′) with its
companion take neither. No atom of sort `1` is used.

**Source contract.** The statements are `CaseTyped.CoproductJointContexts`', from the review of
#537 (review 6169025961), item 9 ("tagged restrictions of joint patterns need a typed
interpolation/closure lemma, then the existing arbitrary-window tagged counting should apply"),
and the brief of this step (porter C3, wave 6 of #58's C3 programme), item 4; its source contract
is theirs. The library facts used are #534's, in `CaseTyped.CoproductContextProofs`:
`taggedJoin_of_copairOf` (l. 335), `hitOnce_taggedJoin` (l. 402), `hitTwice_taggedJoin` (l. 420),
`sameHitsAt_taggedJoin` (l. 453), `copairOf_perStarArrow_typing` (l. 648), `perStarArrow_typing`
(l. 155) and `pointCover_copairBeta` (l. 798); #537's, in `CaseTyped.PairingContextProofs`:
`sameHitsAt_of_sameJointHitting` (l. 494), `exists_pair_of_jointPattern` (l. 343),
`jointHittingOfPointCover_holds` (l. 409) and `pairingContextSoundness_holds` (l. 1782); #526's
T1, in `CaseTyped.ContextualCongruenceProofs`: `isAntiUnifier_antiUnify` (l. 563),
`antiUnify_pair`, `antiUnify_inl` and `antiUnify_inr`; and
`pairingContextCompletenessClosedEndpoints_holds`, of `CaseTyped.PairingContextReadingProofs`.

**What is not claimed.**
- Anything beyond the statements proved: no coproduct, universal property or category up to
  `PairingContextEquiv`. (b′) and (c′) are two laws of the supplied construction.
- That η or the uniqueness of the mediating arrow holds up to `PairingContextEquiv`. η fails up
  to `ContextEquiv` at #534's fixture, under `HMGU`, and `PairingContextEquiv` lies inside
  `ContextEquiv` (#537's `pairingContextGreatest_holds`, clause 3), so η fails up to it. For the
  mediating arrow's uniqueness the inclusion is not enough: its failure asks for two arrows
  whose composites with each injection are equivalent, which is more to ask of the finer
  relation. That half is proved here, for any arrow (`copairRestrictionsPairingContext_holds`);
  with #534's fixture, where the arrow and the copairing of its restrictions are not
  context-equivalent, the failure follows, by hand, not in Lean. The two failures are not
  theorems here: #534's fixture is proved in `CaseTyped.CoproductContextCalibration`, and no
  proof module imports a calibration module.
- That the restricted window of a joint pattern is one typed pattern's window.
- Anything about the case-defined arrows, the terminal object, products and coproducts
  together, a context with more than one hole, an identity type, univalence, or anything at N.

**Choices made here.**
- *The two operands are read as one family* `cond c₀ g f`, indexed by the side, as #534 reads
  them, so that each lemma is proved once.
- *The interpolation lemma is proved through T1 as it stands*, for two values: the anti-unifier
  of the two tagged pairs, under the context that `isAntiUnifier_antiUnify` gives, with its own
  minimality. No lemma on substitution under a sort context is added.
- *(a′)'s "only if" goes through a window under a tag*, stated for any window at the summand.
- *The typings of (b′)* are carried as #534's are: the hypotheses to the fixed typing, where the
  copairing lives, and the conclusion to the copairing's typing.
- *(c′) goes through covering*, as #534's (c) does: it gives the invariant at once.

**Choice.** Five of the eighteen public declarations use `Classical.choice`:
`copairPairingContextEquiv_holds`, `copairPairingContextEquivReflects_holds`,
`copairBetaJointHitting_holds`, `copairBetaPairingContext_holds` and
`copairRestrictionsPairingContext_holds`, through
`SelectedCompositeExecution` and `PairingContextEquiv`, whose definitions depend on it, and
through the theorems they apply. The other thirteen use `propext` and `Quot.sound` at most, or no
axiom: the interpolation lemma and its closure, the windows under a tag, the transport of
typings, and (a′) itself, `copairSameJointHitting_holds`, with `sameJointHitting_copair_iff` and
`sameJointHitting_copair_typing`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the eight
`_holds` theorems, with their statements' items and given ids; `sameJointHitting_copair_typing`
(G1.comp, given S0.* and S1.syntax). Support, proved: `antiUnify_tagged`,
`isTwoPointPatternWindow_summand_jointWindow`, `isTwoPointPatternWindow_summandWindow` and
`jointWindow_injTerm` (S0.pres); `taggedWindow`, `summandWindow_taggedWindow`,
`hit_taggedJoin_taggedWindow`, `sameJointHitting_copair_iff` and `sameJointHitting_typing`
(S0.sequent).

**Imports.** `CaseTyped.CoproductJointContexts`, for the statements; through it
`CaseTyped.CoproductContextProofs` (#534's tagged sum, its counting step and β's covering) and
`CaseTyped.PairingContextProofs` (#537's window class, (J7) and soundness).
`CaseTyped.PairingContextReadingProofs`, for the completeness with no atom of sort `1`. No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts CoproductContexts

namespace CoproductJointContexts

/-! ## The interpolation lemma -/

section Interpolation

variable {A B C : CaseSort genSignature.Base}

/-- **The anti-unifier of two pairs under one tag is a pair under that tag** (support; ledger
S0.pres): at `(B + C) × A`, the anti-unifier of `pair(inl u₁, z₁)` and `pair(inl u₂, z₂)` is
`pair(inl ℓ, m)`, with `ℓ` the anti-unifier of `u₁` and `u₂` at `B` and `m` that of `z₁` and `z₂`
at `A`; and the same under `inr`, at `C`. #526's `antiUnify_pair`, `antiUnify_inl` and
`antiUnify_inr`, by definition. Two values under one tag never disagree at the tag. -/
theorem antiUnify_tagged (c₀ : Bool) (u₁ z₁ u₂ z₂ : Term signature) :
    antiUnify (.prod (.sum B C) A) (pairTerm (injTerm c₀ u₁) z₁) (pairTerm (injTerm c₀ u₂) z₂) =
      pairTerm (injTerm c₀ (antiUnify (projSort c₀ B C) u₁ u₂)) (antiUnify A z₁ z₂) := by
  cases c₀ <;> rfl

/-- **The window of a joint pattern at `(B + C) × A`, restricted to a summand, has the two-point
property** (support; ledger S0.pres; the review of #537, item 9: "tagged restrictions of joint
patterns need a typed interpolation/closure lemma"): for two pairs of values `(u₁, z₁)` and
`(u₂, z₂)` of the summand and of `A` whose tagged pairs are instances of `W`, the pattern
`pair(ℓ, m)` of the anti-unifiers of the two `u` and of the two `z`, typed under the context of
the anti-unifier of the two tagged pairs (`isAntiUnifier_antiUnify`, `antiUnify_tagged`), has
both pairs in its window; and each of its instances, tagged, is an instance of that
anti-unifier, so of `W`, by minimality (T1). No unification, no `HMGU` and no choice. That the
restriction is one typed pattern's window is not proved. -/
theorem isTwoPointPatternWindow_summand_jointWindow (c₀ : Bool) {Γ : SortCtx genSignature}
    {W : Term signature} (hW : InT genSignature Γ (.prod (.sum B C) A) W) :
    IsTwoPointPatternWindow (projSort c₀ B C) A (summandWindow c₀ (jointWindow Γ W)) := by
  intro u₁ z₁ u₂ z₂ hu₁ hz₁ hu₂ hz₂ h₁ h₂
  have hv₁ : IsValue genSignature (.prod (.sum B C) A) (pairTerm (injTerm c₀ u₁) z₁) :=
    .pair ((inTWith_injTerm_iff c₀).mpr hu₁) hz₁
  have hv₂ : IsValue genSignature (.prod (.sum B C) A) (pairTerm (injTerm c₀ u₂) z₂) :=
    .pair ((inTWith_injTerm_iff c₀).mpr hu₂) hz₂
  obtain ⟨ΓM, ⟨hM, -, -, hmin⟩, θ, θ', hθ, hθ', e, e', -, -⟩ := isAntiUnifier_antiUnify hv₁ hv₂
  have hmin' := hmin Γ W hW h₁ h₂
  rw [antiUnify_tagged] at hM e e' hmin'
  obtain ⟨hMu, hMz⟩ := InTWith.prod_pairTerm_inv hM
  rw [subst_pairTerm, subst_injTerm] at e e'
  obtain ⟨a₁, a₂⟩ := pairTerm_inj e
  obtain ⟨b₁, b₂⟩ := pairTerm_inj e'
  refine ⟨ΓM, pairTerm (antiUnify (projSort c₀ B C) u₁ u₂) (antiUnify A z₁ z₂),
    .pair ((inTWith_injTerm_iff c₀).mp hMu) hMz,
    instanceSet_pair_iff.mpr ⟨θ, hθ, (injTerm_inj a₁).2, a₂⟩,
    instanceSet_pair_iff.mpr ⟨θ', hθ', (injTerm_inj b₁).2, b₂⟩, fun u z huz => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp huz
  exact hmin' _ ⟨σ, hσ, by rw [subst_pairTerm, subst_injTerm]⟩

/-- **The restriction to a summand of a window with the two-point property has it** (support;
ledger S0.pres): two pairs of the restriction are two tagged pairs of the window, through which a
typed pattern inside the window goes; its own restriction has the two-point property
(`isTwoPointPatternWindow_summand_jointWindow`), and lies inside the window's. So #537's window
class is closed under #534's restriction, as under the four pull-backs along a star. No choice. -/
theorem isTwoPointPatternWindow_summandWindow (c₀ : Bool)
    {W : Term signature → Term signature → Prop}
    (hW : IsTwoPointPatternWindow (.sum B C) A W) :
    IsTwoPointPatternWindow (projSort c₀ B C) A (summandWindow c₀ W) := by
  intro u₁ z₁ u₂ z₂ hu₁ hz₁ hu₂ hz₂ h₁ h₂
  obtain ⟨Γ₀, T₀, hT₀, t₁, t₂, hsub⟩ := hW (injTerm c₀ u₁) z₁ (injTerm c₀ u₂) z₂
    ((inTWith_injTerm_iff c₀).mpr hu₁) hz₁ ((inTWith_injTerm_iff c₀).mpr hu₂) hz₂ h₁ h₂
  obtain ⟨Γ, T, hT, s₁, s₂, hin⟩ := isTwoPointPatternWindow_summand_jointWindow c₀ hT₀ u₁ z₁ u₂
    z₂ hu₁ hz₁ hu₂ hz₂ t₁ t₂
  exact ⟨Γ, T, hT, s₁, s₂, fun u z huz => hsub _ _ (hin u z huz)⟩

end Interpolation

/-! ## A window under one tag

For (a′)'s "only if": a joint pattern at a summand is read at the pattern with its input under
the tag, where only that operand's tagged stars hit. #534 proves this for a rectangle
(`hit_taggedJoin_injTerm`); here it is for any window at the summand, of which the tagged
pattern's is one. -/

section TaggedWindows

variable {A B C : CaseSort genSignature.Base} {f g F : RawConstellation signature}
  {src : Nat → Bool × Nat}

/-- **A window at a summand, under its tag** (support; ledger S0.sequent): `(x, z)` is inside
when `x` is `inl u`, or `inr u`, with `(u, z)` inside `V`. A window at `B + C` that holds inputs
under one tag only. -/
def taggedWindow (c : Bool) (V : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun x z => ∃ u, x = injTerm c u ∧ V u z

/-- **A window under a tag, restricted to a summand** (support; ledger S0.sequent): it is the
window underneath on its own summand, and has no pair on the other
(`CoproductContexts.summandWindow`). No choice. -/
theorem summandWindow_taggedWindow (c c₀ : Bool) (V : Term signature → Term signature → Prop)
    (u z : Term signature) : summandWindow c₀ (taggedWindow c V) u z ↔ c₀ = c ∧ V u z := by
  constructor
  · rintro ⟨u', hu, hV⟩
    obtain ⟨hc, rfl⟩ := injTerm_inj hu
    exact ⟨hc, hV⟩
  · rintro ⟨rfl, hV⟩
    exact ⟨u, rfl, hV⟩

/-- **The stars of a copairing inside a window under a tag are its operand's stars inside the
window underneath** (support; ledger S0.sequent): a tagged sum has a star, or two distinct stars,
inside `taggedWindow c V` iff that operand has inside `V`. #534's counting step
(`hitOnce_taggedJoin`, `hitTwice_taggedJoin`), the other operand's restriction being empty; its
`hit_taggedJoin_injTerm` is the case of a rectangle. For any window. No choice. -/
theorem hit_taggedJoin_taggedWindow (h : TaggedJoin A B C f g F src) (c : Bool)
    (V : Term signature → Term signature → Prop) :
    (HitOnce (arrowTyping (.sum B C) A) 0 1 F (taggedWindow c V) ↔
        HitOnce (arrowTyping (projSort c B C) A) 0 1 (cond c g f) V) ∧
      (HitTwice (arrowTyping (.sum B C) A) 0 1 F (taggedWindow c V) ↔
        HitTwice (arrowTyping (projSort c B C) A) 0 1 (cond c g f) V) := by
  have down : ∀ {c₀ : Bool} {k : Nat},
      StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (summandWindow c₀ (taggedWindow c V)) k →
      c₀ = c ∧ StarHits (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) V k :=
    fun ⟨u, z, hw, hr⟩ =>
      let ⟨hc, hw'⟩ := (summandWindow_taggedWindow c _ V u z).mp hw
      ⟨hc, u, z, hw', hr⟩
  have up : ∀ {k : Nat}, StarHits (arrowTyping (projSort c B C) A) 0 1 (cond c g f) V k →
      StarHits (arrowTyping (projSort c B C) A) 0 1 (cond c g f)
        (summandWindow c (taggedWindow c V)) k := fun ⟨u, z, hw, hr⟩ =>
    ⟨u, z, (summandWindow_taggedWindow c c V u z).mpr ⟨rfl, hw⟩, hr⟩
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

/-- **The window of a joint pattern whose input is under a tag** (support; ledger S0.pres): the
window of `pair(inl P₀, Q)`, or `pair(inr P₀, Q)`, is the window of `pair(P₀, Q)` under that tag
(`taggedWindow`): substitution goes under the tag (`subst_injTerm`). No choice. -/
theorem jointWindow_injTerm (c : Bool) (Γ : SortCtx genSignature) (P₀ Q : Term signature) :
    jointWindow Γ (pairTerm (injTerm c P₀) Q) = taggedWindow c (jointWindow Γ (pairTerm P₀ Q)) := by
  funext x z
  refine propext ⟨fun h => ?_, ?_⟩
  · obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp h
    rw [subst_injTerm] at h1
    exact ⟨Term.subst σ P₀, h1.symm, instanceSet_pair_iff.mpr ⟨σ, hσ, rfl, h2⟩⟩
  · rintro ⟨u, rfl, hV⟩
    obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hV
    exact instanceSet_pair_iff.mpr ⟨σ, hσ, (subst_injTerm σ c P₀).trans (congrArg _ h1), h2⟩

end TaggedWindows

/-! ## (a′): the copairing respects and reflects the capped hitting function on joint patterns -/

section SameJointHitting

variable {A B C : CaseSort genSignature.Base} {f g F f' g' F' : RawConstellation signature}

/-- **(a′), on the family of the two operands** (support; ledger S0.sequent): a copairing of `f`
and `g` and a copairing of `f'` and `g'` have the same capped hitting function on joint patterns
iff, on each side, the operands have.
- (⇐) The copairings hit a joint pattern's window alike when the operands hit its two
  restrictions alike (#534's `sameHitsAt_taggedJoin`, for any window), and those have the
  two-point property (`isTwoPointPatternWindow_summand_jointWindow`), where `SameJointHitting`
  applies (#537's `sameHitsAt_of_sameJointHitting`).
- (⇒) A joint pattern at a summand has the window of a pair `pair(P₀, Q)` under one context
  (`exists_pair_of_jointPattern`), which is read at `pair(inl P₀, Q)`, or `pair(inr P₀, Q)`
  (`jointWindow_injTerm`, `hit_taggedJoin_taggedWindow`).

No `HMGU`, no split condition, and no choice. -/
theorem sameJointHitting_copair_iff (hf : PerStarArrow (arrowTyping B A) 0 1 f)
    (hf' : PerStarArrow (arrowTyping B A) 0 1 f') (hg : PerStarArrow (arrowTyping C A) 0 1 g)
    (hg' : PerStarArrow (arrowTyping C A) 0 1 g') (hF : CopairOf (rootSite 0) f g F)
    (hF' : CopairOf (rootSite 0) f' g' F') :
    SameJointHitting (arrowTyping (.sum B C) A) 0 1 F F' ↔
      ∀ c₀ : Bool, SameJointHitting (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f)
        (cond c₀ g' f') := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  have hop' : ∀ c₀ : Bool, PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g' f') :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, hT⟩ := taggedJoin_of_copairOf hf hg hF
  obtain ⟨src', hT'⟩ := taggedJoin_of_copairOf hf' hg' hF'
  constructor
  · intro h c₀ A' B' ha' hb' Γ W₀ hW₀
    obtain rfl : projSort c₀ B C = A' := Option.some.inj ha'
    obtain rfl : A = B' := Option.some.inj hb'
    obtain ⟨Γ', P₀, Q, hP₀, hQ, hiff⟩ := exists_pair_of_jointPattern hW₀
    have hfun : jointWindow Γ W₀ = jointWindow Γ' (pairTerm P₀ Q) :=
      funext fun x => funext fun z => propext (hiff x z)
    have hS : SameHitsAt (arrowTyping (.sum B C) A) 0 1 F F'
        (jointWindow Γ' (pairTerm (injTerm c₀ P₀) Q)) :=
      h (.sum B C) A rfl rfl Γ' _ (.pair ((inTWith_injTerm_iff c₀).mpr hP₀) hQ)
    rw [jointWindow_injTerm] at hS
    obtain ⟨o, t⟩ := hit_taggedJoin_taggedWindow hT c₀ (jointWindow Γ' (pairTerm P₀ Q))
    obtain ⟨o', t'⟩ := hit_taggedJoin_taggedWindow hT' c₀ (jointWindow Γ' (pairTerm P₀ Q))
    show SameHitsAt (arrowTyping (projSort c₀ B C) A) 0 1 (cond c₀ g f) (cond c₀ g' f')
      (jointWindow Γ W₀)
    rw [hfun]
    exact ⟨o.symm.trans (hS.1.trans o'), t.symm.trans (hS.2.trans t')⟩
  · intro h A' B' ha' hb' Γ W hW
    obtain rfl : CaseSort.sum B C = A' := Option.some.inj ha'
    obtain rfl : A = B' := Option.some.inj hb'
    exact sameHitsAt_taggedJoin hT hT' (jointWindow Γ W) fun c₀ =>
      sameHitsAt_of_sameJointHitting (κ := arrowTyping (projSort c₀ B C) A) (a := 0) (b := 1) rfl
        rfl (hop c₀) (hop' c₀) (h c₀) (isTwoPointPatternWindow_summand_jointWindow c₀ hW)

end SameJointHitting

/-! ## A typing is read through the sorts of the two atoms -/

section Typings

variable {κ κ' : Nat → Option (CaseSort genSignature.Base)} {a b a' b' : Nat}
  {F F' : RawConstellation signature}

/-- **The capped hitting function on joint patterns reads the typing through the sorts of the
two atoms** (support; ledger S0.sequent): `SameJointHitting` reads the typing through the two
sorts, which type the patterns, and through the stars' relations, at the arrows' location
(`arrowLocation_congr`). #534's `sameHitting_typing`, for joint patterns. No choice. -/
theorem sameJointHitting_typing (ha : κ a = κ' a') (hb : κ b = κ' b') :
    SameJointHitting κ a b F F' ↔ SameJointHitting κ' a' b' F F' := by
  unfold SameJointHitting JointWindowHit JointWindowHitTwice StarHitsJointWindow StarRelates
  rw [arrowLocation_congr ha hb, ha, hb]

end Typings

/-! ## The statements, proved -/

/-- **The interpolation lemma, proved** (generated; ledger G1.comp, given S0.*; the statement
`summandInterpolation`): `isTwoPointPatternWindow_summand_jointWindow`. The two-point property is
proved, through the anti-unifier of two tagged pairs (#526's T1); that the restriction is one
typed pattern's window, by substituting the tagged variable, is not. No `HMGU` and no choice. -/
theorem summandInterpolation_holds : summandInterpolation :=
  fun _ _ _ c₀ _ _ hW => isTwoPointPatternWindow_summand_jointWindow c₀ hW

/-- **Closure, proved: the windows with the two-point property are closed under the restriction
to a summand** (generated; ledger G1.comp, given S0.*; the statement `summandWindowClosure`):
`isTwoPointPatternWindow_summandWindow`. No `HMGU` and no choice. -/
theorem summandWindowClosure_holds : summandWindowClosure :=
  fun _ _ _ c₀ _ hW => isTwoPointPatternWindow_summandWindow c₀ hW

/-- **(a′), proved: the copairing respects and reflects the capped hitting function on joint
patterns** (generated; ledger G1.comp, given S0.* and S1.syntax; the statement
`copairSameJointHitting`): `sameJointHitting_copair_iff`, with the family of the two operands
read at `inl` and at `inr`. #534's counting step for a copairing, at the windows of joint
patterns, with the interpolation lemma where #534 has `isPatternWindow_summand`. No `HMGU`, no
split condition, and no choice. -/
theorem copairSameJointHitting_holds : copairSameJointHitting := by
  intro A B C f f' g g' F F' hf hf' hg hg' hF hF'
  rw [sameJointHitting_copair_iff hf hf' hg hg' hF hF']
  exact ⟨fun h => ⟨h false, h true⟩, fun ⟨h₁, h₂⟩ c₀ => by cases c₀ <;> assumption⟩

section AtTypings

variable {κf κg κF : Nat → Option (CaseSort genSignature.Base)} {af bf ag bg aF bF : Nat}
  {A B C : CaseSort genSignature.Base} {f f' g g' F F' : RawConstellation signature}

/-- **(a′), at a typing for each arrow** (generated; ledger G1.comp, given S0.* and S1.syntax):
for per-star arrows `f, f' : B → A` at `κf`, `g, g' : C → A` at `κg`, and copairings `F` and `F'`
read at `κF`, `SameJointHitting F F'` iff `SameJointHitting f f'` and `SameJointHitting g g'`.
`copairSameJointHitting_holds`, with the three typings carried to the fixed one
(`sameJointHitting_typing`, #534's `perStarArrow_typing`). No `HMGU` and no choice. -/
theorem sameJointHitting_copair_typing (hfa : κf af = some B) (hfb : κf bf = some A)
    (hga : κg ag = some C) (hgb : κg bg = some A) (hFa : κF aF = some (.sum B C))
    (hFb : κF bF = some A) (hf : PerStarArrow κf af bf f) (hf' : PerStarArrow κf af bf f')
    (hg : PerStarArrow κg ag bg g) (hg' : PerStarArrow κg ag bg g')
    (hF : CopairOf (rootSite 0) f g F) (hF' : CopairOf (rootSite 0) f' g' F') :
    SameJointHitting κF aF bF F F' ↔
      SameJointHitting κf af bf f f' ∧ SameJointHitting κg ag bg g g' := by
  have ef : ∀ {Φ : RawConstellation signature}, PerStarArrow κf af bf Φ →
      PerStarArrow (arrowTyping B A) 0 1 Φ := fun h => (perStarArrow_typing hfa hfb).mp h
  have eg : ∀ {Φ : RawConstellation signature}, PerStarArrow κg ag bg Φ →
      PerStarArrow (arrowTyping C A) 0 1 Φ := fun h => (perStarArrow_typing hga hgb).mp h
  rw [sameJointHitting_typing (κ' := arrowTyping (.sum B C) A) (a' := 0) (b' := 1) hFa hFb,
    sameJointHitting_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb,
    sameJointHitting_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb]
  exact copairSameJointHitting_holds A B C f f' g g' F F' (ef hf) (ef hf') (eg hg) (eg hg') hF hF'

end AtTypings

/-- **(b′), proved: the copairing respects equivalence in every one-hole context with pairing,
in each argument** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
statement `copairPairingContextEquiv`).
1. (a′) at the three typings: `sameJointHitting_copair_typing`. No `HMGU`.
2. From the operands' invariant: clause 1, the copairings being per-star arrows at their typing
   (#534's `copairOf_perStarArrow_typing`), then #537's soundness
   (`pairingContextSoundness_holds`). No `HMGU`.
3. From the operands' equivalence in every context: at each operand's typing, that equivalence
   is the invariant (`pairingContextCompletenessClosedEndpoints_holds`), under `HMGU` with the
   product atom; then clause 2. No atom of sort `1`. -/
theorem copairPairingContextEquiv_holds : copairPairingContextEquiv := by
  intro κf κg κF af bf ag bg aF bF A B C hfa hfb hga hgb hFa hFb f f' g g' F F' hf hf' hg hg'
    hF hF'
  have hFp := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf hg hF
  have hFp' := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf' hg' hF'
  have hiff := sameJointHitting_copair_typing hfa hfb hga hgb hFa hFb hf hf' hg hg' hF hF'
  have sound : SameJointHitting κf af bf f f' → SameJointHitting κg ag bg g g' →
      PairingContextEquiv κF aF bF F F' := fun hSf hSg =>
    pairingContextSoundness_holds κF aF bF (.sum B C) A hFa hFb F F' hFp hFp'
      (hiff.mpr ⟨hSf, hSg⟩)
  exact ⟨hiff, sound, fun hMGU df dg hdf hdg hCf hCg =>
    sound (pairingContextCompletenessClosedEndpoints_holds κf af bf df B A hfa hfb hdf f f' hf hf'
        hMGU hCf)
      (pairingContextCompletenessClosedEndpoints_holds κg ag bg dg C A hga hgb hdg g g' hg hg'
        hMGU hCg)⟩

/-- **(b′), conversely, proved: the copairing reflects equivalence in every one-hole context with
pairing** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`copairPairingContextEquivReflects`): at the copairing's typing, equivalence in every context is
the invariant (`pairingContextCompletenessClosedEndpoints_holds`), where `HMGU` and the product
atom enter; (a′)'s "only if" at the three typings (`sameJointHitting_copair_typing`); and #537's
soundness at each operand's typing (`pairingContextSoundness_holds`). No atom of sort `1`. -/
theorem copairPairingContextEquivReflects_holds : copairPairingContextEquivReflects := by
  intro κf κg κF af bf ag bg aF bF A B C hfa hfb hga hgb hFa hFb f f' g g' F F' hf hf' hg hg'
    hF hF' hMGU dF hdF hC
  have hFp := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf hg hF
  have hFp' := copairOf_perStarArrow_typing hfa hfb hga hgb hFa hFb hf' hg' hF'
  obtain ⟨hSf, hSg⟩ := (sameJointHitting_copair_typing hfa hfb hga hgb hFa hFb hf hf' hg hg' hF
    hF').mp (pairingContextCompletenessClosedEndpoints_holds κF aF bF dF (.sum B C) A hFa hFb hdF
      F F' hFp hFp' hMGU hC)
  exact ⟨pairingContextSoundness_holds κf af bf B A hfa hfb f f' hf hf' hSf,
    pairingContextSoundness_holds κg ag bg C A hga hgb g g' hg hg' hSg⟩

/-- **(c′), proved: β holds for the capped hitting function on joint patterns** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement `copairBetaJointHitting`): a
selected composite of an injection then a copairing and the operand cover each other, star for
star (#534's `pointCover_copairBeta`), and two arrows that cover each other have the same capped
hitting function on joint patterns (#537's (J7), `jointHittingOfPointCover_holds`). For every
selected execution; no `HMGU`. -/
theorem copairBetaJointHitting_holds : copairBetaJointHitting := by
  intro A B C f g F hf hg hF
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta false hf hg hF hE
    exact ⟨hEp, jointHittingOfPointCover_holds _ 0 1 E f c₁ c₂⟩
  · obtain ⟨hEp, c₁, c₂⟩ := pointCover_copairBeta true hf hg hF hE
    exact ⟨hEp, jointHittingOfPointCover_holds _ 0 1 E g c₁ c₂⟩

/-- **(c′), for equivalence in every one-hole context with pairing, proved: β holds** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement `copairBetaPairingContext`):
(c′) at the fixed typing (`copairBetaJointHitting_holds`), carried to the operand's typing
(`sameJointHitting_typing`, #534's `perStarArrow_typing`), then #537's soundness
(`pairingContextSoundness_holds`). No `HMGU`, no atom of sort `1` and no atom of a product
sort. -/
theorem copairBetaPairingContext_holds : copairBetaPairingContext := by
  intro κf κg af bf ag bg A B C hfa hfb hga hgb f g F hf hg hF
  have hf0 := (perStarArrow_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mp hf
  have hg0 := (perStarArrow_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mp hg
  obtain ⟨β₁, β₂⟩ := copairBetaJointHitting_holds A B C f g F hf0 hg0 hF
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEp, hS⟩ := β₁ E hE
    exact pairingContextSoundness_holds κf af bf B A hfa hfb E f
      ((perStarArrow_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr hEp) hf
      ((sameJointHitting_typing (κ' := arrowTyping B A) (a' := 0) (b' := 1) hfa hfb).mpr hS)
  · obtain ⟨hEp, hS⟩ := β₂ E hE
    exact pairingContextSoundness_holds κg ag bg C A hga hgb E g
      ((perStarArrow_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr hEp) hg
      ((sameJointHitting_typing (κ' := arrowTyping C A) (a' := 0) (b' := 1) hga hgb).mpr hS)

/-! ## The restrictions of a copairing of restrictions -/

/-- **A copairing of the two restrictions of an arrow has that arrow's restrictions, up to
equivalence in every one-hole context with pairing, proved** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the statement `copairRestrictionsPairingContext`). At the typing of
the cut (#534's `cutTyping`), the injection and `h` are per-star arrows, so each restriction is
one, at the fixed typing (`keyedJoin_of_selected`).
- A composite `D` of the injection then `h` and the restriction on that side, both composites
  of one arrow in one context, have the same capped hitting function on joint patterns: #537's
  (J3) at `h` against itself (`jointHittingSelected_holds`).
- A composite `D'` of the injection then `F` has that of the restriction on that side: (c′)
  (`copairBetaJointHitting_holds`).
- The invariant is symmetric and transitive, so `D` and `D'` have it; read at the typing `κ`
  (`sameJointHitting_typing`), it gives the equivalence, by #537's soundness
  (`pairingContextSoundness_holds`).

For every selected execution; no `HMGU`, no atom of sort `1` and no atom of a product sort. The
cut's atom is immaterial to a selected composite, by definition. -/
theorem copairRestrictionsPairingContext_holds : copairRestrictionsPairingContext := by
  intro κ u a b A B C c₀ hu ha hb h E₁ E₂ F hh hE₁ hE₂ hF D D' hD hD'
  have hι : ∀ c : Bool,
      PerStarArrow (cutTyping (projSort c B C) (.sum B C) A) 0 1 (injArrow c) := fun c =>
    perStarArrow_twoRayStar (A := projSort c B C) (B := .sum B C) rfl rfl
      (inT_genericPoint (sortInhabited_gen _))
      ((inTWith_injTerm_iff c).mpr (inT_genericPoint (sortInhabited_gen _)))
  have hh' : ∀ c : Bool, PerStarArrow (cutTyping (projSort c B C) (.sum B C) A) 1 2 h := fun c =>
    (perStarArrow_typing (κ := κ) (a := a) (b := b)
      (κ' := cutTyping (projSort c B C) (.sum B C) A) (a' := 1) (b' := 2) ha hb).mp hh
  -- a restriction is a per-star arrow from the summand to `A`
  have hres : ∀ (c : Bool) {E : RawConstellation signature},
      SelectedCompositeExecution a (injArrow c) h E →
      PerStarArrow (arrowTyping (projSort c B C) A) 0 1 E := fun c {E} hE =>
    (perStarArrow_typing (κ := cutTyping (projSort c B C) (.sum B C) A) (a := 0) (b := 2)
      (κ' := arrowTyping (projSort c B C) A) (a' := 0) (b' := 1) rfl rfl).mp
      (keyedJoin_of_selected (A := projSort c B C) (B := .sum B C) (C := A) rfl rfl rfl (hι c)
        (hh' c) hE).1
  have hEc : SelectedCompositeExecution a (injArrow c₀) h (cond c₀ E₂ E₁) := by
    cases c₀
    · exact hE₁
    · exact hE₂
  -- two composites of the injection then `h` have the invariant: (J3)
  have hJ3 : SameJointHitting (arrowTyping (projSort c₀ B C) A) 0 1 D (cond c₀ E₂ E₁) :=
    (sameJointHitting_typing (κ := cutTyping (projSort c₀ B C) (.sum B C) A) (a := 0) (b := 2)
      (κ' := arrowTyping (projSort c₀ B C) A) (a' := 0) (b' := 1) rfl rfl).mp
      ((jointHittingSelected_holds (cutTyping (projSort c₀ B C) (.sum B C) A) 1 2 (.sum B C) A
        rfl rfl h h (hh' c₀) (hh' c₀) (fun _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩)).1 0
        (projSort c₀ B C) (injArrow c₀) D (cond c₀ E₂ E₁) rfl (hι c₀) hD hEc)
  -- a composite of the injection then `F` has the invariant of the restriction on that side
  obtain ⟨β₁, β₂⟩ := copairBetaJointHitting_holds A B C E₁ E₂ F (hres false hE₁)
    (hres true hE₂) hF
  have hβ : PerStarArrow (arrowTyping (projSort c₀ B C) A) 0 1 D' ∧
      SameJointHitting (arrowTyping (projSort c₀ B C) A) 0 1 D' (cond c₀ E₂ E₁) := by
    cases c₀
    · exact β₁ D' hD'
    · exact β₂ D' hD'
  have hSJ : SameJointHitting (arrowTyping (projSort c₀ B C) A) 0 1 D D' :=
    fun A' B' ha' hb' Γ W hW =>
      ⟨(hJ3 A' B' ha' hb' Γ W hW).1.trans (hβ.2 A' B' ha' hb' Γ W hW).1.symm,
        (hJ3 A' B' ha' hb' Γ W hW).2.trans (hβ.2 A' B' ha' hb' Γ W hW).2.symm⟩
  exact pairingContextSoundness_holds κ u b (projSort c₀ B C) A hu hb D D'
    ((perStarArrow_typing (κ' := arrowTyping (projSort c₀ B C) A) (a' := 0) (b' := 1) hu hb).mpr
      (hres c₀ hD))
    ((perStarArrow_typing (κ' := arrowTyping (projSort c₀ B C) A) (a' := 0) (b' := 1) hu hb).mpr
      hβ.1)
    ((sameJointHitting_typing (κ' := arrowTyping (projSort c₀ B C) A) (a' := 0) (b' := 1) hu
      hb).mpr hSJ)

end CoproductJointContexts

end TranscendentalSyntax.MLL.CaseTyped
