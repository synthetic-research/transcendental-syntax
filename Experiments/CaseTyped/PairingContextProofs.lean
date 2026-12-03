import Experiments.CaseTyped.PairingContexts
import Experiments.CaseTyped.ArrowCategory

/-!
# R_c⁺: contexts with pairing, and the capped hitting function on joint patterns, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.PairingContexts`: what the contexts built by selected composition and by the selected
pairing with a fixed arrow respect of per-star arrows between generated types, when the
observation is `≃_c` alone. It proves all of them but the fixture, which is proved in
`CaseTyped.PairingContextCalibration`. No statement of that module is changed here. Every helper
is in the namespace `PairingContexts`.

**What it proves.**
- *(J1), the invariant refines the rectangle invariant* (`jointHittingRefinesRectangles_holds`): a
  rectangle of two typed patterns is a joint pattern, its variables renamed apart
  (`PairingContexts.exists_jointPattern_of_rectangle`).
- *(J7), mutual point cover is sufficient* (`jointHittingOfPointCover_holds`): two arrows that
  cover each other hit every window alike (`PairingContexts.sameHitsAt_of_pointCover`).
- *(J2), the invariant decides the pole* (`jointHittingEquivC_holds`): the windows of pairs and of
  inputs, which decide the pole's verdict (`equivC_of_sameHitsAt_points`), are windows of joint
  patterns.
- *(J3), selected composition keeps the invariant* (`jointHittingSelected_holds`), **with no
  `HMGU`**. See "the crux" below.
- *Existence, apart* (`selectedPairingsExist_holds`), and the selected pairing as a keyed pairing
  in one assignment (`PairingContexts.KeyedPairing`, `PairingContexts.keyedPairing_of_selected`):
  each star of a pairing is keyed by a pair of stars that share an input, each pair once, with
  the paired relation, whether or not the factors have a star.
- *(J4), pairing with a fixed per-star arrow keeps the invariant*, the hole on either side
  (`jointHittingPairing_holds`), **with no `HMGU`**: the counting step for a pairing
  (`PairingContexts.sameHitsAt_keyedPairing_fst`, `PairingContexts.sameHitsAt_keyedPairing_snd`,
  from `PairingContexts.capped_of_keyed`, capped counts through a keyed correspondence, stated
  once with no constellation), and the pull-backs along a star of the fixed factor.
- *(J5), the context that reads the count* (`jointWindowRead_holds`,
  `jointHittingSeparation_holds`, from `PairingContexts.hits_pairingContext`): between the generic
  point and the guard `pair(Q, P)`, the stars of every result of the pairing of `F` with the
  identity are keyed one to one by the stars of `F` that hit `pair(P, Q)`; a per-star arrow
  `1 → 1` is the empty constellation, a member, or ill-split, and the pole tells the three apart
  (`unit_arrow_cases`, `sameHitsAt_unit_of_equivC`). Existence under `HMGU`
  (`PairingContexts.exists_pairingContext`).
- *(J6), the bundle* (`jointHittingGreatest_holds`): seven clauses, of which only the greatest
  one takes a hypothesis: `HMGU`, an atom of sort `1` and an atom of sort `B × A`.
- *The grammar* (`pairingContextSoundness_holds`, `pairingContextCompleteness_holds`,
  `pairingContextGreatest_holds`): the invariant is carried through every one-hole context, by
  induction (`PairingContexts.Context.sameJointHitting_of_sends`); (J5)'s reading context is a
  context of depth three; and the equivalence in every context is kept by the four formers and
  contains every relation that they keep, with no hypothesis, a context plugged into a context
  being one (`PairingContexts.Context.comp`, `PairingContexts.Context.sends_comp`,
  `PairingContexts.Context.respected_of_sends`).
- *With no atom of sort `1`* (`hittingSeparationClosedEndpoints_holds`,
  `contextEquivIffSameHittingClosedEndpoints_holds`): #526's completeness with closed endpoints
  at the two arrows' own sorts. Every star of a composite between `[+i(c), −o(P)]` and
  `[+i(Q), −o(c')]` relates `c` to `c'` only (`PairingContexts.hits_closedEndpoints`), so the
  composite is empty, R_c-shaped with one star, or ill-split
  (`PairingContexts.pointed_arrow_cases`). The pole tells "ill-split" from the other two at any
  generated types (`PairingContexts.hitTwice_iff_of_equivC_pointed`); with the point twice,
  "one" becomes ill-split, and "none" against "one" is read too
  (`PairingContexts.hitOnce_iff_of_equivC_doubled`).

**The crux: a window pulled back through a star.** The counting step carries hitting alike
through a keyed join or a keyed pairing window by window, so (J3) and (J4) need the two arrows to
hit alike the pull-back of a joint pattern's window along a star of the context. That pull-back
is the set of common instances of two typed patterns, projected. The brief expected this to need
a most general unifier of two typed patterns, so that the pull-back is one typed pattern's
instances, and so `HMGU`. **No unifier is used, and no `HMGU`.** What is proved instead:
- any two pairs of the pull-back lie in a typed joint pattern inside it
  (`PairingContexts.IsTwoPointPatternWindow`;
  `PairingContexts.isTwoPointPatternWindow_transportLeft`, `_transportRight`,
  `_pairTransportSnd`, `_pairTransportFst`): the pattern is made of the
  anti-unifiers of the two pairs' components, typed under one context with the anti-unifier of
  their witnesses (`PairingContexts.exists_antiUnifier_triple`, from #526's T1), and its
  instances are inside each of the two patterns by minimality
  (`PairingContexts.instanceSet_of_antiUnify`, T1's minimality under any context that types the
  anti-unifier);
- the capped hitting function on joint patterns decides hitting alike at every such window,
  "some star" being witnessed by one pair and "two distinct stars" by two
  (`PairingContexts.sameHitsAt_of_sameJointHitting`).
The invariant is not weakened: on per-star arrows, `SameJointHitting` is hitting alike every
window of that class (`PairingContexts.sameJointHitting_iff_twoPointPatternWindows`). The cap
at two is the pole's own threshold, none, one or several, and it is what makes two pairs enough
here. A count capped at `n` would ask for one typed pattern through `n` pairs. That is not
attempted: T1 is stated for two values. Nothing here shows that an anti-unifier of `n` values
could not do it. That the pull-back *is* one typed pattern's window, where it has a pair, is not
proved here.

**Source contract.** The statements are `CaseTyped.PairingContexts`'s, from the brief of this
step (porter C2, wave 6 of #58's C3 programme); its source contract is theirs. The shape of the
proofs of (J3) to (J5) follows the brief's "How the hand argument goes" (the counting step at an
arbitrary window; the pulled-back window; reading a count), with the one difference recorded
under "the crux". The library facts used are named in each docstring: #526's keyed join, counting
step and T1 (`CaseTyped.ContextualCongruenceProofs`), #533's `RespectedInsideEquivC`
(`CaseTyped.ContextualCongruenceLaws`), and #532's keyed correspondence of the pairing and its
selected form (`CaseTyped.ProductPairing`).

**What is not claimed.**
- Anything beyond the statements proved. No identity type, quotient type or category, nothing
  about univalence or about coproducts, no context with more than one hole, no new pole and no
  class count. The equality proved between results is `≃_c`; between their stars, a
  correspondence of keys.
- Anything about the case-defined arrows, on which pairing respects `≃_c` (#519).
- That the pull-back of a joint pattern's window along a star is one typed pattern's window, or
  any sorted most general unifier.
- That the atom of sort `1` can be dropped from (J5), (J6) or the grammar's completeness. It can
  from #526's iff (`contextEquivIffSameHittingClosedEndpoints_holds`); the same two contexts
  would be tried there, and that is not done.
- That the pole tells the empty constellation from an R_c-shaped arrow with a star at general
  types: the closed-endpoint proofs avoid it.
- The product-context note's class counts: they are computed in a bounded abstract model, and
  are not checked here.

**Choices made here.**
- *The typing of a pairing in one assignment* is by conversion: the library's lemmas are applied
  at the fixed typings `arrowTyping` of the three pairs of sorts, a location reading its
  assignment at its two atoms only (`arrowLocation_arrowTyping`), and a pairing's cuts not
  reading their atom.
- *The window class* is stated by existence of a joint pattern through two pairs, rather than by
  the anti-unifier itself, so that the window of a joint pattern belongs to it by definition.
  It is not the class of all unions of joint patterns' windows
  (`PairingContexts.IsTwoPointPatternWindow`).
- *The counting step for a pairing* is derived from one abstract lemma on keyed correspondences;
  #526's lemmas for keyed joins are used as they are, their module not being edited.
- *(J2)* is proved through the windows of pairs and of inputs; it also follows from (J1) and T6.
- *The closed endpoints* are the generated types' values `genValue`.

**Choice.** Twenty-six of the 78 public declarations use `Classical.choice`, through
`SelectedCompositeExecution` and `SelectedPairingExecution`, whose definitions depend on it,
through #526's keyed join and its pole lemmas, or by a classical case distinction (whether a
factor has a star; which window two arrows differ at): the twelve `_holds` theorems other than
(J1)'s and (J7)'s; `PairingContexts.keyedPairing_of_selected`,
`PairingContexts.hits_pairingContext`, `PairingContexts.exists_pairingContext`,
`PairingContexts.hits_closedEndpoints`, `PairingContexts.hitTwice_iff_of_equivC_pointed` and
`PairingContexts.hitOnce_iff_of_equivC_doubled`; and the eight lemmas on what a context sends an
arrow to (`PairingContexts.Context.sends_hole`, `.sends_compLeft`, `.sends_compRight`,
`.sends_pairLeft`, `.sends_pairRight`, `.sends_comp`, `.respected_of_sends`,
`.sameJointHitting_of_sends`). The other 52 use `propext` and `Quot.sound` at most, or no axiom:
(J1) and (J7); the windows of joint patterns; the whole of "the crux" (the window class, the
anti-unifiers and the four pull-backs); the capped counts, `PairingContexts.KeyedPairing`, the
pair transports and the counting step for a pairing; the arrows read at a fixed typing; the
relations and the typing of the contexts' one-star arrows;
`PairingContexts.pointed_arrow_cases`; and `PairingContexts.Context.comp`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`jointHittingRefinesRectangles_holds` and `jointHittingOfPointCover_holds` (G1.comp, given S0.*);
`jointHittingEquivC_holds`, `PairingContexts.hitTwice_iff_of_equivC_pointed` and
`PairingContexts.hitOnce_iff_of_equivC_doubled` (G1.eqc, given S0.*);
`jointHittingSelected_holds` and `PairingContexts.hits_closedEndpoints` (G1.comp, given S0.* and
S1.wire); `jointHittingPairing_holds`, `pairingContextSoundness_holds`,
`PairingContexts.keyedPairing_of_selected`, `PairingContexts.hits_pairingContext` and
`PairingContexts.Context.sameJointHitting_of_sends` (G1.comp, given S0.*, S1.syntax and
S1.wire); `selectedPairingsExist_holds`, `jointWindowRead_holds`,
`jointHittingSeparation_holds`, `jointHittingGreatest_holds`,
`pairingContextCompleteness_holds`, `pairingContextGreatest_holds` and
`PairingContexts.exists_pairingContext` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`hittingSeparationClosedEndpoints_holds` and `contextEquivIffSameHittingClosedEndpoints_holds`
(G1.comp, given S0.*, S1.wire and L.hMGU). Support, proved, all in the namespace
`PairingContexts`: the windows of joint patterns and the invariant read through them, covering
at any window, a star's relation as a joint pattern, the pair transports, the arrows read at a
fixed typing, the relations and the typing of the contexts' one-star arrows and the three kinds
of arrow whose stars relate one pair (S0.sequent); the
instances of pairs, the window class with its pull-backs and the anti-unifiers (S0.pres;
`genericPairCtx` and `inT_genericPair` S0.sorts); the capped counts, `KeyedPairing` and the
counting step for a pairing (S0.exec); what a context sends an arrow to, `Context.comp` and the
induction for a relation that the formers keep (S0.interface).

**Imports.** `CaseTyped.PairingContexts`, for the statements; through it
`CaseTyped.ContextualCongruenceLaws` and `CaseTyped.ContextualCongruenceProofs` (the keyed join,
the counting step, T1, the one-star arrows, `unit_arrow_cases`, T6),
`CaseTyped.ProductPairing` (`pairing_keys_perStar`, `pairing_execution_perStarArrow`,
`selectedPairingExecution_iff`, `selectedPairingExecution_eq_empty`,
`exists_selectedPairingExecution`), `CaseTyped.Exactness` (`genericCtx`,
`instanceSet_genericPoint_iff`, `isValue_pair_inv`) and `CaseTyped.CoPoints` (`genValue`).
`CaseTyped.ArrowCategory`, for `arrowLocation_arrowTyping`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace PairingContexts

/-! ## Joint patterns as windows -/

section JointWindows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}
  {Γ : SortCtx genSignature} {W : Term signature}

/-- **The window of a joint pattern** (support; ledger S0.sequent): the pairs `(x, z)` of closed
terms such that `pair(x, z)` is a closed instance of `W` under `Γ`. With it the invariant's three
definitions are #526's for a window that is any predicate on pairs (`StarHits`, `HitOnce`,
`HitTwice`), by definition. -/
def jointWindow (Γ : SortCtx genSignature) (W : Term signature) :
    Term signature → Term signature → Prop :=
  fun x z => InstanceSet genSignature Γ W (pairTerm x z)

/-- **A star hits a joint pattern iff it has a pair inside its window** (support; ledger
S0.sequent), by definition. -/
theorem starHits_jointWindow_iff {k : Nat} :
    StarHits κ a b F (jointWindow Γ W) k ↔ StarHitsJointWindow κ a b F Γ W k :=
  Iff.rfl

/-- **Some star hits a joint pattern iff some star has a pair inside its window** (support; ledger
S0.sequent), by definition. -/
theorem hitOnce_jointWindow_iff :
    HitOnce κ a b F (jointWindow Γ W) ↔ JointWindowHit κ a b F Γ W :=
  Iff.rfl

/-- **Two distinct stars hit a joint pattern iff two have a pair inside its window** (support;
ledger S0.sequent), by definition. -/
theorem hitTwice_jointWindow_iff :
    HitTwice κ a b F (jointWindow Γ W) ↔ JointWindowHitTwice κ a b F Γ W :=
  Iff.rfl

/-- **The invariant, as hitting alike the window of every joint pattern** (support; ledger
S0.sequent): `SameJointHitting` unfolded through `jointWindow`, by definition. So #526's counting
step, which is for any window, applies to it. -/
theorem sameJointHitting_iff_sameHitsAt :
    SameJointHitting κ a b F F' ↔
      ∀ (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
        ∀ (Γ : SortCtx genSignature) (W : Term signature), InT genSignature Γ (.prod A B) W →
          SameHitsAt κ a b F F' (jointWindow Γ W) :=
  Iff.rfl

/-- **The instances of a pair of patterns that are pairs** (support; ledger S0.pres): `pair(x, z)`
is a closed instance of `pair(P, Q)` under `Γ` exactly when one closed sorted substitution sends
`P` to `x` and `Q` to `z`. The two components share the substitution: that is what a joint
pattern adds to a rectangle. -/
theorem instanceSet_pair_iff {P Q x z : Term signature} :
    InstanceSet genSignature Γ (pairTerm P Q) (pairTerm x z) ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ P = x ∧ Term.subst σ Q = z := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    rw [subst_pairTerm] at h
    obtain ⟨h₁, h₂⟩ := pairTerm_inj h
    exact ⟨σ, hσ, h₁, h₂⟩
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨σ, hσ, subst_pairTerm σ P Q⟩

/-- **A pair inside a joint pattern is a pair of values** (support; ledger S0.pres): an instance
of a term of `T_{A × B}` is a value of `A × B` (`isValue_of_instanceSet`). -/
theorem isValue_of_jointWindow (hW : InT genSignature Γ (.prod A B) W) {x z : Term signature}
    (h : jointWindow Γ W x z) : IsValue genSignature A x ∧ IsValue genSignature B z :=
  isValue_pair_inv (isValue_of_instanceSet hW h)

/-- **A rectangle of two typed patterns is a joint pattern** (support; ledger S0.pres; the brief
of this step: "A rectangle is a W = pair(P, Q) whose two components share no variable"): for `P`
of `T_A` under `ΓP` and `Q` of `T_B` under `ΓQ`, there is a typed pattern of `T_{A × B}` whose
window is the product of the two instance sets. The variables of `P` are renamed to the even
numbers and those of `Q` to the odd ones, under the context that sorts `2n` as `ΓP` sorts `n` and
`2n + 1` as `ΓQ` sorts `n`; a closed sorted substitution for it is a pair of one for `ΓP` and one
for `ΓQ`. No choice. -/
theorem exists_jointPattern_of_rectangle {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature}
    (hP : InT genSignature ΓP A P) (hQ : InT genSignature ΓQ B Q) :
    ∃ (Γ : SortCtx genSignature) (W : Term signature), InT genSignature Γ (.prod A B) W ∧
      ∀ x z, jointWindow Γ W x z ↔
        InstanceSet genSignature ΓP P x ∧ InstanceSet genSignature ΓQ Q z := by
  have hev : ∀ n : Nat, (2 * n) % 2 = 0 ∧ (2 * n) / 2 = n := fun n => ⟨by omega, by omega⟩
  have hod : ∀ n : Nat, (2 * n + 1) % 2 ≠ 0 ∧ (2 * n + 1) / 2 = n := fun n =>
    ⟨by omega, by omega⟩
  have hΓ0 : ∀ n, (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2) : SortCtx genSignature)
      (2 * n) = ΓP n := fun n => by
    show (if (2 * n) % 2 = 0 then ΓP ((2 * n) / 2) else ΓQ ((2 * n) / 2)) = ΓP n
    rw [ite_eq_left (hev n).1, (hev n).2]
  have hΓ1 : ∀ n, (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2) : SortCtx genSignature)
      (2 * n + 1) = ΓQ n := fun n => by
    show (if (2 * n + 1) % 2 = 0 then ΓP ((2 * n + 1) / 2) else ΓQ ((2 * n + 1) / 2)) = ΓQ n
    rw [ite_eq_right (hod n).1, (hod n).2]
  have hP' : InT genSignature (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) A
      (Term.subst (fun n => .var (2 * n)) P) :=
    InTWith.subst hP fun n s hn => .var ⟨(hΓ0 n).trans hn.1, hn.2⟩
  have hQ' : InT genSignature (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) B
      (Term.subst (fun n => .var (2 * n + 1)) Q) :=
    InTWith.subst hQ fun n s hn => .var ⟨(hΓ1 n).trans hn.1, hn.2⟩
  refine ⟨_, _, .pair hP' hQ', fun x z => ?_⟩
  show InstanceSet genSignature _ (pairTerm _ _) (pairTerm x z) ↔ _
  rw [instanceSet_pair_iff]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    refine ⟨⟨fun n => σ (2 * n), fun n s hn => hσ (2 * n) s ((hΓ0 n).trans hn), ?_⟩,
      ⟨fun n => σ (2 * n + 1), fun n s hn => hσ (2 * n + 1) s ((hΓ1 n).trans hn), ?_⟩⟩
    · rw [SourceDualDescent.subst_subst]
      rfl
    · rw [SourceDualDescent.subst_subst]
      rfl
  · rintro ⟨⟨θ, hθ, rfl⟩, ⟨θ', hθ', rfl⟩⟩
    refine ⟨fun m => if m % 2 = 0 then θ (m / 2) else θ' (m / 2), fun m s hm => ?_, ?_, ?_⟩
    · have hm' : (if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) = some s := hm
      show IsValue genSignature s (if m % 2 = 0 then θ (m / 2) else θ' (m / 2))
      by_cases h0 : m % 2 = 0
      · rw [ite_eq_left h0] at hm' ⊢
        exact hθ _ s hm'
      · rw [ite_eq_right h0] at hm' ⊢
        exact hθ' _ s hm'
    · rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun n _ => ?_
      show (if (2 * n) % 2 = 0 then θ ((2 * n) / 2) else θ' ((2 * n) / 2)) = θ n
      rw [ite_eq_left (hev n).1, (hev n).2]
    · rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun n _ => ?_
      show (if (2 * n + 1) % 2 = 0 then θ ((2 * n + 1) / 2) else θ' ((2 * n + 1) / 2)) = θ' n
      rw [ite_eq_right (hod n).1, (hod n).2]

/-- **The context of the generic pair** (support; ledger S0.sorts): the variable `0` at `A` and
the variable `1` at `B`. -/
def genericPairCtx (A B : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun n => if n = 0 then some A else if n = 1 then some B else none

/-- **The generic pair's two variables are typed** (support; ledger S0.sorts). -/
theorem inT_genericPair (A B : CaseSort genSignature.Base) :
    InT genSignature (genericPairCtx A B) A (.var 0) ∧
      InT genSignature (genericPairCtx A B) B (.var 1) :=
  ⟨.var ⟨rfl, sortInhabited_gen A⟩, .var ⟨rfl, sortInhabited_gen B⟩⟩

/-- **The window of the generic pair holds every pair of values** (support; ledger S0.pres). -/
theorem jointWindow_genericPair_iff (x z : Term signature) :
    jointWindow (genericPairCtx A B) (pairTerm (.var 0) (.var 1)) x z ↔
      IsValue genSignature A x ∧ IsValue genSignature B z := by
  refine ⟨isValue_of_jointWindow (.pair (inT_genericPair A B).1 (inT_genericPair A B).2),
    fun ⟨hx, hz⟩ => instanceSet_pair_iff.mpr
      ⟨fun n => if n = 0 then x else if n = 1 then z else .var n, fun n s hn => ?_, rfl, rfl⟩⟩
  have hn' : (if n = 0 then some A else if n = 1 then some B else none) = some s := hn
  show IsValue genSignature s (if n = 0 then x else if n = 1 then z else .var n)
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at hn' ⊢
    cases hn'
    exact hx
  · rw [ite_eq_right h0] at hn' ⊢
    by_cases h1 : n = 1
    · rw [ite_eq_left h1] at hn' ⊢
      cases hn'
      exact hz
    · rw [ite_eq_right h1] at hn'
      cases hn'

/-- **Every joint pattern has the window of a pair of two patterns under one context** (support;
ledger S0.pres): a term of `T_{A × B}` is a pair `pair(P, Q)` of a term of `T_A` and one of `T_B`
under its own context, or a variable of sort `A × B`, whose window, every pair of values, is the
generic pair's. So a statement about the patterns `pair(P, Q)` is one about every joint pattern,
up to their windows. No choice. -/
theorem exists_pair_of_jointPattern (hW : InT genSignature Γ (.prod A B) W) :
    ∃ (Γ' : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ' A P ∧
      InT genSignature Γ' B Q ∧ ∀ x z, jointWindow Γ W x z ↔ jointWindow Γ' (pairTerm P Q) x z := by
  have hW' := hW
  unfold InT at hW'
  cases hW' with
  | @var v _ hv =>
      refine ⟨genericPairCtx A B, .var 0, .var 1, (inT_genericPair A B).1, (inT_genericPair A B).2,
        fun x z => ?_⟩
      rw [jointWindow_genericPair_iff]
      refine ⟨isValue_of_jointWindow hW, fun ⟨hx, hz⟩ => ?_⟩
      refine ⟨fun n => if n = v then pairTerm x z else
        match Γ n with
        | some τ => genValue τ
        | none => .var n, fun n s hn => ?_, ite_eq_left rfl⟩
      show IsValue genSignature s (if n = v then pairTerm x z else
        match Γ n with
        | some τ => genValue τ
        | none => .var n)
      by_cases hnv : n = v
      · rw [ite_eq_left hnv]
        rw [hnv, hv.1] at hn
        cases hn
        exact .pair hx hz
      · rw [ite_eq_right hnv, hn]
        exact isValue_genValue s
  | @pair _ _ P Q hP hQ => exact ⟨Γ, P, Q, hP, hQ, fun _ _ => Iff.rfl⟩

end JointWindows

/-! ## (J7) and (J1): covering, and rectangles -/

section CoverAndRectangles

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' : RawConstellation signature}

/-- **Two arrows that cover each other hit every window alike** (support; ledger S0.sequent; the
review of #533, item 2: "mutual PointCover preserves one/two hits for ANY window of pairs, not
just rectangles"): a star with a pair inside the window has it at a pair that a star of the other
relates, and two distinct stars at two pairs that two distinct stars of the other relate. For any
predicate on pairs; #526's `sameHitting_of_pointCover` is its case of a rectangle. No choice. -/
theorem sameHitsAt_of_pointCover (h : PointCover κ a b F F') (h' : PointCover κ a b F' F)
    (W : Term signature → Term signature → Prop) : SameHitsAt κ a b F F' W := by
  have one : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      HitOnce κ a b G W → HitOnce κ a b G' W :=
    fun hc ⟨k, x, z, hw, hr⟩ =>
      let ⟨k', hr'⟩ := hc.1 k x z hr
      ⟨k', x, z, hw, hr'⟩
  have two : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      HitTwice κ a b G W → HitTwice κ a b G' W :=
    fun hc ⟨k₁, k₂, hkk, ⟨x₁, z₁, hw₁, hr₁⟩, ⟨x₂, z₂, hw₂, hr₂⟩⟩ =>
      let ⟨j₁, j₂, hjj, g₁, g₂⟩ := hc.2 k₁ k₂ x₁ z₁ x₂ z₂ hkk hr₁ hr₂
      ⟨j₁, j₂, hjj, ⟨x₁, z₁, hw₁, g₁⟩, ⟨x₂, z₂, hw₂, g₂⟩⟩
  exact ⟨⟨one h, one h'⟩, ⟨two h, two h'⟩⟩

end CoverAndRectangles

end PairingContexts

open PairingContexts

/-- **(J7), proved: mutual point cover is sufficient** (generated; ledger G1.comp, given S0.*; the
statement `jointHittingOfPointCover`): two constellations that cover each other hit every window
alike (`PairingContexts.sameHitsAt_of_pointCover`), the windows of joint patterns among them. No
choice, and no `HMGU`. -/
theorem jointHittingOfPointCover_holds : jointHittingOfPointCover :=
  fun _ _ _ _ _ h h' _ _ _ _ Γ W _ => sameHitsAt_of_pointCover h h' (jointWindow Γ W)

/-- **(J1), proved: the invariant refines the rectangle invariant** (generated; ledger G1.comp,
given S0.*; the statement `jointHittingRefinesRectangles`): a rectangle of two typed patterns is
the window of a joint pattern (`PairingContexts.exists_jointPattern_of_rectangle`), at which the
two constellations hit alike. That the refinement is strict is
`Fixtures.fixtureJointHittingStrict_holds`, in `CaseTyped.PairingContextCalibration`. No choice,
and no `HMGU`. -/
theorem jointHittingRefinesRectangles_holds : jointHittingRefinesRectangles := by
  intro κ a b F F' hSJ A B ha hb ΓP P ΓQ Q hP hQ
  obtain ⟨Γ, W, hW, hiff⟩ := exists_jointPattern_of_rectangle hP hQ
  have conv : ∀ (G : RawConstellation signature) (k : Nat),
      StarHitsWindow κ a b G ΓP P ΓQ Q k ↔ StarHitsJointWindow κ a b G Γ W k := fun G k =>
    ⟨fun ⟨x, z, hx, hz, hr⟩ => ⟨x, z, (hiff x z).mpr ⟨hx, hz⟩, hr⟩,
      fun ⟨x, z, hw, hr⟩ => ⟨x, z, ((hiff x z).mp hw).1, ((hiff x z).mp hw).2, hr⟩⟩
  have once : ∀ G : RawConstellation signature,
      WindowHit κ a b G ΓP P ΓQ Q ↔ JointWindowHit κ a b G Γ W := fun G =>
    ⟨fun ⟨k, hk⟩ => ⟨k, (conv G k).mp hk⟩, fun ⟨k, hk⟩ => ⟨k, (conv G k).mpr hk⟩⟩
  have twice : ∀ G : RawConstellation signature,
      WindowHitTwice κ a b G ΓP P ΓQ Q ↔ JointWindowHitTwice κ a b G Γ W := fun G =>
    ⟨fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (conv G k).mp g, (conv G k').mp g'⟩,
      fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (conv G k).mpr g, (conv G k').mpr g'⟩⟩
  obtain ⟨h₁, h₂⟩ := hSJ A B ha hb Γ W hW
  exact ⟨(once F).trans (h₁.trans (once F').symm), (twice F).trans (h₂.trans (twice F').symm)⟩

namespace PairingContexts

/-! ## Windows in which any two pairs lie in one joint pattern

The crux of (J3) and (J4). The counting step carries hitting alike through a context window by
window (`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`, for any window), so it is enough
that the two arrows hit alike the pull-back of a joint pattern's window along a star of the
context. That pull-back is the set of common instances of two typed patterns, projected. It is
one typed pattern's window when the two have a most general unifier whose instances are the common
instances; no such unifier is used here. What is used is weaker and is enough: *any two pairs of
the pull-back lie in a typed joint pattern inside it* (`IsTwoPointPatternWindow`), namely the
anti-unifier of the two pairs with their witnesses (T1, `antiUnify`), whose instances are inside
each of the two patterns by minimality. And the capped hitting function on joint patterns decides
hitting alike at every such window, since "some star" is witnessed by one pair and "two distinct
stars" by two (`sameHitsAt_of_sameJointHitting`). So the invariant is not weakened, and no `HMGU`
enters. -/

section UnionWindows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {U A B C : CaseSort genSignature.Base} {p F F' h : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **A window in which any two pairs of values lie in one typed joint pattern inside it**
(support; ledger S0.pres; the review of #537, item 3: "any two typed points in a window lie in
ONE typed pattern window contained in it (including coincident points)"): for any two pairs of
values of `A` and `B` inside `W`, equal or not, some typed pattern of `T_{A × B}` has both in its
window, and its window lies inside `W`. The window of a joint pattern is one
(`isTwoPointPatternWindow_jointWindow`), and so are the pull-backs of such a window along a star
of a per-star arrow (`isTwoPointPatternWindow_transportLeft`,
`isTwoPointPatternWindow_transportRight`, `isTwoPointPatternWindow_pairTransportSnd`,
`isTwoPointPatternWindow_pairTransportFst`), which are not shown to be one joint pattern's
window.

*It is not the class of all unions of joint patterns' windows.* Every set of pairs of values is
such a union, of the windows of its closed pairs. By hand, not proved here: the anti-diagonal of
`2 × 2` is not in the class, the least general pattern through its two pairs being `pair(x, y)`,
whose window is all of `2 × 2`. -/
def IsTwoPointPatternWindow (A B : CaseSort genSignature.Base)
    (W : Term signature → Term signature → Prop) : Prop :=
  ∀ x₁ z₁ x₂ z₂, IsValue genSignature A x₁ → IsValue genSignature B z₁ →
    IsValue genSignature A x₂ → IsValue genSignature B z₂ → W x₁ z₁ → W x₂ z₂ →
    ∃ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T ∧
      jointWindow Γ T x₁ z₁ ∧ jointWindow Γ T x₂ z₂ ∧ ∀ x₀ z, jointWindow Γ T x₀ z → W x₀ z

/-- **The window of a typed joint pattern is such a window** (support; ledger S0.pres): the
pattern itself goes through any two of its pairs. -/
theorem isTwoPointPatternWindow_jointWindow {Γ : SortCtx genSignature} {T : Term signature}
    (hT : InT genSignature Γ (.prod A B) T) : IsTwoPointPatternWindow A B (jointWindow Γ T) :=
  fun _ _ _ _ _ _ _ _ h₁ h₂ => ⟨Γ, T, hT, h₁, h₂, fun _ _ h => h⟩

/-- **The capped hitting function on joint patterns decides hitting alike at every window with
the two-point property** (support; ledger S0.sequent): two per-star arrows `A → B` between
generated types with `SameJointHitting` hit alike every window of `IsTwoPointPatternWindow`. A
star inside the window has a
pair there, through which a joint pattern inside the window goes: the other arrow has a star
inside that pattern, so inside the window. Two distinct stars inside the window have two pairs
there, through both of which one joint pattern inside the window goes: the other arrow has two
distinct stars inside it. Stars relate values only (`StarRelates.isValue`). No choice. -/
theorem sameHitsAt_of_sameJointHitting (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F')
    (hSJ : SameJointHitting κ a b F F') (hW : IsTwoPointPatternWindow A B W) :
    SameHitsAt κ a b F F' W := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      (∀ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T →
        (JointWindowHit κ a b G Γ T → JointWindowHit κ a b G' Γ T) ∧
          (JointWindowHitTwice κ a b G Γ T → JointWindowHitTwice κ a b G' Γ T)) →
      (HitOnce κ a b G W → HitOnce κ a b G' W) ∧ (HitTwice κ a b G W → HitTwice κ a b G' W) := by
    intro G G' hG hGG
    constructor
    · rintro ⟨k, x₀, z, hw, hr⟩
      obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hG.shape
      obtain ⟨Γ, T, hT, h₁, -, hsub⟩ := hW x₀ z x₀ z hx₀ hz hx₀ hz hw hw
      obtain ⟨k', x', z', hi', hr'⟩ := (hGG Γ T hT).1 ⟨k, x₀, z, h₁, hr⟩
      exact ⟨k', x', z', hsub x' z' hi', hr'⟩
    · rintro ⟨k₁, k₂, hkk, ⟨x₁, z₁, hw₁, hr₁⟩, ⟨x₂, z₂, hw₂, hr₂⟩⟩
      obtain ⟨hx₁, hz₁⟩ := hr₁.isValue ha hb hG.shape
      obtain ⟨hx₂, hz₂⟩ := hr₂.isValue ha hb hG.shape
      obtain ⟨Γ, T, hT, h₁, h₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
      obtain ⟨j₁, j₂, hjj, ⟨y₁, w₁, i₁, r₁⟩, ⟨y₂, w₂, i₂, r₂⟩⟩ :=
        (hGG Γ T hT).2 ⟨k₁, k₂, hkk, ⟨x₁, z₁, h₁, hr₁⟩, ⟨x₂, z₂, h₂, hr₂⟩⟩
      exact ⟨j₁, j₂, hjj, ⟨y₁, w₁, hsub _ _ i₁, r₁⟩, ⟨y₂, w₂, hsub _ _ i₂, r₂⟩⟩
  have h₁ := key hF fun Γ T hT => ⟨(hSJ A B ha hb Γ T hT).1.mp, (hSJ A B ha hb Γ T hT).2.mp⟩
  have h₂ := key hF' fun Γ T hT => ⟨(hSJ A B ha hb Γ T hT).1.mpr, (hSJ A B ha hb Γ T hT).2.mpr⟩
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

/-- **The invariant on joint patterns and on the two-point windows compare: they are one**
(support;
ledger S0.sequent; the brief of this step: "If the invariant must instead be stated on a class of
windows that is closed under these pull-backs without unification, say so, state both, and prove
how they compare"): for per-star arrows `A → B` between generated types, having the same capped
hitting function on joint patterns is hitting alike every window of `IsTwoPointPatternWindow`. The
class is closed under the pull-backs along stars, with no unification; the invariant stays
`SameJointHitting`, as stated. -/
theorem sameJointHitting_iff_twoPointPatternWindows (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') :
    SameJointHitting κ a b F F' ↔
      ∀ W, IsTwoPointPatternWindow A B W → SameHitsAt κ a b F F' W := by
  refine ⟨fun hSJ W hW => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ hW,
    fun hall A' B' ha' hb' Γ T hT => ?_⟩
  obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
  obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
  exact hall _ (isTwoPointPatternWindow_jointWindow hT)

/-- **Minimality of the anti-unifier, under any context that types it** (support; ledger S0.pres):
if `antiUnify τ u v` is a term of `T_τ` under `Γ`, each of its closed instances under `Γ` is an
instance of every typed pattern of `T_τ` that has `u` and `v` as instances. #526's
`isAntiUnifier_antiUnify` proves it under the one context that `antiUnify_spec` builds; here the
anti-unifiers of several components are read under one context that types them all, which need
not be that one. Its proof is that theorem's, through `antiUnify_subst_eq`. No choice. -/
theorem instanceSet_of_antiUnify {τ : CaseSort genSignature.Base} {u v : Term signature}
    {Γ Δ : SortCtx genSignature} {t : Term signature}
    (hT : InT genSignature Γ τ (antiUnify τ u v)) (ht : InT genSignature Δ τ t)
    (hu : InstanceSet genSignature Δ t u) (hv : InstanceSet genSignature Δ t v)
    {w : Term signature} (hw : InstanceSet genSignature Γ (antiUnify τ u v) w) :
    InstanceSet genSignature Δ t w := by
  obtain ⟨α, hα, hαu⟩ := hu
  obtain ⟨β, hβ, hβv⟩ := hv
  obtain ⟨γ, hγ, rfl⟩ := hw
  obtain ⟨ζ, e⟩ : ∃ ζ : Nat → Term signature,
      Term.subst ζ t = Term.subst γ (antiUnify τ (Term.subst α t) (Term.subst β t)) :=
    ⟨_, antiUnify_subst_eq α β γ ht⟩
  rw [hαu, hβv] at e
  have hval : ∀ {y : Nat} {s : CaseSort genSignature.Base}, t.HasVar y → Δ y = some s →
      IsValue genSignature s (ζ y) := fun {y s} hy hs =>
    InTWith.subst_inv (V := Z2Var genSignature Δ) (V' := fun _ _ => False)
      (fun _ _ _ k₁ k₂ => Option.some.inj (k₁.1.symm.trans k₂.1)) ht (ζ := ζ)
      (by rw [e]; exact isValue_subst_of_closedSorted hγ hT) hy ⟨hs, sortInhabited_gen s⟩
  refine ⟨fun y => if y ∈ t.varList then ζ y else α y, fun y s hy => ?_, ?_⟩
  · show IsValue genSignature s (if y ∈ t.varList then ζ y else α y)
    by_cases hm : y ∈ t.varList
    · rw [ite_eq_left hm]
      exact hval (Term.hasVar_of_mem_varList hm) hy
    · rw [ite_eq_right hm]
      exact hα y s hy
  · rw [← e]
    exact Term.subst_congr_hasVar _ _ fun y hy => ite_eq_left (Term.mem_varList hy)

/-- **Minimality, for a pair of anti-unifiers under one context** (support; ledger S0.pres): if
the anti-unifiers of `u₁`, `v₁` at `s₁` and of `u₂`, `v₂` at `s₂` are typed under one context `Γ`,
then for every closed sorted `σ` for `Γ` the pair of their two instances is an instance of every
typed pattern of `T_{s₁ × s₂}` that has `pair(u₁, u₂)` and `pair(v₁, v₂)` as instances. The pair of
the two anti-unifiers is the anti-unifier of the two pairs (`antiUnify_pair`), the variables being
named by their sort and their disagreement. -/
theorem instanceSet_of_antiUnify_pair {s₁ s₂ : CaseSort genSignature.Base}
    {u₁ u₂ v₁ v₂ : Term signature} {Γ Δ : SortCtx genSignature} {t : Term signature}
    {σ : Nat → Term signature} (h₁ : InT genSignature Γ s₁ (antiUnify s₁ u₁ v₁))
    (h₂ : InT genSignature Γ s₂ (antiUnify s₂ u₂ v₂)) (ht : InT genSignature Δ (.prod s₁ s₂) t)
    (hu : InstanceSet genSignature Δ t (pairTerm u₁ u₂))
    (hv : InstanceSet genSignature Δ t (pairTerm v₁ v₂)) (hσ : ClosedSorted genSignature Γ σ) :
    InstanceSet genSignature Δ t
      (pairTerm (Term.subst σ (antiUnify s₁ u₁ v₁)) (Term.subst σ (antiUnify s₂ u₂ v₂))) := by
  refine instanceSet_of_antiUnify (τ := .prod s₁ s₂) (u := pairTerm u₁ u₂) (v := pairTerm v₁ v₂)
    (Γ := Γ) ?_ ht hu hv ?_
  · rw [antiUnify_pair]
    exact .pair h₁ h₂
  · rw [antiUnify_pair]
    exact ⟨σ, hσ, subst_pairTerm σ _ _⟩

/-- **The anti-unifiers of three pairs of values, under one context** (support; ledger S0.pres):
for values `x₁, x₂` of `s₀`, `y₁, y₂` of `s₁` and `z₁, z₂` of `s₂`, one sort context types the
three anti-unifiers, and two closed sorted substitutions for it send them to `x₁, y₁, z₁` and to
`x₂, y₂, z₂`. They are the components of the anti-unifier of the two triples at
`s₀ × (s₁ × s₂)` (`isAntiUnifier_antiUnify`, `antiUnify_pair`): a variable shared by two
components stands for one disagreement at one sort. This is what correlates the components of a
pulled-back pair with its witness. No choice. -/
theorem exists_antiUnifier_triple {s₀ s₁ s₂ : CaseSort genSignature.Base}
    {x₁ x₂ y₁ y₂ z₁ z₂ : Term signature} (hx₁ : IsValue genSignature s₀ x₁)
    (hx₂ : IsValue genSignature s₀ x₂) (hy₁ : IsValue genSignature s₁ y₁)
    (hy₂ : IsValue genSignature s₁ y₂) (hz₁ : IsValue genSignature s₂ z₁)
    (hz₂ : IsValue genSignature s₂ z₂) :
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ s₀ (antiUnify s₀ x₁ x₂) ∧ InT genSignature Γ s₁ (antiUnify s₁ y₁ y₂) ∧
      InT genSignature Γ s₂ (antiUnify s₂ z₁ z₂) ∧ ClosedSorted genSignature Γ θ ∧
      ClosedSorted genSignature Γ θ' ∧ Term.subst θ (antiUnify s₀ x₁ x₂) = x₁ ∧
      Term.subst θ (antiUnify s₁ y₁ y₂) = y₁ ∧ Term.subst θ (antiUnify s₂ z₁ z₂) = z₁ ∧
      Term.subst θ' (antiUnify s₀ x₁ x₂) = x₂ ∧ Term.subst θ' (antiUnify s₁ y₁ y₂) = y₂ ∧
      Term.subst θ' (antiUnify s₂ z₁ z₂) = z₂ := by
  obtain ⟨Γ, ⟨hM, -, -, -⟩, θ, θ', hθ, hθ', e, e', -, -⟩ :=
    isAntiUnifier_antiUnify (τ := .prod s₀ (.prod s₁ s₂)) (u := pairTerm x₁ (pairTerm y₁ z₁))
      (v := pairTerm x₂ (pairTerm y₂ z₂)) (.pair hx₁ (.pair hy₁ hz₁)) (.pair hx₂ (.pair hy₂ hz₂))
  rw [antiUnify_pair, antiUnify_pair] at hM e e'
  obtain ⟨h₀, h₁₂⟩ := InTWith.prod_pairTerm_inv hM
  obtain ⟨h₁, h₂⟩ := InTWith.prod_pairTerm_inv h₁₂
  rw [subst_pairTerm, subst_pairTerm] at e e'
  obtain ⟨a₀, a₁₂⟩ := pairTerm_inj e
  obtain ⟨a₁, a₂⟩ := pairTerm_inj a₁₂
  obtain ⟨b₀, b₁₂⟩ := pairTerm_inj e'
  obtain ⟨b₁, b₂⟩ := pairTerm_inj b₁₂
  exact ⟨Γ, θ, θ', h₀, h₁, h₂, hθ, hθ', a₀, a₁, a₂, b₀, b₁, b₂⟩

/-- **A star's relation is the window of the joint pattern of its two payloads** (support; ledger
S0.sequent; the product-context note, #58 record 7357204609, l. 37: "A star A → B is one pattern
of sort A × B"): for a star of a per-star arrow `A → B` between generated types, a typed pattern
of `T_{A × B}`, the pair of its guard and its output under a context that types the star, whose
window is the star's relation (`exists_typed_payloads`). -/
theorem exists_graph_pattern (ha : κ a = some A) (hb : κ b = some B) (hF : PerStarArrow κ a b F)
    {k : Nat} (hk : Occurs F k) :
    ∃ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T ∧
      ∀ x₀ z, StarRelates κ a b F k x₀ z ↔ jointWindow Γ T x₀ z := by
  obtain ⟨Γ, π, t, hπ, ht, hiff⟩ := exists_typed_payloads ha hb hF hk
  exact ⟨Γ, pairTerm π t, .pair hπ ht, fun x₀ z => (hiff x₀ z).trans instanceSet_pair_iff.symm⟩

/-- **The pull-back of a two-point window along a star of a left context is one** (support;
ledger S0.pres; the brief of this step: "a pulled-back window must again be a typed pattern's
instances"; what is proved is weaker, and enough): for a per-star `p : U → A` between generated
types and a window `W` at `U × B` of `IsTwoPointPatternWindow`, the window `transportLeft` of `W`
along the star `i` of `p`, the pairs `(y, z)` such that the star relates some `x₀` to `y` with
`(x₀, z)` inside `W`, is of `IsTwoPointPatternWindow` at `A × B`. Two of its pairs, with their
witnesses `x₁` and `x₂`: the pattern `pair(ℓ_A, ℓ_B)` of the anti-unifiers of the two `y` and of
the two `z`, under the context that also types the anti-unifier `ℓ_U` of the two witnesses
(`exists_antiUnifier_triple`). An instance of it comes with an instance of `ℓ_U`, which the star
relates to its first component and which lies with its second inside `W`, by minimality against
the star's own pattern and against a joint pattern through `(x₁, z₁)` and `(x₂, z₂)` inside `W`
(`instanceSet_of_antiUnify_pair`). No unification, no `HMGU` and no choice. -/
theorem isTwoPointPatternWindow_transportLeft (hx : κ x = some U) (ha : κ a = some A)
    (hp : PerStarArrow κ x a p) (i : Nat) (hW : IsTwoPointPatternWindow U B W) :
    IsTwoPointPatternWindow A B (transportLeft κ x a p i W) := by
  rintro y₁ z₁ y₂ z₂ hy₁ hz₁ hy₂ hz₂ ⟨x₁, hr₁, hw₁⟩ ⟨x₂, hr₂, hw₂⟩
  have hx₁ := (hr₁.isValue hx ha hp.shape).1
  have hx₂ := (hr₂.isValue hx ha hp.shape).1
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
  obtain ⟨Γᵢ, Tᵢ, hTᵢ, hgraph⟩ := exists_graph_pattern hx ha hp hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', -, a₁, a₂, -, b₁, b₂⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  refine ⟨ΓM, pairTerm (antiUnify A y₁ y₂) (antiUnify B z₁ z₂), .pair hM₁ hM₂,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₁, a₂⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₁, b₂⟩,
    fun y z hyz => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hyz
  exact ⟨Term.subst σ (antiUnify U x₁ x₂),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₀ hM₁ hTᵢ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ),
    hsub _ _ (instanceSet_of_antiUnify_pair hM₀ hM₂ hT₀ h₀₁ h₀₂ hσ)⟩

/-- **The pull-back of a two-point window along a star of a right context is one**
(support; ledger S0.pres): for a per-star `h : B → C` between generated types and a window `W` at
`A × C` of `IsTwoPointPatternWindow`, the window `transportRight` of `W` along the star `j` of
`h`, the pairs `(x₀, y)` such that the star relates `y` to some `z` with `(x₀, z)` inside `W`,
is of `IsTwoPointPatternWindow` at `A × B`. As on the left: for two of its pairs with their
witnesses `z₁` and `z₂`, the pattern `pair(ℓ_A, ℓ_B)` under the context that also types the
anti-unifier of the two witnesses. No unification, no `HMGU` and no choice. -/
theorem isTwoPointPatternWindow_transportRight (hb : κ b = some B) (hc : κ c = some C)
    (hh : PerStarArrow κ b c h) (j : Nat) (hW : IsTwoPointPatternWindow A C W) :
    IsTwoPointPatternWindow A B (transportRight κ b c h j W) := by
  rintro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ⟨z₁, hr₁, hw₁⟩ ⟨z₂, hr₂, hw₂⟩
  have hz₁ := (hr₁.isValue hb hc hh.shape).2
  have hz₂ := (hr₂.isValue hb hc hh.shape).2
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
  obtain ⟨Γⱼ, Tⱼ, hTⱼ, hgraph⟩ := exists_graph_pattern hb hc hh hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', a₀, a₁, -, b₀, b₁, -⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  refine ⟨ΓM, pairTerm (antiUnify A x₁ x₂) (antiUnify B y₁ y₂), .pair hM₀ hM₁,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₀, a₁⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₀, b₁⟩,
    fun x₀ y hxy => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hxy
  exact ⟨Term.subst σ (antiUnify C z₁ z₂),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₁ hM₂ hTⱼ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ),
    hsub _ _ (instanceSet_of_antiUnify_pair hM₀ hM₂ hT₀ h₀₁ h₀₂ hσ)⟩

/-- **The window of one pair is the window of a joint pattern** (support; ledger S0.pres): the
closed pattern `pair(x₀, z₀)`, where the pair is of values. So it is of
`IsTwoPointPatternWindow`. -/
theorem isTwoPointPatternWindow_pointWindow (A B : CaseSort genSignature.Base)
    (x₀ z₀ : Term signature) : IsTwoPointPatternWindow A B (pointWindow x₀ z₀) := by
  intro x₁ z₁ x₂ z₂ hx₁ hz₁ _ _ h₁ h₂
  obtain ⟨e₁, f₁⟩ := id h₁
  obtain ⟨e₂, f₂⟩ := id h₂
  have hv : IsValue genSignature (.prod A B) (pairTerm x₁ z₁) := .pair hx₁ hz₁
  refine ⟨fun _ => none, pairTerm x₁ z₁, isValue_iff_inT_none.mp hv,
    (instanceSet_value_iff hv).mpr rfl, (instanceSet_value_iff hv).mpr ?_, fun x' z' h' => ?_⟩
  · rw [e₂, f₂, e₁, f₁]
  · obtain ⟨hx', hz'⟩ := pairTerm_inj ((instanceSet_value_iff hv).mp h')
    exact ⟨hx'.trans e₁, hz'.trans f₁⟩

/-- **The window of one input is the window of a joint pattern** (support; ledger S0.pres): the
pattern `pair(x₀, y)`, `y` a variable of sort `B`, where the input is a value. So it is of
`IsTwoPointPatternWindow`. -/
theorem isTwoPointPatternWindow_inputWindow (A B : CaseSort genSignature.Base)
    (x₀ : Term signature) : IsTwoPointPatternWindow A B (inputWindow x₀) := by
  intro x₁ z₁ x₂ z₂ hx₁ hz₁ _ hz₂ h₁ h₂
  have e₁ : x₁ = x₀ := h₁
  have e₂ : x₂ = x₀ := h₂
  have hgen : ∀ z, IsValue genSignature B z →
      jointWindow (genericCtx B) (pairTerm x₁ (.var 0)) x₁ z := fun z hz => by
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen B) z).mpr hz
    exact instanceSet_pair_iff.mpr
      ⟨σ, hσ, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hx₁) σ, hσ0⟩
  refine ⟨genericCtx B, pairTerm x₁ (.var 0),
    .pair (InTWith.mono (fun _ _ k => k.elim) hx₁) (inT_genericPoint (sortInhabited_gen B)),
    hgen z₁ hz₁, ?_, fun x' z' h' => ?_⟩
  · rw [e₂, ← e₁]
    exact hgen z₂ hz₂
  · obtain ⟨σ, -, h1, -⟩ := instanceSet_pair_iff.mp h'
    show x' = x₀
    rw [← h1, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hx₁) σ, e₁]

end UnionWindows

end PairingContexts

/-- **(J2), proved: the invariant decides the pole** (generated; ledger G1.eqc, given S0.*; the
statement `jointHittingEquivC`): the pole's verdict on two per-star arrows is decided by their
hits at the windows of pairs and of inputs (`equivC_of_sameHitsAt_points`), which are windows of
joint patterns (`PairingContexts.isTwoPointPatternWindow_pointWindow`,
`PairingContexts.isTwoPointPatternWindow_inputWindow`), where `SameJointHitting` applies
(`PairingContexts.sameHitsAt_of_sameJointHitting`). It also follows from (J1) and T6. No
`HMGU`. -/
theorem jointHittingEquivC_holds : jointHittingEquivC :=
  fun _ _ _ A B ha hb _ _ hF hF' hSJ =>
    equivC_of_sameHitsAt_points ha hb hF hF'
      (fun x₀ z₀ => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ
        (isTwoPointPatternWindow_pointWindow A B x₀ z₀))
      (fun x₀ => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ
        (isTwoPointPatternWindow_inputWindow A B x₀))

/-- **(J3), proved: selected composition keeps the invariant, on each side** (generated; ledger
G1.comp, given S0.* and S1.wire; the statement `jointHittingSelected`). A selected composite is a
keyed join (`keyedJoin_of_selected`), and the counting step carries hitting alike through it,
window by window (`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`). The window of a
joint pattern, pulled back along a star of the context, has the two-point property
(`PairingContexts.isTwoPointPatternWindow_transportLeft`,
`PairingContexts.isTwoPointPatternWindow_transportRight`), where `SameJointHitting` applies
(`PairingContexts.sameHitsAt_of_sameJointHitting`). **No `HMGU`:** the pull-back is not shown to
be one typed pattern's window, which would take a most general unifier of two typed patterns; any
two of its pairs lie in a typed pattern inside it, their anti-unifier's (T1), and that is enough
for a count capped at two. For every selected execution of each side. -/
theorem jointHittingSelected_holds : jointHittingSelected := by
  intro κ a b A B ha hb F F' hF hF' hSJ
  have hall : ∀ W, IsTwoPointPatternWindow A B W → SameHitsAt κ a b F F' W :=
    fun W hW => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ hW
  refine ⟨fun x U p E E' hx hp hE hE' U' B' hx' hb' Γ W hW => ?_,
    fun c C h E E' hc hh hE hE' A' C' ha' hc' Γ W hW => ?_⟩
  · obtain rfl : U = U' := Option.some.inj (hx.symm.trans hx')
    obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected hx ha hb hp hF hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE'
    exact sameHitsAt_keyedJoin_left hk hk' (jointWindow Γ W) fun i =>
      hall _ (isTwoPointPatternWindow_transportLeft hx ha hp i
        (isTwoPointPatternWindow_jointWindow hW))
  · obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : C = C' := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected ha hb hc hF hh hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected ha hb hc hF' hh hE'
    exact sameHitsAt_keyedJoin_right hk hk' (jointWindow Γ W) fun j =>
      hall _ (isTwoPointPatternWindow_transportRight hb hc hh j
        (isTwoPointPatternWindow_jointWindow hW))

namespace PairingContexts

/-! ## Capped counts through a keyed correspondence

#526's counting step is proved for keyed joins (`hitOnce_keyedJoin_left` and its companions). Its
combinatorics is the same for a pairing, keyed by pairs of stars too; here it is stated once, with
no constellation: `H o` for "the star `o` of the result is inside the window", `K i k` for "the
star `k` of the arrow is inside the window pulled back along the star `i` of the fixed arrow". -/

section Capped

/-- **Capped counts through a keyed correspondence** (support; ledger S0.exec; the review of #533,
item 5: "The stronger logical factorization would parameterize the counting theorem over abstract
keyed joins"): let `key` send each `o` with `H o` to a pair `(i, k)` with `K i k`, injectively,
and onto the pairs with `K`. Then some `o` has `H` iff some pair has `K`; and two distinct `o`
have `H` iff some `i` has two distinct `k` with `K i k`, or two distinct `i` have each some `k`.
No choice: the indices are numbers. -/
theorem capped_of_keyed {H : Nat → Prop} {K : Nat → Nat → Prop} {key : Nat → Nat × Nat}
    (h₁ : ∀ o, H o → K (key o).1 (key o).2)
    (h₂ : ∀ o o', H o → H o' → key o = key o' → o = o')
    (h₃ : ∀ i k, K i k → ∃ o, H o ∧ key o = (i, k)) :
    ((∃ o, H o) ↔ ∃ i k, K i k) ∧
      ((∃ o o', o ≠ o' ∧ H o ∧ H o') ↔
        (∃ i k k', k ≠ k' ∧ K i k ∧ K i k') ∨ ∃ i i' k k', i ≠ i' ∧ K i k ∧ K i' k') := by
  refine ⟨⟨fun ⟨o, ho⟩ => ⟨_, _, h₁ o ho⟩, fun ⟨i, k, hik⟩ =>
    let ⟨o, ho, _⟩ := h₃ i k hik
    ⟨o, ho⟩⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨o, o', hoo, ho, ho'⟩
    by_cases hi : (key o).1 = (key o').1
    · refine .inl ⟨(key o).1, (key o).2, (key o').2,
        fun e => hoo (h₂ o o' ho ho' (Prod.ext hi e)), h₁ o ho, ?_⟩
      rw [hi]
      exact h₁ o' ho'
    · exact .inr ⟨(key o).1, (key o').1, (key o).2, (key o').2, hi, h₁ o ho, h₁ o' ho'⟩
  · rintro (⟨i, k, k', hkk, g, g'⟩ | ⟨i, i', k, k', hii, g, g'⟩)
    · obtain ⟨o, ho, e⟩ := h₃ i k g
      obtain ⟨o', ho', e'⟩ := h₃ i k' g'
      exact ⟨o, o', fun eo => hkk (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).2,
        ho, ho'⟩
    · obtain ⟨o, ho, e⟩ := h₃ i k g
      obtain ⟨o', ho', e'⟩ := h₃ i' k' g'
      exact ⟨o, o', fun eo => hii (Prod.mk.inj (e.symm.trans ((congrArg key eo).trans e'))).1,
        ho, ho'⟩

/-- **Two keyed correspondences over arrows that hit alike hit alike** (support; ledger S0.exec):
if, for each `i`, some `k` has `K i k` iff some has `K' i k`, and two distinct ones have iff two
have, then some `o` has `H` iff some has `H'`, and two distinct ones have iff two have
(`capped_of_keyed`, twice). "None, one, several" of a disjoint union over `i` is determined by
"none, one, several" of each part. -/
theorem sameCapped_of_keyed {H H' : Nat → Prop} {K K' : Nat → Nat → Prop}
    {key key' : Nat → Nat × Nat} (h₁ : ∀ o, H o → K (key o).1 (key o).2)
    (h₂ : ∀ o o', H o → H o' → key o = key o' → o = o')
    (h₃ : ∀ i k, K i k → ∃ o, H o ∧ key o = (i, k))
    (h₁' : ∀ o, H' o → K' (key' o).1 (key' o).2)
    (h₂' : ∀ o o', H' o → H' o' → key' o = key' o' → o = o')
    (h₃' : ∀ i k, K' i k → ∃ o, H' o ∧ key' o = (i, k))
    (hone : ∀ i, (∃ k, K i k) ↔ ∃ k, K' i k)
    (htwo : ∀ i, (∃ k k', k ≠ k' ∧ K i k ∧ K i k') ↔ ∃ k k', k ≠ k' ∧ K' i k ∧ K' i k') :
    ((∃ o, H o) ↔ ∃ o, H' o) ∧
      ((∃ o o', o ≠ o' ∧ H o ∧ H o') ↔ ∃ o o', o ≠ o' ∧ H' o ∧ H' o') := by
  obtain ⟨c₁, c₂⟩ := capped_of_keyed h₁ h₂ h₃
  obtain ⟨c₁', c₂'⟩ := capped_of_keyed h₁' h₂' h₃'
  refine ⟨c₁.trans (Iff.trans ⟨?_, ?_⟩ c₁'.symm), c₂.trans (Iff.trans ⟨?_, ?_⟩ c₂'.symm)⟩
  · exact fun ⟨i, hi⟩ => ⟨i, (hone i).mp hi⟩
  · exact fun ⟨i, hi⟩ => ⟨i, (hone i).mpr hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, i', k, k', hii, g, g'⟩)
    · exact .inl ⟨i, (htwo i).mp hi⟩
    · obtain ⟨j, gj⟩ := (hone i).mp ⟨k, g⟩
      obtain ⟨j', gj'⟩ := (hone i').mp ⟨k', g'⟩
      exact .inr ⟨i, i', j, j', hii, gj, gj'⟩
  · rintro (⟨i, hi⟩ | ⟨i, i', k, k', hii, g, g'⟩)
    · exact .inl ⟨i, (htwo i).mpr hi⟩
    · obtain ⟨j, gj⟩ := (hone i).mpr ⟨k, g⟩
      obtain ⟨j', gj'⟩ := (hone i').mpr ⟨k', g'⟩
      exact .inr ⟨i, i', j, j', hii, gj, gj'⟩

end Capped

/-! ## The selected pairing as a keyed pairing

The library types the two factors of a pairing at one pair of atoms under two assignments, and
keys the pairing's occurrences by compatible pairs of occurrences (`pairing_keys_perStar`). Here
both are read in one assignment, on the stars' relations (`StarRelates`), as `KeyedJoin` reads a
composite: `F : A → B` at `(a, b)`, `G : A → C` at `(a, c)` and the pairing at `(a, d)`, `d` an
atom of sort `B × C`. A location reads its assignment at its two atoms only
(`arrowLocation_arrowTyping`), and a pairing's cuts do not read their atom. -/

section KeyedPairings

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c d : Nat}
  {A B C : CaseSort genSignature.Base} {F F' G P P' : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **A per-star arrow, read at the fixed typing of its two sorts** (support; ledger S0.sequent):
`arrowLocation_arrowTyping`. -/
theorem perStarArrow_arrowTyping (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) : PerStarArrow (arrowTyping A B) 0 1 F :=
  ⟨hF.support, arrowLocation_arrowTyping ha hb ▸ hF.typed, hF.shape⟩

/-- **A per-star arrow at the fixed typing, read at any atoms of its two sorts** (support; ledger
S0.sequent): `arrowLocation_arrowTyping`. -/
theorem perStarArrow_of_arrowTyping (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow (arrowTyping A B) 0 1 F) : PerStarArrow κ a b F :=
  ⟨hF.support, (arrowLocation_arrowTyping ha hb).symm ▸ hF.typed, hF.shape⟩

/-- **The relation of the star at an occurrence, at the fixed typing** (support; ledger
S0.sequent): `StarRelates` at the index of an occurrence is the joint relation of its star
(`StarJointRel`), at the location of the fixed typing of the two sorts. The form in which the
library's keyed correspondences state a star's relation. -/
theorem starRelates_arrowTyping_iff (ha : κ a = some A) (hb : κ b = some B) (o : F.Occurrence)
    (x₀ z : Term signature) :
    StarRelates κ a b F o.val x₀ z ↔
      StarJointRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) [rootSite 1]
        (F.starAt o) (pairValues x₀ z) := by
  rw [← arrowLocation_arrowTyping ha hb]
  have ho : F o.val = some (F.starAt o) := (Option.some_get o.property).symm
  constructor
  · rintro ⟨s, hs, h⟩
    obtain rfl : s = F.starAt o := Option.some.inj (hs.symm.trans ho)
    exact h
  · exact fun h => ⟨_, ho, h⟩

/-- **`P` is the pairing of `F` and `G`, keyed by `key`** (support; ledger S0.exec; the review of
#527, item 6, for `pairing_keys_perStar`: "a provenance-keyed correspondence valid for per-star
factors (actual map, injection, coverage of compatible pairs, exact per-key joint relation)"):
each star `o` of `P` relates `x₀` to `w` exactly when `w = pair(e₁, e₂)` with the star `(key o).1`
of `F` relating `x₀` to `e₁` and the star `(key o).2` of `G` relating `x₀` to `e₂`; distinct stars
of `P` have distinct keys; and every pair of a star of `F` and a star of `G` that relate one input
is the key of a star of `P`. `KeyedJoin` for a pairing: it reads the stars' relations only, in
one assignment, and holds of the empty constellation when no two stars share an input. -/
def KeyedPairing (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (F G P : RawConstellation signature) (key : Nat → Nat × Nat) : Prop :=
  (∀ o, Occurs P o → ∀ x₀ w, StarRelates κ a d P o x₀ w ↔
      ∃ e₁ e₂, w = pairTerm e₁ e₂ ∧ StarRelates κ a b F (key o).1 x₀ e₁ ∧
        StarRelates κ a c G (key o).2 x₀ e₂) ∧
    (∀ o o', Occurs P o → Occurs P o' → key o = key o' → o = o') ∧
    ∀ k l x₀ e₁ e₂, StarRelates κ a b F k x₀ e₁ → StarRelates κ a c G l x₀ e₂ →
      ∃ o, Occurs P o ∧ key o = (k, l)

/-- **A selected pairing of per-star arrows is a per-star arrow and a keyed pairing** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this step, (J4): "Use #532's
SelectedPairingExecution, so that an empty factor is covered, with pairing_keys_perStar where both
factors have a star"): for per-star arrows `F : A → B`, at `(a, b)`, and `G : A → C`, at
`(a, c)`, between generated types, with or without a star, and an atom `d` of sort `B × C`, every
selected pairing `P` is a per-star arrow `A → B × C` at `(a, d)`, and the pairing of `F` and `G`
under some key.
- With a star in each, the selected pairings are the pairings (`selectedPairingExecution_iff`),
  which are per-star arrows (`pairing_execution_perStarArrow`) whose occurrences are keyed by the
  compatible pairs, with the pairs' joint relations (`pairing_keys_perStar`).
- With no star in one, the selected pairing is the empty constellation
  (`selectedPairingExecution_eq_empty`), and no two stars share an input.
Which case holds is decided classically. No `HMGU`. -/
theorem keyedPairing_of_selected (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hd : κ d = some (.prod B C)) (hF : PerStarArrow κ a b F) (hG : PerStarArrow κ a c G)
    (hP : SelectedPairingExecution a F G P) :
    PerStarArrow κ a d P ∧ ∃ key, KeyedPairing κ a b c d F G P key := by
  have hF₁ := perStarArrow_arrowTyping ha hb hF
  have hG₂ := perStarArrow_arrowTyping ha hc hG
  have hP₀ : SelectedPairingExecution 0 F G P := hP
  by_cases hne : (∃ k, Occurs F k) ∧ ∃ l, Occurs G l
  · obtain ⟨hFne, hGne⟩ := hne
    have hP' : PairingExecution 0 F G P :=
      (selectedPairingExecution_iff SortOracle.gen SortCode.gen sortInhabited_gen
        (κ₁ := arrowTyping A B) (κ₂ := arrowTyping A C) rfl rfl hF₁ hFne rfl rfl hG₂ hGne).mp hP₀
    obtain ⟨hPper, -⟩ := pairing_execution_perStarArrow SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hF₁ hFne rfl rfl hG₂ hGne (κ := arrowTyping A (.prod B C)) rfl rfl
      hP'
    obtain ⟨F₀, hF₀, hE⟩ := hP'
    obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar SortOracle.gen SortCode.gen
      sortInhabited_gen rfl rfl hF₁ hFne rfl rfl hG₂ hGne (κ := arrowTyping A (.prod B C)) rfl rfl
      hF₀ hE
    -- the relation of each star of the pairing, on the stars' relations
    have hstar : ∀ (o : P.Occurrence) (x₀ w : Term signature), StarRelates κ a d P o.val x₀ w ↔
        ∃ e₁ e₂, w = pairTerm e₁ e₂ ∧ StarRelates κ a b F (fw o).1.1.val x₀ e₁ ∧
          StarRelates κ a c G (fw o).1.2.val x₀ e₂ := fun o x₀ w => by
      rw [starRelates_arrowTyping_iff ha hd o, hrel o]
      constructor
      · rintro ⟨e₁, e₂, hw, h₁, h₂⟩
        exact ⟨e₁, e₂, hw, (starRelates_arrowTyping_iff ha hb _ _ _).mpr h₁,
          (starRelates_arrowTyping_iff ha hc _ _ _).mpr h₂⟩
      · rintro ⟨e₁, e₂, hw, h₁, h₂⟩
        exact ⟨e₁, e₂, hw, (starRelates_arrowTyping_iff ha hb _ _ _).mp h₁,
          (starRelates_arrowTyping_iff ha hc _ _ _).mp h₂⟩
    have hkey : ∀ {o : Nat} (ho : (P o).isSome = true),
        (if h : (P o).isSome = true then ((fw ⟨o, h⟩).1.1.val, (fw ⟨o, h⟩).1.2.val) else (0, 0)) =
          ((fw ⟨o, ho⟩).1.1.val, (fw ⟨o, ho⟩).1.2.val) := fun ho => dite_eq_left ho
    refine ⟨perStarArrow_of_arrowTyping ha hd hPper,
      fun o => if h : (P o).isSome = true then ((fw ⟨o, h⟩).1.1.val, (fw ⟨o, h⟩).1.2.val)
        else (0, 0),
      fun o ho x₀ w => ?_, fun o o' ho ho' e => ?_, fun k l x₀ e₁ e₂ hk hl => ?_⟩
    · dsimp only
      rw [hkey ho]
      exact hstar ⟨o, ho⟩ x₀ w
    · dsimp only at e
      rw [hkey ho, hkey ho'] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact congrArg Subtype.val (hinj (Subtype.ext (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂))))
    · have hko : (F k).isSome = true := hk.occurs
      have hlo : (G l).isSome = true := hl.occurs
      obtain ⟨o, ho⟩ := hsurj ⟨(⟨k, hko⟩, ⟨l, hlo⟩), pairValues x₀ (pairTerm e₁ e₂), e₁, e₂, rfl,
        (starRelates_arrowTyping_iff ha hb ⟨k, hko⟩ _ _).mp hk,
        (starRelates_arrowTyping_iff ha hc ⟨l, hlo⟩ _ _).mp hl⟩
      refine ⟨o.val, o.property, ?_⟩
      dsimp only
      rw [hkey o.property]
      show ((fw o).1.1.val, (fw o).1.2.val) = (k, l)
      rw [ho]
  · have hemp : (∀ k, ¬ Occurs F k) ∨ ∀ l, ¬ Occurs G l := by
      by_cases hF0 : ∃ k, Occurs F k
      · exact .inr fun l hl => hne ⟨hF0, l, hl⟩
      · exact .inl fun k hk => hF0 ⟨k, hk⟩
    obtain rfl := selectedPairingExecution_eq_empty hemp hP
    refine ⟨perStarArrow_emptyConstellation, fun _ => (0, 0),
      fun o ho => absurd ho (not_occurs_empty _ o), fun o _ ho => absurd ho (not_occurs_empty _ o),
      fun k l x₀ e₁ e₂ hk hl => ?_⟩
    rcases hemp with h | h
    · exact absurd hk.occurs (h k)
    · exact absurd hl.occurs (h l)

/-- **The window pulled back along a star of the fixed second factor of a pairing** (support;
ledger S0.sequent): `(x₀, e₁)` is inside when the star `l` of `G` relates `x₀` to some `e₂` with
`(x₀, pair(e₁, e₂))` inside `W`. A star of `F` has a pair inside it exactly when the star of
`⟨F, G⟩` keyed by it and by `l` has a pair inside `W` (`starHits_keyedPairing_fst`). -/
def pairTransportSnd (κ : Nat → Option (CaseSort genSignature.Base)) (a c : Nat)
    (G : RawConstellation signature) (l : Nat) (W : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun x₀ e₁ => ∃ e₂, StarRelates κ a c G l x₀ e₂ ∧ W x₀ (pairTerm e₁ e₂)

/-- **The window pulled back along a star of the fixed first factor of a pairing** (support;
ledger S0.sequent): `(x₀, e₂)` is inside when the star `k` of `G` relates `x₀` to some `e₁` with
`(x₀, pair(e₁, e₂))` inside `W`. For `⟨G, F⟩`, the hole on the right. -/
def pairTransportFst (κ : Nat → Option (CaseSort genSignature.Base)) (a c : Nat)
    (G : RawConstellation signature) (k : Nat) (W : Term signature → Term signature → Prop) :
    Term signature → Term signature → Prop :=
  fun x₀ e₂ => ∃ e₁, StarRelates κ a c G k x₀ e₁ ∧ W x₀ (pairTerm e₁ e₂)

/-- **The counting step for a pairing, the hole on the left, star by star** (support; ledger
S0.exec): in a keyed pairing `P` of `F` and `G`, a star `o` has a pair inside `W` iff its star of
`F` has a pair inside `W` pulled back along its star of `G`. For any window. -/
theorem starHits_keyedPairing_fst {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a b c d F G P key) {o : Nat} (ho : Occurs P o)
    (W : Term signature → Term signature → Prop) :
    StarHits κ a d P W o ↔ StarHits κ a b F (pairTransportSnd κ a c G (key o).2 W) (key o).1 := by
  constructor
  · rintro ⟨x₀, w, hW, hr⟩
    obtain ⟨e₁, e₂, rfl, hF, hG⟩ := (hk.1 o ho x₀ w).mp hr
    exact ⟨x₀, e₁, ⟨e₂, hG, hW⟩, hF⟩
  · rintro ⟨x₀, e₁, ⟨e₂, hG, hW⟩, hF⟩
    exact ⟨x₀, pairTerm e₁ e₂, hW, (hk.1 o ho x₀ _).mpr ⟨e₁, e₂, rfl, hF, hG⟩⟩

/-- **The counting step for a pairing, the hole on the right, star by star** (support; ledger
S0.exec): in a keyed pairing `P` of `G` and `F`, a star `o` has a pair inside `W` iff its star of
`F` has a pair inside `W` pulled back along its star of `G`. For any window. -/
theorem starHits_keyedPairing_snd {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a c b d G F P key) {o : Nat} (ho : Occurs P o)
    (W : Term signature → Term signature → Prop) :
    StarHits κ a d P W o ↔ StarHits κ a b F (pairTransportFst κ a c G (key o).1 W) (key o).2 := by
  constructor
  · rintro ⟨x₀, w, hW, hr⟩
    obtain ⟨e₁, e₂, rfl, hG, hF⟩ := (hk.1 o ho x₀ w).mp hr
    exact ⟨x₀, e₂, ⟨e₁, hG, hW⟩, hF⟩
  · rintro ⟨x₀, e₂, ⟨e₁, hG, hW⟩, hF⟩
    exact ⟨x₀, pairTerm e₁ e₂, hW, (hk.1 o ho x₀ _).mpr ⟨e₁, e₂, rfl, hG, hF⟩⟩

/-- **A star of `F` inside a window pulled back along a star of the second factor is keyed by a
star of the pairing** (support; ledger S0.exec), which has a pair inside the window. -/
theorem exists_starHits_keyedPairing_fst {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a b c d F G P key) {k l : Nat}
    (h : StarHits κ a b F (pairTransportSnd κ a c G l W) k) :
    ∃ o, Occurs P o ∧ key o = (k, l) ∧ StarHits κ a d P W o := by
  obtain ⟨x₀, e₁, ⟨e₂, hG, -⟩, hF⟩ := id h
  obtain ⟨o, ho, hko⟩ := hk.2.2 k l x₀ e₁ e₂ hF hG
  refine ⟨o, ho, hko, (starHits_keyedPairing_fst hk ho W).mpr ?_⟩
  rw [hko]
  exact h

/-- **A star of `F` inside a window pulled back along a star of the first factor is keyed by a
star of the pairing** (support; ledger S0.exec), which has a pair inside the window. -/
theorem exists_starHits_keyedPairing_snd {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a c b d G F P key) {k l : Nat}
    (h : StarHits κ a b F (pairTransportFst κ a c G k W) l) :
    ∃ o, Occurs P o ∧ key o = (k, l) ∧ StarHits κ a d P W o := by
  obtain ⟨x₀, e₂, ⟨e₁, hG, -⟩, hF⟩ := id h
  obtain ⟨o, ho, hko⟩ := hk.2.2 k l x₀ e₁ e₂ hG hF
  refine ⟨o, ho, hko, (starHits_keyedPairing_snd hk ho W).mpr ?_⟩
  rw [hko]
  exact h

/-- **Hitting alike passes through a pairing, the hole on the left** (support; ledger S0.exec):
if `F` and `F'` hit alike every pull-back of `W` along a star of `G`, then keyed pairings of `F`
with `G` and of `F'` with `G` hit `W` alike (`sameCapped_of_keyed`). For any window. Selected
pairings are keyed pairings (`keyedPairing_of_selected`). -/
theorem sameHitsAt_keyedPairing_fst {key key' : Nat → Nat × Nat}
    (hk : KeyedPairing κ a b c d F G P key) (hk' : KeyedPairing κ a b c d F' G P' key')
    (W : Term signature → Term signature → Prop)
    (hW : ∀ l, SameHitsAt κ a b F F' (pairTransportSnd κ a c G l W)) :
    SameHitsAt κ a d P P' W :=
  sameCapped_of_keyed (H := fun o => StarHits κ a d P W o)
    (K := fun l k => StarHits κ a b F (pairTransportSnd κ a c G l W) k)
    (key := fun o => ((key o).2, (key o).1)) (H' := fun o => StarHits κ a d P' W o)
    (K' := fun l k => StarHits κ a b F' (pairTransportSnd κ a c G l W) k)
    (key' := fun o => ((key' o).2, (key' o).1))
    (fun _ ho => (starHits_keyedPairing_fst hk ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk.2.1 o o' ho.occurs ho'.occurs
      (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)))
    (fun _ _ h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_fst hk h
      ⟨o, ho, Prod.ext (congrArg Prod.snd hko) (congrArg Prod.fst hko)⟩)
    (fun _ ho => (starHits_keyedPairing_fst hk' ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk'.2.1 o o' ho.occurs ho'.occurs
      (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)))
    (fun _ _ h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_fst hk' h
      ⟨o, ho, Prod.ext (congrArg Prod.snd hko) (congrArg Prod.fst hko)⟩)
    (fun l => (hW l).1) (fun l => (hW l).2)

/-- **Hitting alike passes through a pairing, the hole on the right** (support; ledger S0.exec):
if `F` and `F'` hit alike every pull-back of `W` along a star of `G`, then keyed pairings of `G`
with `F` and of `G` with `F'` hit `W` alike. For any window. -/
theorem sameHitsAt_keyedPairing_snd {key key' : Nat → Nat × Nat}
    (hk : KeyedPairing κ a c b d G F P key) (hk' : KeyedPairing κ a c b d G F' P' key')
    (W : Term signature → Term signature → Prop)
    (hW : ∀ k, SameHitsAt κ a b F F' (pairTransportFst κ a c G k W)) :
    SameHitsAt κ a d P P' W :=
  sameCapped_of_keyed (H := fun o => StarHits κ a d P W o)
    (K := fun k l => StarHits κ a b F (pairTransportFst κ a c G k W) l) (key := key)
    (H' := fun o => StarHits κ a d P' W o)
    (K' := fun k l => StarHits κ a b F' (pairTransportFst κ a c G k W) l) (key' := key')
    (fun _ ho => (starHits_keyedPairing_snd hk ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk.2.1 o o' ho.occurs ho'.occurs e)
    (fun _ _ h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_snd hk h
      ⟨o, ho, hko⟩)
    (fun _ ho => (starHits_keyedPairing_snd hk' ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk'.2.1 o o' ho.occurs ho'.occurs e)
    (fun _ _ h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_snd hk' h
      ⟨o, ho, hko⟩)
    (fun k => (hW k).1) (fun k => (hW k).2)

/-- **The counting step through a pairing whose fixed second factor has one star** (support;
ledger S0.exec): if the stars of `G` are all at index `0`, a keyed pairing of `F` and `G` has a
star, or two distinct stars, inside `W` iff `F` has inside `W` pulled back along that star
(`capped_of_keyed`, with no second star of the fixed factor). For any window. -/
theorem hit_keyedPairing_fst_oneStar {key : Nat → Nat × Nat}
    (hk : KeyedPairing κ a b c d F G P key)
    (hG0 : ∀ l x₀ e, StarRelates κ a c G l x₀ e → l = 0)
    (W : Term signature → Term signature → Prop) :
    (HitOnce κ a d P W ↔ HitOnce κ a b F (pairTransportSnd κ a c G 0 W)) ∧
      (HitTwice κ a d P W ↔ HitTwice κ a b F (pairTransportSnd κ a c G 0 W)) := by
  have h0 : ∀ {l k : Nat}, StarHits κ a b F (pairTransportSnd κ a c G l W) k → l = 0 :=
    fun ⟨_, _, ⟨_, hr, _⟩, _⟩ => hG0 _ _ _ hr
  obtain ⟨c₁, c₂⟩ := capped_of_keyed (H := fun o => StarHits κ a d P W o)
    (K := fun l k => StarHits κ a b F (pairTransportSnd κ a c G l W) k)
    (key := fun o => ((key o).2, (key o).1))
    (fun o ho => (starHits_keyedPairing_fst hk ho.occurs W).mp ho)
    (fun o o' ho ho' e => hk.2.1 o o' ho.occurs ho'.occurs
      (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)))
    (fun l k h =>
      let ⟨o, _, hko, ho⟩ := exists_starHits_keyedPairing_fst hk h
      ⟨o, ho, Prod.ext (congrArg Prod.snd hko) (congrArg Prod.fst hko)⟩)
  constructor
  · refine c₁.trans ⟨?_, fun ⟨k, hk0⟩ => ⟨0, k, hk0⟩⟩
    rintro ⟨l, k, hl⟩
    obtain rfl := h0 hl
    exact ⟨k, hl⟩
  · refine c₂.trans ⟨?_, fun ⟨k, k', hkk, g, g'⟩ => .inl ⟨0, k, k', hkk, g, g'⟩⟩
    rintro (⟨l, k, k', hkk, g, g'⟩ | ⟨l, l', k, k', hll, g, g'⟩)
    · obtain rfl := h0 g
      exact ⟨k, k', hkk, g, g'⟩
    · exact absurd ((h0 g).trans (h0 g').symm) hll

/-- **The pull-back of a two-point window along a star of a pairing's fixed second factor
is one** (support; ledger S0.pres): for a per-star `G : A → C` between generated types and a
window `W` at `A × (B × C)` of `IsTwoPointPatternWindow`, the window `pairTransportSnd` of `W` along
the star `l` of `G` is of `IsTwoPointPatternWindow` at `A × B`. Two of its pairs `(x₁, e₁)` and
`(x₂, e₁')`, with their witnesses in `C`: the pattern `pair(ℓ_A, ℓ_B)` of the anti-unifiers, under
the context that also types the anti-unifier `ℓ_C` of the two witnesses
(`exists_antiUnifier_triple`). An instance of it comes with an instance of `ℓ_C` that the star
relates its first component to, and with which it lies inside `W`, by minimality against the
star's pattern and against a joint pattern of `A × (B × C)` through the two triples inside `W`
(`instanceSet_of_antiUnify_pair`, twice nested). The input is shared between the two factors: the
one variable-sharing that a pairing adds, read here with no unification, no `HMGU` and no
choice. -/
theorem isTwoPointPatternWindow_pairTransportSnd (ha : κ a = some A) (hc : κ c = some C)
    (hG : PerStarArrow κ a c G) (l : Nat) (hW : IsTwoPointPatternWindow A (.prod B C) W) :
    IsTwoPointPatternWindow A B (pairTransportSnd κ a c G l W) := by
  rintro x₁ e₁ x₂ e₁' hx₁ he₁ hx₂ he₁' ⟨e₂, hr₁, hw₁⟩ ⟨e₂', hr₂, hw₂⟩
  have he₂ := (hr₁.isValue ha hc hG.shape).2
  have he₂' := (hr₂.isValue ha hc hG.shape).2
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ :=
    hW x₁ (pairTerm e₁ e₂) x₂ (pairTerm e₁' e₂') hx₁ (.pair he₁ he₂) hx₂ (.pair he₁' he₂') hw₁ hw₂
  obtain ⟨Γₗ, Tₗ, hTₗ, hgraph⟩ := exists_graph_pattern ha hc hG hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', a₀, a₁, -, b₀, b₁, -⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ he₁ he₁' he₂ he₂'
  refine ⟨ΓM, pairTerm (antiUnify A x₁ x₂) (antiUnify B e₁ e₁'), .pair hM₀ hM₁,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₀, a₁⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₀, b₁⟩,
    fun x₀ e hxe => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hxe
  refine ⟨Term.subst σ (antiUnify C e₂ e₂'),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₀ hM₂ hTₗ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ), hsub _ _ ?_⟩
  have h := instanceSet_of_antiUnify_pair (s₁ := A) (s₂ := .prod B C) (u₁ := x₁)
    (u₂ := pairTerm e₁ e₂) (v₁ := x₂) (v₂ := pairTerm e₁' e₂') (Γ := ΓM) hM₀
    (by rw [antiUnify_pair]; exact .pair hM₁ hM₂) hT₀ h₀₁ h₀₂ hσ
  rw [antiUnify_pair, subst_pairTerm] at h
  exact h

/-- **The pull-back of a two-point window along a star of a pairing's fixed first factor
is one** (support; ledger S0.pres): for a per-star `G : A → C` between generated types and a
window `W` at `A × (C × B)` of `IsTwoPointPatternWindow`, the window `pairTransportFst` of `W` along
the star `k` of `G` is of `IsTwoPointPatternWindow` at `A × B`. As for the second factor, the two
components of the product exchanged. No unification, no `HMGU` and no choice. -/
theorem isTwoPointPatternWindow_pairTransportFst (ha : κ a = some A) (hc : κ c = some C)
    (hG : PerStarArrow κ a c G) (k : Nat) (hW : IsTwoPointPatternWindow A (.prod C B) W) :
    IsTwoPointPatternWindow A B (pairTransportFst κ a c G k W) := by
  rintro x₁ e₂ x₂ e₂' hx₁ he₂ hx₂ he₂' ⟨e₁, hr₁, hw₁⟩ ⟨e₁', hr₂, hw₂⟩
  have he₁ := (hr₁.isValue ha hc hG.shape).2
  have he₁' := (hr₂.isValue ha hc hG.shape).2
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ :=
    hW x₁ (pairTerm e₁ e₂) x₂ (pairTerm e₁' e₂') hx₁ (.pair he₁ he₂) hx₂ (.pair he₁' he₂') hw₁ hw₂
  obtain ⟨Γₖ, Tₖ, hTₖ, hgraph⟩ := exists_graph_pattern ha hc hG hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', a₀, -, a₂, b₀, -, b₂⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ he₁ he₁' he₂ he₂'
  refine ⟨ΓM, pairTerm (antiUnify A x₁ x₂) (antiUnify B e₂ e₂'), .pair hM₀ hM₂,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₀, a₂⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₀, b₂⟩,
    fun x₀ e hxe => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hxe
  refine ⟨Term.subst σ (antiUnify C e₁ e₁'),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₀ hM₁ hTₖ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ), hsub _ _ ?_⟩
  have h := instanceSet_of_antiUnify_pair (s₁ := A) (s₂ := .prod C B) (u₁ := x₁)
    (u₂ := pairTerm e₁ e₂) (v₁ := x₂) (v₂ := pairTerm e₁' e₂') (Γ := ΓM) hM₀
    (by rw [antiUnify_pair]; exact .pair hM₁ hM₂) hT₀ h₀₁ h₀₂ hσ
  rw [antiUnify_pair, subst_pairTerm] at h
  exact h

end KeyedPairings

end PairingContexts

/-- **Existence, proved: selected pairings of per-star arrows exist under `HMGU`, and are per-star
arrows** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`selectedPairingsExist`): under `HMGU` one exists (`exists_selectedPairingExecution`, the two
factors read at the fixed typings of their sorts); and every selected pairing is a per-star arrow
and a keyed pairing (`PairingContexts.keyedPairing_of_selected`), whose relation pairs the
factors' relations on one input, each the union of its stars'
(`arrowRel_iff_exists_starRelates`). `HMGU` enters the first clause only. -/
theorem selectedPairingsExist_holds : selectedPairingsExist := by
  intro κ a b c d A B C ha hb hc hd F G hF hG
  refine ⟨fun hMGU => ?_, fun P hP => ?_⟩
  · exact exists_selectedPairingExecution hMGU SortOracle.gen SortCode.gen sortInhabited_gen
      (κ₁ := arrowTyping A B) (κ₂ := arrowTyping A C) (a := 0) (b := 1) rfl rfl
      (perStarArrow_arrowTyping ha hb hF) rfl rfl (perStarArrow_arrowTyping ha hc hG)
  · obtain ⟨hPp, key, hrel, -, honto⟩ := keyedPairing_of_selected ha hb hc hd hF hG hP
    refine ⟨hPp, fun x₀ w => ?_⟩
    rw [arrowRel_iff_exists_starRelates hPp.shape]
    constructor
    · rintro ⟨o, ho⟩
      obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ := (hrel o ho.occurs x₀ w).mp ho
      exact ⟨e₁, e₂, rfl, (arrowRel_iff_exists_starRelates hF.shape).mpr ⟨_, h₁⟩,
        (arrowRel_iff_exists_starRelates hG.shape).mpr ⟨_, h₂⟩⟩
    · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
      obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates hF.shape).mp h₁
      obtain ⟨l, hl⟩ := (arrowRel_iff_exists_starRelates hG.shape).mp h₂
      obtain ⟨o, ho, hko⟩ := honto k l x₀ e₁ e₂ hk hl
      refine ⟨o, (hrel o ho x₀ _).mpr ⟨e₁, e₂, rfl, ?_, ?_⟩⟩
      · rw [hko]
        exact hk
      · rw [hko]
        exact hl

/-- **(J4), proved: pairing with a fixed per-star arrow keeps the invariant, on each side**
(generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`jointHittingPairing`). A selected pairing is a keyed pairing, with or without stars
(`PairingContexts.keyedPairing_of_selected`), and the counting step carries hitting alike through
it, window by window (`PairingContexts.sameHitsAt_keyedPairing_fst`,
`PairingContexts.sameHitsAt_keyedPairing_snd`). The window of a joint pattern of `A × (B × C)`,
pulled back along a star of the fixed factor, has the two-point property at `A × B`
(`PairingContexts.isTwoPointPatternWindow_pairTransportSnd`,
`PairingContexts.isTwoPointPatternWindow_pairTransportFst`), where `SameJointHitting` applies. **No
`HMGU`**, as for (J3): the two factors of a pairing share their input, and the pull-back is the
set of common instances of two typed patterns, which is read two pairs at a time through
anti-unifiers. For every selected execution of each side. -/
theorem jointHittingPairing_holds : jointHittingPairing := by
  intro κ a b c d A B C ha hb hc F F' G hF hF' hG hSJ
  have hall : ∀ W, IsTwoPointPatternWindow A B W → SameHitsAt κ a b F F' W :=
    fun W hW => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ hW
  refine ⟨fun hd P P' hP hP' A' D ha' hd' Γ W hW => ?_,
    fun hd P P' hP hP' A' D ha' hd' Γ W hW => ?_⟩
  · obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : CaseSort.prod B C = D := Option.some.inj (hd.symm.trans hd')
    obtain ⟨-, key, hk⟩ := keyedPairing_of_selected ha hb hc hd hF hG hP
    obtain ⟨-, key', hk'⟩ := keyedPairing_of_selected ha hb hc hd hF' hG hP'
    exact sameHitsAt_keyedPairing_fst hk hk' (jointWindow Γ W) fun l =>
      hall _ (isTwoPointPatternWindow_pairTransportSnd ha hc hG l
        (isTwoPointPatternWindow_jointWindow hW))
  · obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : CaseSort.prod C B = D := Option.some.inj (hd.symm.trans hd')
    obtain ⟨-, key, hk⟩ := keyedPairing_of_selected ha hc hb hd hG hF hP
    obtain ⟨-, key', hk'⟩ := keyedPairing_of_selected ha hc hb hd hG hF' hP'
    exact sameHitsAt_keyedPairing_snd hk hk' (jointWindow Γ W) fun k =>
      hall _ (isTwoPointPatternWindow_pairTransportFst ha hc hG k
        (isTwoPointPatternWindow_jointWindow hW))

namespace PairingContexts

/-! ## (J5): the context that reads the count at a joint pattern

#532's separating context, with the diagonal replaced by any joint pattern `pair(P, Q)` of
`A × B`: the pairing with the identity, `⟨F, id⟩ : A → B × A`; the generic point
`[+i(⋆), −o(x)] : 1 → A` in front; the guard `[+i(pair(Q, P)), −o(⋆)] : B × A → 1` behind. Its
result is a per-star arrow `1 → 1` whose stars are keyed, one to one, by the stars of `F` that
hit the joint pattern. -/

section Reading

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b d : Nat}
  {A B D : CaseSort genSignature.Base} {F P₁ Q₁ E : RawConstellation signature}
  {Γ : SortCtx genSignature} {P Q T : Term signature}

/-- **The relation of the identity star** (support; ledger S0.sequent): `[+i(x), −o(x)]`, at an
atom of sort `A`, has its one star at `0`, which relates each value of `A` to itself and nothing
else (`starRelates_oneStarArrow_iff`). -/
theorem starRelates_identity_iff (ha : κ a = some A) {k : Nat} (x₀ e : Term signature) :
    StarRelates κ a a (oneStarArrow X X) k x₀ e ↔
      k = 0 ∧ IsValue genSignature A x₀ ∧ e = x₀ := by
  have hX : InT genSignature (genericCtx A) A X := inT_genericPoint (sortInhabited_gen A)
  rw [starRelates_oneStarArrow_iff ha ha hX hX]
  constructor
  · rintro ⟨hk, σ, hσ, rfl, rfl⟩
    exact ⟨hk, hσ 0 A (ite_eq_left rfl), rfl⟩
  · rintro ⟨hk, hx, rfl⟩
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen A) _).mpr hx
    exact ⟨hk, σ, hσ, hσ0, hσ0⟩

/-- **The relation of the generic point** (support; ledger S0.sequent): `[+i(⋆), −o(x)]`, from an
atom of sort `1` to one of sort `A`, has its one star at `0`, which relates `⋆` to every value of
`A` and nothing else. -/
theorem starRelates_genericPoint_iff (hu : κ u = some .one) (ha : κ a = some A) {k : Nat}
    (x₀ y : Term signature) :
    StarRelates κ u a (oneStarArrow unitTerm X) k x₀ y ↔
      k = 0 ∧ x₀ = unitTerm ∧ IsValue genSignature A y := by
  have hX : InT genSignature (genericCtx A) A X := inT_genericPoint (sortInhabited_gen A)
  rw [starRelates_oneStarArrow_iff hu ha InTWith.unit hX]
  constructor
  · rintro ⟨hk, σ, hσ, rfl, rfl⟩
    exact ⟨hk, subst_unitTerm σ, hσ 0 A (ite_eq_left rfl)⟩
  · rintro ⟨hk, rfl, hy⟩
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen A) y).mpr hy
    exact ⟨hk, σ, hσ, subst_unitTerm σ, hσ0⟩

/-- **The relation of a guard with output `⋆`** (support; ledger S0.sequent): `[+i(T), −o(⋆)]`,
from an atom of sort `D` to one of sort `1`, `T` a typed pattern of `T_D`, has its one star at
`0`, which relates each closed instance of `T` to `⋆` and nothing else. -/
theorem starRelates_guard_iff (hd : κ d = some D) (hu : κ u = some .one)
    (hT : InT genSignature Γ D T) {k : Nat} (y z : Term signature) :
    StarRelates κ d u (oneStarArrow T unitTerm) k y z ↔
      k = 0 ∧ InstanceSet genSignature Γ T y ∧ z = unitTerm := by
  rw [starRelates_oneStarArrow_iff hd hu hT InTWith.unit]
  constructor
  · rintro ⟨hk, σ, hσ, rfl, rfl⟩
    exact ⟨hk, ⟨σ, hσ, rfl⟩, subst_unitTerm σ⟩
  · rintro ⟨hk, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨hk, σ, hσ, rfl, subst_unitTerm σ⟩

/-- **The pieces of the reading context are per-star arrows** (support; ledger S0.sequent): the
identity at `(a, a)`, the generic point at `(u, a)`, and the guard `[+i(pair(Q, P)), −o(⋆)]` at
`(d, u)`, for `P` of `T_A` and `Q` of `T_B` under one context and `d` of sort `B × A`
(`perStarArrow_oneStarArrow`). -/
theorem perStarArrow_contextPieces (hu : κ u = some .one) (ha : κ a = some A)
    (hd : κ d = some (.prod B A)) (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q) :
    PerStarArrow κ a a (oneStarArrow X X) ∧ PerStarArrow κ u a (oneStarArrow unitTerm X) ∧
      PerStarArrow κ d u (oneStarArrow (pairTerm Q P) unitTerm) :=
  ⟨perStarArrow_oneStarArrow ha ha (inT_genericPoint (sortInhabited_gen A))
      (inT_genericPoint (sortInhabited_gen A)),
    perStarArrow_oneStarArrow hu ha InTWith.unit (inT_genericPoint (sortInhabited_gen A)),
    perStarArrow_oneStarArrow hd hu (.pair hQ hP) InTWith.unit⟩

/-- **The stars of the reading context's result are the stars of `F` that hit the joint pattern**
(generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this step, (J5): "For
every execution the composite has as many stars as F has stars hitting W"; the product-context
note, #58 record 7357204609, l. 40: "Each count is read by one context"): for a per-star arrow
`F : A → B` between generated types, typed patterns `P` of `T_A` and `Q` of `T_B` under one
context, an atom `u` of sort `1` and an atom `d` of sort `B × A`, every selected composite `E` of
(a selected composite of the generic point then a selected pairing of `F` with the identity) then
the guard `[+i(pair(Q, P)), −o(⋆)]` is a per-star arrow `1 → 1` that has a star relating `⋆` to
`⋆` iff some star of `F` hits `pair(P, Q)`, and two distinct such stars iff two distinct stars of
`F` hit it. The counting step, through the one star of each fixed arrow
(`hit_keyedJoin_right_oneStar`, `hit_keyedJoin_left_oneStar`, `hit_keyedPairing_fst_oneStar`):
the window `(⋆, ⋆)`, pulled back along the guard, the point and the identity, is the window of
`pair(P, Q)`. The pairing lists `(output, input)`, so the guard reads the pattern with its two
components exchanged. With or without stars in `F`; no `HMGU`. -/
theorem hits_pairingContext (hu : κ u = some .one) (ha : κ a = some A) (hb : κ b = some B)
    (hd : κ d = some (.prod B A)) (hF : PerStarArrow κ a b F) (hP : InT genSignature Γ A P)
    (hQ : InT genSignature Γ B Q) (hP₁ : SelectedPairingExecution a F (oneStarArrow X X) P₁)
    (hQ₁ : SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁)
    (hE : SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E) :
    PerStarArrow κ u u E ∧
      (HitOnce κ u u E (pointWindow unitTerm unitTerm) ↔
        JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
      (HitTwice κ u u E (pointWindow unitTerm unitTerm) ↔
        JointWindowHitTwice κ a b F Γ (pairTerm P Q)) := by
  obtain ⟨hid, hpt, hgd⟩ := perStarArrow_contextPieces hu ha hd hP hQ
  obtain ⟨hP₁p, keyP, hkP⟩ := keyedPairing_of_selected ha hb ha hd hF hid hP₁
  obtain ⟨hQ₁p, keyQ, hkQ⟩ := keyedJoin_of_selected hu ha hd hpt hP₁p hQ₁
  obtain ⟨hEp, keyE, hkE⟩ := keyedJoin_of_selected hu hd hu hQ₁p hgd hE
  obtain ⟨r₁, r₂⟩ := hit_keyedJoin_right_oneStar hkE
    (fun j _ _ hr => occurs_oneStarArrow.mp hr.occurs) (pointWindow unitTerm unitTerm)
  obtain ⟨l₁, l₂⟩ := hit_keyedJoin_left_oneStar hkQ
    (fun i _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (transportRight κ d u (oneStarArrow (pairTerm Q P) unitTerm) 0
      (pointWindow unitTerm unitTerm))
  obtain ⟨p₁, p₂⟩ := hit_keyedPairing_fst_oneStar hkP
    (fun l _ _ hr => occurs_oneStarArrow.mp hr.occurs)
    (transportLeft κ u a (oneStarArrow unitTerm X) 0
      (transportRight κ d u (oneStarArrow (pairTerm Q P) unitTerm) 0
        (pointWindow unitTerm unitTerm)))
  -- the window `(⋆, ⋆)`, pulled back along the three stars, is the joint pattern's
  have hwin : pairTransportSnd κ a a (oneStarArrow X X) 0
      (transportLeft κ u a (oneStarArrow unitTerm X) 0
        (transportRight κ d u (oneStarArrow (pairTerm Q P) unitTerm) 0
          (pointWindow unitTerm unitTerm))) = jointWindow Γ (pairTerm P Q) := by
    funext x₀ e₁
    refine propext ⟨?_, fun hw => ?_⟩
    · rintro ⟨e₂, hid', x₁, -, z, hgd', -, -⟩
      obtain ⟨-, -, rfl⟩ := (starRelates_identity_iff ha _ _).mp hid'
      obtain ⟨-, hinst, -⟩ := (starRelates_guard_iff hd hu (.pair hQ hP) _ _).mp hgd'
      obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hinst
      exact instanceSet_pair_iff.mpr ⟨σ, hσ, h2, h1⟩
    · obtain ⟨σ, hσ, h1, h2⟩ := instanceSet_pair_iff.mp hw
      have hx₀ : IsValue genSignature A x₀ := h1 ▸ isValue_subst_of_closedSorted hσ hP
      exact ⟨x₀, (starRelates_identity_iff ha _ _).mpr ⟨rfl, hx₀, rfl⟩, unitTerm,
        (starRelates_genericPoint_iff hu ha _ _).mpr ⟨rfl, rfl, hx₀⟩, unitTerm,
        (starRelates_guard_iff hd hu (.pair hQ hP) _ _).mpr
          ⟨rfl, instanceSet_pair_iff.mpr ⟨σ, hσ, h2, h1⟩, rfl⟩, rfl, rfl⟩
  rw [hwin] at p₁ p₂
  exact ⟨hEp, r₁.trans (l₁.trans p₁), r₂.trans (l₂.trans p₂)⟩

/-- **The reading context's three executions exist, with principal unifiers** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU): under `HMGU`, for a per-star arrow
`F : A → B` between generated types, with or without a star, a selected pairing of `F` with the
identity (`selectedPairingsExist_holds`), a selected composite of the generic point then it, and
a selected composite of that then the guard (`exists_selected_perStar`). `HMGU` enters here
only. -/
theorem exists_pairingContext (hMGU : HMGU) (hu : κ u = some .one) (ha : κ a = some A)
    (hb : κ b = some B) (hd : κ d = some (.prod B A)) (hF : PerStarArrow κ a b F)
    (hP : InT genSignature Γ A P) (hQ : InT genSignature Γ B Q) :
    ∃ P₁ Q₁ E, SelectedPairingExecution a F (oneStarArrow X X) P₁ ∧
      SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ ∧
      SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E := by
  obtain ⟨hid, hpt, hgd⟩ := perStarArrow_contextPieces hu ha hd hP hQ
  obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ a b a d A B A ha hb ha hd F _ hF hid
  obtain ⟨P₁, hP₁⟩ := hex hMGU
  obtain ⟨Q₁, hQ₁⟩ := exists_selected_perStar hMGU hu ha hd hpt (hall P₁ hP₁).1
  obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hu hd hu
    (keyedJoin_of_selected hu ha hd hpt (hall P₁ hP₁).1 hQ₁).1 hgd
  exact ⟨P₁, Q₁, E, hP₁, hQ₁, hE⟩

end Reading

end PairingContexts

/-- **(J5), proved: the context that reads the count at a joint pattern** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `jointWindowRead`): the three
pieces are per-star arrows (`PairingContexts.perStarArrow_contextPieces`); the stars of every
result are counted by `PairingContexts.hits_pairingContext`, every star of a per-star arrow
`1 → 1` lying in the window `(⋆, ⋆)` (`starHits_unit_iff`); the three verdicts are
`unit_arrow_cases`'s, an arrow with ill-shaped splits failing every test
(`not_psh_of_not_splitsWellShaped`); and the executions exist under `HMGU`
(`PairingContexts.exists_pairingContext`). The verdict "several" is the universe's split
condition, as in #526: no count of shadow classes is taken. -/
theorem jointWindowRead_holds : jointWindowRead := by
  intro κ u a b d A B hu ha hb hd F hF Γ P Q hP hQ
  obtain ⟨hid, hpt, hgd⟩ := perStarArrow_contextPieces hu ha hd hP hQ
  refine ⟨hid, hpt, hgd, fun P₁ Q₁ E hP₁ hQ₁ hE => ?_,
    fun hMGU => exists_pairingContext hMGU hu ha hb hd hF hP hQ⟩
  obtain ⟨hEp, h₁, h₂⟩ := hits_pairingContext hu ha hb hd hF hP hQ hP₁ hQ₁ hE
  obtain ⟨c₀, c₁, c₂⟩ := unit_arrow_cases hu hEp
  have occ₁ : (∃ o, Occurs E o) ↔ HitOnce κ u u E (pointWindow unitTerm unitTerm) :=
    ⟨fun ⟨o, ho⟩ => ⟨o, (starHits_unit_iff hu hEp).mpr ho⟩, fun ⟨o, ho⟩ => ⟨o, ho.occurs⟩⟩
  have occ₂ : (∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ↔
      HitTwice κ u u E (pointWindow unitTerm unitTerm) :=
    ⟨fun ⟨o, o', hoo, ho, ho'⟩ => ⟨o, o', hoo, (starHits_unit_iff hu hEp).mpr ho,
        (starHits_unit_iff hu hEp).mpr ho'⟩,
      fun ⟨o, o', hoo, ho, ho'⟩ => ⟨o, o', hoo, ho.occurs, ho'.occurs⟩⟩
  exact ⟨hEp, occ₁.trans h₁, occ₂.trans h₂, fun hno => c₀ fun h => hno (h₁.mp h),
    fun h hno => c₁ (h₁.mpr h) fun h' => hno (h₂.mp h'),
    fun h _ => not_psh_of_not_splitsWellShaped (c₂ (h₂.mpr h))⟩

/-- **(J5), proved: arrows that differ at a joint pattern are separated** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `jointHittingSeparation`).
- *The verdicts are told apart:* the stars of each result are counted by
  `PairingContexts.hits_pairingContext`, and two per-star arrows `1 → 1` that are `≃_c` have
  none, one or several stars alike (`sameHitsAt_unit_of_equivC`): the empty constellation passes
  a point test, an ill-split arrow passes none, and only a member is `≃_c` to a member.
- *Separation:* the two arrows differ at some typed pattern of `A × B` (classically), which has
  the window of a pair `pair(P, Q)` under one context
  (`PairingContexts.exists_pair_of_jointPattern`); results that were `≃_c` would make them hit
  it alike. Under `HMGU` results of both exist (`PairingContexts.exists_pairingContext`).
`HMGU` is a hypothesis of existence only. -/
theorem jointHittingSeparation_holds : jointHittingSeparation := by
  intro κ u a b d A B hu ha hb hd F F' hF hF'
  have key : ∀ (Γ : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q →
      ∀ P₁ Q₁ E P₁' Q₁' E', SelectedPairingExecution a F (oneStarArrow X X) P₁ →
        SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ →
        SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E →
        SelectedPairingExecution a F' (oneStarArrow X X) P₁' →
        SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁' Q₁' →
        SelectedCompositeExecution d Q₁' (oneStarArrow (pairTerm Q P) unitTerm) E' →
        EquivC (arrowLocation κ u u) E E' →
          (JointWindowHit κ a b F Γ (pairTerm P Q) ↔
            JointWindowHit κ a b F' Γ (pairTerm P Q)) ∧
          (JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
            JointWindowHitTwice κ a b F' Γ (pairTerm P Q)) := by
    intro Γ P Q hP hQ P₁ Q₁ E P₁' Q₁' E' hP₁ hQ₁ hE hP₁' hQ₁' hE' heq
    obtain ⟨hEp, h₁, h₂⟩ := hits_pairingContext hu ha hb hd hF hP hQ hP₁ hQ₁ hE
    obtain ⟨hEp', h₁', h₂'⟩ := hits_pairingContext hu ha hb hd hF' hP hQ hP₁' hQ₁' hE'
    obtain ⟨s₁, s₂⟩ := sameHitsAt_unit_of_equivC hu hEp hEp' heq
    exact ⟨h₁.symm.trans (s₁.trans h₁'), h₂.symm.trans (s₂.trans h₂')⟩
  refine ⟨key, fun hn => ?_⟩
  -- a joint pattern at which the two differ
  obtain ⟨A', hn⟩ := Classical.not_forall.mp hn
  obtain ⟨B', hn⟩ := Classical.not_forall.mp hn
  obtain ⟨ha', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hb', hn⟩ := Classical.not_imp.mp hn
  obtain ⟨Γ, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨W, hn⟩ := Classical.not_forall.mp hn
  obtain ⟨hW, hdiff⟩ := Classical.not_imp.mp hn
  obtain rfl : A' = A := Option.some.inj (ha'.symm.trans ha)
  obtain rfl : B' = B := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨Γ', P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
  have hfun : jointWindow Γ W = jointWindow Γ' (pairTerm P Q) :=
    funext fun x₀ => funext fun z => propext (hiff x₀ z)
  refine ⟨Γ', P, Q, hP, hQ, fun P₁ Q₁ E P₁' Q₁' E' hP₁ hQ₁ hE hP₁' hQ₁' hE' heq => hdiff ?_,
    fun hMGU => ?_⟩
  · show SameHitsAt κ a b F F' (jointWindow Γ W)
    rw [hfun]
    exact key Γ' P Q hP hQ P₁ Q₁ E P₁' Q₁' E' hP₁ hQ₁ hE hP₁' hQ₁' hE' heq
  · obtain ⟨P₁, Q₁, E, hP₁, hQ₁, hE⟩ := exists_pairingContext hMGU hu ha hb hd hF hP hQ
    obtain ⟨P₁', Q₁', E', hP₁', hQ₁', hE'⟩ := exists_pairingContext hMGU hu ha hb hd hF' hP hQ
    exact ⟨P₁, Q₁, E, P₁', Q₁', E', hP₁, hQ₁, hE, hP₁', hQ₁', hE'⟩

/-- **(J6), proved: the capped hitting function on joint patterns is the greatest relation inside
`≃_c` that selected composition and pairing with a fixed arrow keep** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `jointHittingGreatest`). Clause by
clause, with the hypotheses each takes:
1. inside `≃_c`: (J2), `jointHittingEquivC_holds`. None.
2. to 4. reflexive, symmetric, transitive: the invariant is two equivalences at each joint
   pattern. None, and no `HMGU` for transitivity, unlike `ContextEquiv`'s.
5. the four formers keep it: (J2) again; (J3), `jointHittingSelected_holds`, with the composites
   per-star arrows (`keyedJoin_of_selected`); (J4), `jointHittingPairing_holds`, with the pairings
   per-star arrows (`PairingContexts.keyedPairing_of_selected`). **None: no `HMGU`.**
6. greatest: a relation of that kind relates the two results of the reading context, by its
   pairing clause at the identity, then its two composition clauses; so they are `≃_c`, and (J5)
   applies at every joint pattern (`jointHittingSeparation_holds`,
   `PairingContexts.exists_pair_of_jointPattern`). **`HMGU`**, for the results to exist
   (`PairingContexts.exists_pairingContext`); **an atom of sort `1`** and **an atom of sort
   `B × A`**, where the context starts, ends and pairs.
7. it refines the rectangle invariant: (J1). None.

So only clause 6 takes a hypothesis. That some atom of a product sort is needed is shown at a
typing that has an atom of sort `1` and none of a product sort (`calNoProductAtom_greatest`, in
`CaseTyped.PairingContextCalibration`); that it must be of sort `B × A` is not shown. Whether
the atom of sort `1` is needed is not settled here. -/
theorem jointHittingGreatest_holds : jointHittingGreatest := by
  intro κ
  refine ⟨fun a b A B F F' ha hb hF hF' h => jointHittingEquivC_holds κ a b A B ha hb F F' hF hF' h,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩,
    fun _ _ _ _ h A B ha hb Γ W hW =>
      ⟨(h A B ha hb Γ W hW).1.symm, (h A B ha hb Γ W hW).2.symm⟩,
    fun _ _ _ _ _ h h' A B ha hb Γ W hW =>
      ⟨(h A B ha hb Γ W hW).1.trans (h' A B ha hb Γ W hW).1,
        (h A B ha hb Γ W hW).2.trans (h' A B ha hb Γ W hW).2⟩,
    ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun hMGU R hR u a b d A B F F' hu ha hb hd hF hF' h => ?_,
    fun a b F F' h => jointHittingRefinesRectangles_holds κ a b F F' h⟩
  · rintro a b F F' ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hSJ⟩
    exact jointHittingEquivC_holds κ a b A B ha hb F F' hF hF' hSJ
  · rintro x a b U p F F' E E' hx hp ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hSJ⟩ hE hE'
    exact ⟨⟨U, hx⟩, ⟨B, hb⟩, (keyedJoin_of_selected hx ha hb hp hF hE).1,
      (keyedJoin_of_selected hx ha hb hp hF' hE').1,
      (jointHittingSelected_holds κ a b A B ha hb F F' hF hF' hSJ).1 x U p E E' hx hp hE hE'⟩
  · rintro a b c C g F F' E E' hc hg ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hSJ⟩ hE hE'
    exact ⟨⟨A, ha⟩, ⟨C, hc⟩, (keyedJoin_of_selected ha hb hc hF hg hE).1,
      (keyedJoin_of_selected ha hb hc hF' hg hE').1,
      (jointHittingSelected_holds κ a b A B ha hb F F' hF hF' hSJ).2 c C g E E' hc hg hE hE'⟩
  · rintro a b c d B C G F F' P P' hb hc hd hG ⟨⟨A, ha⟩, -, hF, hF', hSJ⟩ hP hP'
    exact ⟨⟨A, ha⟩, ⟨_, hd⟩, (keyedPairing_of_selected ha hb hc hd hF hG hP).1,
      (keyedPairing_of_selected ha hb hc hd hF' hG hP').1,
      (jointHittingPairing_holds κ a b c d A B C ha hb hc F F' G hF hF' hG hSJ).1 hd P P' hP
        hP'⟩
  · rintro a b c d B C G F F' P P' hb hc hd hG ⟨⟨A, ha⟩, -, hF, hF', hSJ⟩ hP hP'
    exact ⟨⟨A, ha⟩, ⟨_, hd⟩, (keyedPairing_of_selected ha hc hb hd hG hF hP).1,
      (keyedPairing_of_selected ha hc hb hd hG hF' hP').1,
      (jointHittingPairing_holds κ a b c d A B C ha hb hc F F' G hF hF' hG hSJ).2 hd P P' hP
        hP'⟩
  · intro A' B' ha' hb' Γ W hW
    obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨Γ', P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
    have hfun : jointWindow Γ W = jointWindow Γ' (pairTerm P Q) :=
      funext fun x₀ => funext fun z => propext (hiff x₀ z)
    obtain ⟨hid, hpt, hgd⟩ := perStarArrow_contextPieces hu ha hd hP hQ
    obtain ⟨P₁, Q₁, E, hP₁, hQ₁, hE⟩ := exists_pairingContext hMGU hu ha hb hd hF hP hQ
    obtain ⟨P₁', Q₁', E', hP₁', hQ₁', hE'⟩ := exists_pairingContext hMGU hu ha hb hd hF' hP hQ
    have r₁ : R a d P₁ P₁' :=
      hR.2.1 a b a d B A (oneStarArrow X X) F F' P₁ P₁' hb ha hd hid h hP₁ hP₁'
    have r₂ : R u d Q₁ Q₁' :=
      hR.1.2.1 u a d .one (oneStarArrow unitTerm X) P₁ P₁' Q₁ Q₁' hu hpt r₁ hQ₁ hQ₁'
    have r₃ : R u u E E' :=
      hR.1.2.2 u d u .one (oneStarArrow (pairTerm Q P) unitTerm) Q₁ Q₁' E E' hu hgd r₂ hE hE'
    show SameHitsAt κ a b F F' (jointWindow Γ W)
    rw [hfun]
    exact (jointHittingSeparation_holds κ u a b d A B hu ha hb hd F F' hF hF').1 Γ' P Q hP hQ
      P₁ Q₁ E P₁' Q₁' E' hP₁ hQ₁ hE hP₁' hQ₁' hE' (hR.1.1 u u E E' r₃)

namespace PairingContexts

/-! ## The grammar of one-hole contexts

What a context sends an arrow to, former by former; a context plugged into a context; and the
two inductions on a context: a relation that the four formers keep is kept by every context, and
the capped hitting function on joint patterns is carried through every context. -/

section Grammar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' E E' : RawConstellation signature}

/-- **The hole sends an arrow to itself alone** (support; ledger S0.interface), by definition. -/
theorem Context.sends_hole : (Context.hole : Context κ a b a b).Sends F E ↔ E = F :=
  Iff.rfl

/-- **What a context wrapped in a composition in front sends an arrow to** (support; ledger
S0.interface), by definition: the selected composites of the fixed arrow then a result of the
inner context. -/
theorem Context.sends_compLeft {a' b' x : Nat} {U : CaseSort genSignature.Base}
    {p : RawConstellation signature} {hx : κ x = some U} {hp : PerStarArrow κ x a' p}
    {C : Context κ a b a' b'} :
    (Context.compLeft x U p hx hp C).Sends F E ↔
      ∃ E₁, C.Sends F E₁ ∧ SelectedCompositeExecution a' p E₁ E :=
  Iff.rfl

/-- **What a context wrapped in a composition behind sends an arrow to** (support; ledger
S0.interface), by definition. -/
theorem Context.sends_compRight {a' b' c : Nat} {V : CaseSort genSignature.Base}
    {h : RawConstellation signature} {hc : κ c = some V} {hh : PerStarArrow κ b' c h}
    {C : Context κ a b a' b'} :
    (Context.compRight c V h hc hh C).Sends F E ↔
      ∃ E₁, C.Sends F E₁ ∧ SelectedCompositeExecution b' E₁ h E :=
  Iff.rfl

/-- **What a context wrapped in a pairing, the hole on the left, sends an arrow to** (support;
ledger S0.interface), by definition. -/
theorem Context.sends_pairLeft {a' b' c d : Nat} {B' V : CaseSort genSignature.Base}
    {G : RawConstellation signature} {hb : κ b' = some B'} {hc : κ c = some V}
    {hd : κ d = some (.prod B' V)} {hG : PerStarArrow κ a' c G} {C : Context κ a b a' b'} :
    (Context.pairLeft c d B' V G hb hc hd hG C).Sends F E ↔
      ∃ E₁, C.Sends F E₁ ∧ SelectedPairingExecution a' E₁ G E :=
  Iff.rfl

/-- **What a context wrapped in a pairing, the hole on the right, sends an arrow to** (support;
ledger S0.interface), by definition. -/
theorem Context.sends_pairRight {a' b' c d : Nat} {B' V : CaseSort genSignature.Base}
    {G : RawConstellation signature} {hb : κ b' = some B'} {hc : κ c = some V}
    {hd : κ d = some (.prod V B')} {hG : PerStarArrow κ a' c G} {C : Context κ a b a' b'} :
    (Context.pairRight c d B' V G hb hc hd hG C).Sends F E ↔
      ∃ E₁, C.Sends F E₁ ∧ SelectedPairingExecution a' G E₁ E :=
  Iff.rfl

/-- **A context plugged into the hole of another** (support; ledger S0.interface): `C₀.comp C`
is `C` with `C₀` for its hole, so it applies `C₀` first. It has one hole, `C₀`'s. -/
def Context.comp {x y : Nat} (C₀ : Context κ a b x y) :
    {a' b' : Nat} → Context κ x y a' b' → Context κ a b a' b'
  | _, _, .hole => C₀
  | _, _, .compLeft x' U p hx hp C => .compLeft x' U p hx hp (C₀.comp C)
  | _, _, .compRight c V h hc hh C => .compRight c V h hc hh (C₀.comp C)
  | _, _, .pairLeft c d B' V G hb hc hd hG C => .pairLeft c d B' V G hb hc hd hG (C₀.comp C)
  | _, _, .pairRight c d B' V G hb hc hd hG C => .pairRight c d B' V G hb hc hd hG (C₀.comp C)

/-- **A context of a result is a context** (support; ledger S0.interface): if `C₀` sends `F` to
`E` and `C` sends `E` to `D`, then `C₀.comp C` sends `F` to `D`. By induction on `C`. So the
equivalence in every context is kept by each former with no rebracketing, and no `HMGU`. -/
theorem Context.sends_comp {x y : Nat} {C₀ : Context κ a b x y} (h₀ : C₀.Sends F E) :
    ∀ {a' b' : Nat} (C : Context κ x y a' b') {D : RawConstellation signature},
      C.Sends E D → (C₀.comp C).Sends F D := by
  intro a' b' C
  induction C with
  | hole =>
      intro D h
      have e : D = E := h
      rw [e]
      exact h₀
  | compLeft x' U p hx hp C ih =>
      rintro D ⟨E₁, h₁, hE⟩
      exact ⟨E₁, ih h₁, hE⟩
  | compRight c V h hc hh C ih =>
      rintro D ⟨E₁, h₁, hE⟩
      exact ⟨E₁, ih h₁, hE⟩
  | pairLeft c d B' V G hb hc hd hG C ih =>
      rintro D ⟨E₁, h₁, hE⟩
      exact ⟨E₁, ih h₁, hE⟩
  | pairRight c d B' V G hb hc hd hG C ih =>
      rintro D ⟨E₁, h₁, hE⟩
      exact ⟨E₁, ih h₁, hE⟩

/-- **A relation that the four formers keep is kept by every context** (support; ledger
S0.interface): if `R` is of `RespectedByFormers` and relates `F` and `F'` at `(a, b)`, it relates
every result of `F` and every result of `F'` in every context of the grammar. By induction on the
context, one clause of `RespectedByFormers` for each former. Nothing is asked of `F` and `F'`. -/
theorem Context.respected_of_sends
    {R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop}
    (hR : RespectedByFormers κ R) (h : R a b F F') :
    ∀ {a' b' : Nat} (C : Context κ a b a' b') {D D' : RawConstellation signature},
      C.Sends F D → C.Sends F' D' → R a' b' D D' := by
  intro a' b' C
  induction C with
  | hole =>
      intro D D' hD hD'
      have e : D = F := hD
      have e' : D' = F' := hD'
      rw [e, e']
      exact h
  | compLeft x' U p hx hp C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.2.1 _ _ _ U p E₁ E₁' D D' hx hp (ih h₁ h₁') hD hD'
  | compRight c V g hc hh C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.2.2 _ _ _ V g E₁ E₁' D D' hc hh (ih h₁ h₁') hD hD'
  | pairLeft c d B' V G hb hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.2.1 _ _ c d B' V G E₁ E₁' D D' hb hc hd hG (ih h₁ h₁') hD hD'
  | pairRight c d B' V G hb hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.2.2 _ _ c d B' V G E₁ E₁' D D' hb hc hd hG (ih h₁ h₁') hD hD'

/-- **The capped hitting function on joint patterns is carried through every context** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): for per-star arrows `F` and `F'` from `A` to
`B`, generated types, with `SameJointHitting`, every result of `F` and every result of `F'` in a
context of the grammar are per-star arrows between generated types with `SameJointHitting`. By
induction on the context: (J3) for a composition (`jointHittingSelected_holds`, with
`keyedJoin_of_selected`), (J4) for a pairing (`jointHittingPairing_holds`, with
`keyedPairing_of_selected`). Nested contexts, and contexts through an empty factor, are covered:
the induction asks nothing of the fixed arrows but their typing. No `HMGU`. -/
theorem Context.sameJointHitting_of_sends {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (hb : κ b = some B) (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F')
    (hSJ : SameJointHitting κ a b F F') :
    ∀ {a' b' : Nat} (C : Context κ a b a' b') {D D' : RawConstellation signature},
      C.Sends F D → C.Sends F' D' →
      ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' D ∧
        PerStarArrow κ a' b' D' ∧ SameJointHitting κ a' b' D D' := by
  intro a' b' C
  induction C with
  | hole =>
      intro D D' hD hD'
      have e : D = F := hD
      have e' : D' = F' := hD'
      rw [e, e']
      exact ⟨A, B, ha, hb, hF, hF', hSJ⟩
  | compLeft x' U p hx hp C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      obtain ⟨A', B', ha', hb', hE₁, hE₁', hS⟩ := ih h₁ h₁'
      exact ⟨U, B', hx, hb', (keyedJoin_of_selected hx ha' hb' hp hE₁ hD).1,
        (keyedJoin_of_selected hx ha' hb' hp hE₁' hD').1,
        (jointHittingSelected_holds κ _ _ A' B' ha' hb' E₁ E₁' hE₁ hE₁' hS).1 x' U p D D' hx hp
          hD hD'⟩
  | compRight c V g hc hh C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      obtain ⟨A', B', ha', hb', hE₁, hE₁', hS⟩ := ih h₁ h₁'
      exact ⟨A', V, ha', hc, (keyedJoin_of_selected ha' hb' hc hE₁ hh hD).1,
        (keyedJoin_of_selected ha' hb' hc hE₁' hh hD').1,
        (jointHittingSelected_holds κ _ _ A' B' ha' hb' E₁ E₁' hE₁ hE₁' hS).2 c V g D D' hc hh
          hD hD'⟩
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      obtain ⟨A', B', ha', hb', hE₁, hE₁', hS⟩ := ih h₁ h₁'
      exact ⟨A', .prod B'' V, ha', hd, (keyedPairing_of_selected ha' hb'' hc hd hE₁ hG hD).1,
        (keyedPairing_of_selected ha' hb'' hc hd hE₁' hG hD').1,
        (jointHittingPairing_holds κ _ _ c d A' B'' V ha' hb'' hc E₁ E₁' G hE₁ hE₁' hG hS).1 hd
          D D' hD hD'⟩
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      obtain ⟨A', B', ha', hb', hE₁, hE₁', hS⟩ := ih h₁ h₁'
      exact ⟨A', .prod V B'', ha', hd, (keyedPairing_of_selected ha' hc hb'' hd hG hE₁ hD).1,
        (keyedPairing_of_selected ha' hc hb'' hd hG hE₁' hD').1,
        (jointHittingPairing_holds κ _ _ c d A' B'' V ha' hb'' hc E₁ E₁' G hE₁ hE₁' hG hS).2 hd
          D D' hD hD'⟩

end Grammar

end PairingContexts

/-- **Soundness, proved: the capped hitting function on joint patterns gives equivalence in every
one-hole context with pairing** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire;
the statement `pairingContextSoundness`): the invariant is carried through every context
(`PairingContexts.Context.sameJointHitting_of_sends`), whose results are per-star arrows between
generated types, and it decides the pole (J2, `jointHittingEquivC_holds`). For every selected
execution at each former, at any depth. No `HMGU`. -/
theorem pairingContextSoundness_holds : pairingContextSoundness := by
  intro κ a b A B ha hb F F' hF hF' hSJ a' b' C E E' hE hE'
  obtain ⟨A', B', ha', hb', hEp, hEp', hS⟩ :=
    Context.sameJointHitting_of_sends ha hb hF hF' hSJ C hE hE'
  exact jointHittingEquivC_holds κ a' b' A' B' ha' hb' E E' hEp hEp' hS

/-- **Completeness, proved: equivalence in every one-hole context with pairing gives the capped
hitting function on joint patterns** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU; the statement `pairingContextCompleteness`): (J5)'s reading context is the context
`compRight` of the guard around `compLeft` of the generic point around `pairLeft` of the
identity around the hole. Under `HMGU` it sends each of the two arrows to a constellation
(`PairingContexts.exists_pairingContext`); the two are `≃_c` by hypothesis; so the two arrows hit
alike the joint pattern that the guard reads (`jointHittingSeparation_holds`), and every joint
pattern has the window of one that a guard reads
(`PairingContexts.exists_pair_of_jointPattern`). -/
theorem pairingContextCompleteness_holds : pairingContextCompleteness := by
  intro κ u a b d A B hu ha hb hd F F' hF hF' hMGU hPC A' B' ha' hb' Γ W hW
  obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
  obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨Γ', P, Q, hP, hQ, hiff⟩ := exists_pair_of_jointPattern hW
  have hfun : jointWindow Γ W = jointWindow Γ' (pairTerm P Q) :=
    funext fun x₀ => funext fun z => propext (hiff x₀ z)
  obtain ⟨hid, hpt, hgd⟩ := perStarArrow_contextPieces hu ha hd hP hQ
  obtain ⟨P₁, Q₁, E, hP₁, hQ₁, hE⟩ := exists_pairingContext hMGU hu ha hb hd hF hP hQ
  obtain ⟨P₁', Q₁', E', hP₁', hQ₁', hE'⟩ := exists_pairingContext hMGU hu ha hb hd hF' hP hQ
  have heq : EquivC (arrowLocation κ u u) E E' :=
    hPC u u (.compRight u .one _ hu hgd (.compLeft u .one _ hu hpt
      (.pairLeft a d B A _ hb ha hd hid .hole))) E E'
      (Context.sends_compRight.mpr ⟨Q₁, Context.sends_compLeft.mpr
        ⟨P₁, Context.sends_pairLeft.mpr ⟨F, rfl, hP₁⟩, hQ₁⟩, hE⟩)
      (Context.sends_compRight.mpr ⟨Q₁', Context.sends_compLeft.mpr
        ⟨P₁', Context.sends_pairLeft.mpr ⟨F', rfl, hP₁'⟩, hQ₁'⟩, hE'⟩)
  show SameHitsAt κ a b F F' (jointWindow Γ W)
  rw [hfun]
  exact (jointHittingSeparation_holds κ u a b d A B hu ha hb hd F F' hF hF').1 Γ' P Q hP hQ
    P₁ Q₁ E P₁' Q₁' E' hP₁ hQ₁ hE hP₁' hQ₁' hE' heq

/-- **The equivalence in one-hole contexts with pairing is the greatest relation inside `≃_c`
that the four formers keep, and the relation of (J6), proved** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the statement `pairingContextGreatest`). Clause by clause:
1. it is kept by the four formers: inside `≃_c` by the hole; and a context of a result of a
   former is a context (`PairingContexts.Context.sends_comp`). No hypothesis.
2. it contains every relation that they keep
   (`PairingContexts.Context.respected_of_sends`). No hypothesis.
3. it refines `ContextEquiv`: the hole, `compLeft`, `compRight`, and `compRight` around
   `compLeft` are its four clauses. No hypothesis.
4. on per-star arrows between generated types it is `SameJointHitting`:
   `pairingContextSoundness_holds`, with no hypothesis, and `pairingContextCompleteness_holds`,
   under `HMGU` with the two atoms.

So clauses 1 and 2 need no `HMGU`, where the composition-only `ContextEquiv` needs it to be kept
by composition (`contextEquiv_greatestCongruence`, clause 5): a grammar of every depth is closed
under plugging, and `ContextEquiv`'s three contexts are not. -/
theorem pairingContextGreatest_holds : pairingContextGreatest := by
  intro κ
  refine ⟨⟨⟨fun a b F F' h => h a b .hole F F' rfl rfl, ?_, ?_⟩, ?_, ?_⟩,
    fun R hR a b F F' h a' b' C E E' hE hE' =>
      hR.1.1 a' b' E E' (Context.respected_of_sends hR h C hE hE'),
    fun a b F F' h => ⟨h a b .hole F F' rfl rfl, ?_, ?_, ?_⟩,
    fun hMGU u a b d A B F F' hu ha hb hd hF hF' =>
      ⟨pairingContextCompleteness_holds κ u a b d A B hu ha hb hd F F' hF hF' hMGU,
        pairingContextSoundness_holds κ a b A B ha hb F F' hF hF'⟩⟩
  · intro x a b U p F F' E E' hx hp h hE hE' a' b' C D D' hD hD'
    exact h a' b' ((Context.compLeft x U p hx hp .hole).comp C) D D'
      (Context.sends_comp (Context.sends_compLeft.mpr ⟨F, Context.sends_hole.mpr rfl, hE⟩) C hD)
      (Context.sends_comp (Context.sends_compLeft.mpr ⟨F', Context.sends_hole.mpr rfl, hE'⟩) C hD')
  · intro a b c V g F F' E E' hc hg h hE hE' a' b' C D D' hD hD'
    exact h a' b' ((Context.compRight c V g hc hg .hole).comp C) D D'
      (Context.sends_comp (Context.sends_compRight.mpr ⟨F, Context.sends_hole.mpr rfl, hE⟩) C hD)
      (Context.sends_comp (Context.sends_compRight.mpr ⟨F', Context.sends_hole.mpr rfl, hE'⟩) C hD')
  · intro a b c d B V G F F' P P' hb hc hd hG h hP hP' a' b' C D D' hD hD'
    exact h a' b' ((Context.pairLeft c d B V G hb hc hd hG .hole).comp C) D D'
      (Context.sends_comp (Context.sends_pairLeft.mpr ⟨F, Context.sends_hole.mpr rfl, hP⟩) C hD)
      (Context.sends_comp (Context.sends_pairLeft.mpr ⟨F', Context.sends_hole.mpr rfl, hP'⟩) C hD')
  · intro a b c d B V G F F' P P' hb hc hd hG h hP hP' a' b' C D D' hD hD'
    exact h a' b' ((Context.pairRight c d B V G hb hc hd hG .hole).comp C) D D'
      (Context.sends_comp (Context.sends_pairRight.mpr ⟨F, Context.sends_hole.mpr rfl, hP⟩) C hD)
      (Context.sends_comp (Context.sends_pairRight.mpr ⟨F', Context.sends_hole.mpr rfl, hP'⟩) C hD')
  · intro x U hx p hp E E' hE hE'
    exact h x b (.compLeft x U p hx hp .hole) E E' (Context.sends_compLeft.mpr ⟨F, rfl, hE⟩)
      (Context.sends_compLeft.mpr ⟨F', rfl, hE'⟩)
  · intro c V hc g hg E E' hE hE'
    exact h a c (.compRight c V g hc hg .hole) E E' (Context.sends_compRight.mpr ⟨F, rfl, hE⟩)
      (Context.sends_compRight.mpr ⟨F', rfl, hE'⟩)
  · intro x c U V hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE'
    exact h x c (.compRight c V g hc hg (.compLeft x U p hx hp .hole)) E E'
      (Context.sends_compRight.mpr ⟨E₁, Context.sends_compLeft.mpr ⟨F, rfl, hE₁⟩, hE⟩)
      (Context.sends_compRight.mpr ⟨E₁', Context.sends_compLeft.mpr ⟨F', rfl, hE₁'⟩, hE'⟩)

namespace PairingContexts

/-! ## Completeness with closed endpoints, with no atom of sort `1`

#526's separating contexts start and end at `1`. Here they start at the arrow's own source sort
and end at its target sort, with closed endpoints: `[+i(c), −o(P)]`, once or twice, in front, and
`[+i(Q), −o(c')]` behind. Every star of the composite relates `c` to `c'` and nothing else, so it
is the empty constellation, R_c-shaped with one star, or ill-split. The pole is known to tell
"ill-split" from the other two at any generated types; "empty" from "R_c-shaped with a star" it
is known to tell at `1 → 1` only. So "none" against "one" is read with the point twice, where
"one" becomes ill-split too. -/

section ClosedEndpoints

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F E₁ E E' : RawConstellation signature}
  {ΓP ΓQ : SortCtx genSignature} {P Q c c' : Term signature} {dom : List (Term signature)}

/-- **The relation of a split of copies of one closed guard** (support; ledger S0.sequent): for a
list `dom` of copies of a closed value `c` of `A` and a typed pattern `P`, the star at `i` of
`{[+i(c), −o(P)]}`, one star for each copy, relates `c` to each closed instance of `P`, and
nothing else (`starRelates_groundSplit_iff`). With one copy it is `oneStarArrow c P`. -/
theorem starRelates_copies_iff (ha : κ a = some A) (hc : IsValue genSignature A c)
    (hdom : ∀ g ∈ dom, g = c) (hP : InT genSignature ΓP A P) {i : Nat} (x₀ y : Term signature) :
    StarRelates κ a a (groundSplit dom fun _ => P) i x₀ y ↔
      i < dom.length ∧ x₀ = c ∧ InstanceSet genSignature ΓP P y := by
  have hcT : InT genSignature ΓP A c := InTWith.mono (fun _ _ k => k.elim) hc
  have hcg := LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc)
  have hget : ∀ hi : i < dom.length, dom[i]? = some c := fun hi => by
    rw [List.getElem?_eq_getElem hi, hdom _ (List.getElem_mem hi)]
  constructor
  · intro h
    have hi : i < dom.length := occurs_groundSplit.mp h.occurs
    obtain ⟨σ, hσ, rfl, rfl⟩ := (starRelates_groundSplit_iff ha ha (hget hi) hcT hP x₀ y).mp h
    exact ⟨hi, hcg σ, σ, hσ, rfl⟩
  · rintro ⟨hi, hx, σ, hσ, rfl⟩
    exact (starRelates_groundSplit_iff ha ha (hget hi) hcT hP x₀ _).mpr
      ⟨σ, hσ, (hcg σ).trans hx.symm, rfl⟩

/-- **The relation of a guard with a closed output** (support; ledger S0.sequent):
`[+i(Q), −o(c')]`, at an atom of sort `B`, `Q` a typed pattern and `c'` a closed value of `B`,
has its one star at `0`, which relates each closed instance of `Q` to `c'` and nothing else. -/
theorem starRelates_closedOutput_iff (hb : κ b = some B) (hc' : IsValue genSignature B c')
    (hQ : InT genSignature ΓQ B Q) {j : Nat} (y z : Term signature) :
    StarRelates κ b b (oneStarArrow Q c') j y z ↔
      j = 0 ∧ InstanceSet genSignature ΓQ Q y ∧ z = c' := by
  have hcg := LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc')
  rw [starRelates_oneStarArrow_iff hb hb hQ (InTWith.mono (fun _ _ k => k.elim) hc')]
  constructor
  · rintro ⟨hj, σ, hσ, rfl, rfl⟩
    exact ⟨hj, ⟨σ, hσ, rfl⟩, hcg σ⟩
  · rintro ⟨hj, ⟨σ, hσ, rfl⟩, hz⟩
    exact ⟨hj, σ, hσ, rfl, (hcg σ).trans hz.symm⟩

/-- **The stars of a composite between closed endpoints are the stars of the arrow inside the
window, once for each copy of the point** (generated; ledger G1.comp, given S0.* and S1.wire; the
review of #533, item 10: "arbitrary closed endpoints"): for a per-star arrow `F : A → B` between
generated types, typed patterns `P` of `T_A` and `Q` of `T_B`, closed values `c` of `A` and `c'`
of `B`, and a nonempty list `dom` of copies of `c`, every selected composite `E` of (a selected
composite of `{[+i(c), −o(P)]}`, one star for each copy, then `F`) then `[+i(Q), −o(c')]` is a
per-star arrow `A → B`, and
- each of its stars relates `c` to `c'` and nothing else;
- it has a star iff some star of `F` hits the window of `P` and `Q`;
- with one copy, it has two distinct stars iff two distinct stars of `F` hit the window;
- with two copies or more, it has two distinct stars as soon as one star of `F` hits the window.

#526's `hits_between_oneStars` is the case of one copy at `1 → 1`. The counting step
(`hit_keyedJoin_right_oneStar`, `hitOnce_keyedJoin_left`, `hitTwice_keyedJoin_left`), for any
sorts of the endpoints. No `HMGU`. -/
theorem hits_closedEndpoints (ha : κ a = some A) (hb : κ b = some B)
    (hc : IsValue genSignature A c) (hc' : IsValue genSignature B c')
    (hdom : ∀ g ∈ dom, g = c) (hne : 0 < dom.length) (hP : InT genSignature ΓP A P)
    (hQ : InT genSignature ΓQ B Q) (hF : PerStarArrow κ a b F)
    (hE₁ : SelectedCompositeExecution a (groundSplit dom fun _ => P) F E₁)
    (hE : SelectedCompositeExecution b E₁ (oneStarArrow Q c') E) :
    PerStarArrow κ a b E ∧
      (∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c') ∧
      (HitOnce κ a b E (pointWindow c c') ↔ WindowHit κ a b F ΓP P ΓQ Q) ∧
      (dom.length = 1 →
        (HitTwice κ a b E (pointWindow c c') ↔ WindowHitTwice κ a b F ΓP P ΓQ Q)) ∧
      (2 ≤ dom.length → WindowHit κ a b F ΓP P ΓQ Q → HitTwice κ a b E (pointWindow c c')) := by
  have hp : PerStarArrow κ a a (groundSplit dom fun _ => P) :=
    perStarArrow_groundSplit ha ha fun g hg =>
      ⟨ΓP, hdom g hg ▸ InTWith.mono (fun _ _ k => k.elim) hc, hP⟩
  have hh : PerStarArrow κ b b (oneStarArrow Q c') :=
    perStarArrow_oneStarArrow hb hb hQ (InTWith.mono (fun _ _ k => k.elim) hc')
  obtain ⟨hE₁p, key₁, hk₁⟩ := keyedJoin_of_selected ha ha hb hp hF hE₁
  obtain ⟨hEp, key, hk⟩ := keyedJoin_of_selected ha hb hb hE₁p hh hE
  obtain ⟨r₁, r₂⟩ := hit_keyedJoin_right_oneStar hk
    (fun j _ _ hr => occurs_oneStarArrow.mp hr.occurs) (pointWindow c c')
  have l₁ := hitOnce_keyedJoin_left hk₁
    (transportRight κ b b (oneStarArrow Q c') 0 (pointWindow c c'))
  have l₂ := hitTwice_keyedJoin_left hk₁
    (transportRight κ b b (oneStarArrow Q c') 0 (pointWindow c c'))
  -- the window `(c, c')`, pulled back along the guard and a copy of the point
  have hstar : ∀ i k, StarHits κ a b F (transportLeft κ a a (groundSplit dom fun _ => P) i
      (transportRight κ b b (oneStarArrow Q c') 0 (pointWindow c c'))) k ↔
        i < dom.length ∧ StarHitsWindow κ a b F ΓP P ΓQ Q k := by
    intro i k
    constructor
    · rintro ⟨y, z, ⟨x₀, hpr, z', hhr, -, -⟩, hr⟩
      obtain ⟨hi, -, hy⟩ := (starRelates_copies_iff ha hc hdom hP x₀ y).mp hpr
      obtain ⟨-, hz, -⟩ := (starRelates_closedOutput_iff hb hc' hQ z z').mp hhr
      exact ⟨hi, y, z, hy, hz, hr⟩
    · rintro ⟨hi, y, z, hy, hz, hr⟩
      exact ⟨y, z, ⟨c, (starRelates_copies_iff ha hc hdom hP c y).mpr ⟨hi, rfl, hy⟩, c',
        (starRelates_closedOutput_iff hb hc' hQ z c').mpr ⟨rfl, hz, rfl⟩, rfl, rfl⟩, hr⟩
  refine ⟨hEp, fun o x₀ z hr => ?_, r₁.trans (l₁.trans ⟨?_, ?_⟩), fun h1 =>
    r₂.trans (l₂.trans ⟨?_, ?_⟩), fun h2 ⟨k, hk'⟩ => r₂.mpr (l₂.mpr (.inr ⟨0, 1, by decide,
      ⟨k, (hstar 0 k).mpr ⟨hne, hk'⟩⟩, ⟨k, (hstar 1 k).mpr ⟨h2, hk'⟩⟩⟩))⟩
  · obtain ⟨y', h₁, h₂⟩ := (hk.1 o hr.occurs x₀ z).mp hr
    obtain ⟨-, -, hz⟩ := (starRelates_closedOutput_iff hb hc' hQ y' z).mp h₂
    obtain ⟨y, h₃, -⟩ := (hk₁.1 _ h₁.occurs x₀ y').mp h₁
    exact ⟨((starRelates_copies_iff ha hc hdom hP x₀ y).mp h₃).2.1, hz⟩
  · rintro ⟨i, k, hik⟩
    exact ⟨k, ((hstar i k).mp hik).2⟩
  · rintro ⟨k, hk'⟩
    exact ⟨0, k, (hstar 0 k).mpr ⟨hne, hk'⟩⟩
  · rintro (⟨i, k, k', hkk, g, g'⟩ | ⟨i, i', hii, ⟨k, g⟩, ⟨k', g'⟩⟩)
    · exact ⟨k, k', hkk, ((hstar i k).mp g).2, ((hstar i k').mp g').2⟩
    · have hi := ((hstar i k).mp g).1
      have hi' := ((hstar i' k').mp g').1
      exact absurd (by omega : i = i') hii
  · rintro ⟨k, k', hkk, g, g'⟩
    exact .inl ⟨0, k, k', hkk, (hstar 0 k).mpr ⟨hne, g⟩, (hstar 0 k').mpr ⟨hne, g'⟩⟩

/-- **A per-star arrow all of whose stars relate one pair: empty, R_c-shaped with a star, or
ill-split** (support; ledger S0.sequent): if every star of a per-star arrow `E : A → B` between
generated types relates `c` to `c'` and nothing else, then with no star it is the empty
constellation; with exactly one it is R_c-shaped with a star (`rcShaped_of_no_overlap`); and with
two distinct stars its splits are ill-shaped, both relating `c`
(`not_splitsWellShaped_of_starRelates`). `unit_arrow_cases` at any sorts, where "one star" need
not be a member: the input `c` need not be the only value of `A`. -/
theorem pointed_arrow_cases (ha : κ a = some A) (hb : κ b = some B) (hE : PerStarArrow κ a b E)
    (hpt : ∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c') :
    (¬ HitOnce κ a b E (pointWindow c c') → E = emptyConstellation signature) ∧
      (HitOnce κ a b E (pointWindow c c') → ¬ HitTwice κ a b E (pointWindow c c') →
        RcShaped κ (arrowPlacement a b) E ∧ ∃ k, Occurs E k) ∧
      (HitTwice κ a b E (pointWindow c c') → ¬ SplitsWellShaped (arrowLocation κ a b) E) := by
  have hin : ∀ {o : Nat}, Occurs E o → StarHits κ a b E (pointWindow c c') o := fun {o} ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
    exact ⟨x₀, z, hpt o x₀ z hr, hr⟩
  refine ⟨fun hno => eq_emptyConstellation_of_forall_not_occurs fun k hk => hno ⟨k, hin hk⟩,
    fun ⟨o, ho⟩ hnot => ⟨rcShaped_of_no_overlap ha hb hE ⟨o, ho.occurs⟩
      fun k₁ k₂ _ _ _ hkk h₁ h₂ => hnot ⟨k₁, k₂, hkk, hin h₁.occurs, hin h₂.occurs⟩,
      o, ho.occurs⟩,
    fun ⟨o, o', hoo, ho, ho'⟩ => ?_⟩
  obtain ⟨x₁, z₁, -, h₁⟩ := id ho
  obtain ⟨x₂, z₂, -, h₂⟩ := id ho'
  rw [(hpt o x₁ z₁ h₁).1] at h₁
  rw [(hpt o' x₂ z₂ h₂).1] at h₂
  exact not_splitsWellShaped_of_starRelates ha hE hoo h₁ h₂

/-- **"Several" is told apart from "none" and from "one", at any generated types** (generated;
ledger G1.eqc, given S0.*): two per-star arrows `A → B` between generated types all of whose
stars relate one pair `(c, c')`, and that are `≃_c`, have two distinct stars alike. An arrow with
two is ill-split and passes no test; the empty constellation passes a point test
(`not_equivC_empty_of_not_splitsWellShaped`), and an R_c-shaped arrow with a star passes a graph
probe (`not_equivC_of_rcShaped_of_not_splitsWellShaped`). Nothing is concluded on "none" against
"one": that would ask the pole to tell the empty constellation from an R_c-shaped arrow with a
star. Classical. -/
theorem hitTwice_iff_of_equivC_pointed (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) (hE' : PerStarArrow κ a b E')
    (hpt : ∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c')
    (hpt' : ∀ o x₀ z, StarRelates κ a b E' o x₀ z → x₀ = c ∧ z = c')
    (heq : EquivC (arrowLocation κ a b) E E') :
    HitTwice κ a b E (pointWindow c c') ↔ HitTwice κ a b E' (pointWindow c c') := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      PerStarArrow κ a b G' → (∀ o x₀ z, StarRelates κ a b G o x₀ z → x₀ = c ∧ z = c') →
      (∀ o x₀ z, StarRelates κ a b G' o x₀ z → x₀ = c ∧ z = c') →
      EquivC (arrowLocation κ a b) G G' → HitTwice κ a b G (pointWindow c c') →
        HitTwice κ a b G' (pointWindow c c') := by
    intro G G' hG hG' hp hp' hGG h2
    have hill := (pointed_arrow_cases ha hb hG hp).2.2 h2
    obtain ⟨e', m', -⟩ := pointed_arrow_cases ha hb hG' hp'
    refine Classical.byContradiction fun hno => ?_
    by_cases h1' : HitOnce κ a b G' (pointWindow c c')
    · obtain ⟨hrc', hne'⟩ := m' h1' hno
      exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha hb hrc' hne' hill hGG.symm
    · have hG'e := e' h1'
      rw [hG'e] at hGG
      exact not_equivC_empty_of_not_splitsWellShaped ha hill hGG.symm
  exact ⟨key hE hE' hpt hpt' heq, key hE' hE hpt' hpt heq.symm⟩

/-- **With the point twice, "none" is told apart from "some", at any generated types**
(generated; ledger G1.eqc, given S0.*): two per-star arrows `A → B` between generated types that
are `≃_c`, all of whose stars relate one pair `(c, c')`, and each of which has two distinct stars
as soon as it has one, have a star alike: the one with a star is ill-split, and the empty
constellation is `≃_c` to no ill-split arrow (`not_equivC_empty_of_not_splitsWellShaped`).
Classical. -/
theorem hitOnce_iff_of_equivC_doubled (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) (hE' : PerStarArrow κ a b E')
    (hpt : ∀ o x₀ z, StarRelates κ a b E o x₀ z → x₀ = c ∧ z = c')
    (hpt' : ∀ o x₀ z, StarRelates κ a b E' o x₀ z → x₀ = c ∧ z = c')
    (hd : HitOnce κ a b E (pointWindow c c') → HitTwice κ a b E (pointWindow c c'))
    (hd' : HitOnce κ a b E' (pointWindow c c') → HitTwice κ a b E' (pointWindow c c'))
    (heq : EquivC (arrowLocation κ a b) E E') :
    HitOnce κ a b E (pointWindow c c') ↔ HitOnce κ a b E' (pointWindow c c') := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      PerStarArrow κ a b G' → (∀ o x₀ z, StarRelates κ a b G o x₀ z → x₀ = c ∧ z = c') →
      (∀ o x₀ z, StarRelates κ a b G' o x₀ z → x₀ = c ∧ z = c') →
      (HitOnce κ a b G (pointWindow c c') → HitTwice κ a b G (pointWindow c c')) →
      EquivC (arrowLocation κ a b) G G' → HitOnce κ a b G (pointWindow c c') →
        HitOnce κ a b G' (pointWindow c c') := by
    intro G G' hG hG' hp hp' hdG hGG h1
    have hill := (pointed_arrow_cases ha hb hG hp).2.2 (hdG h1)
    refine Classical.byContradiction fun hno => ?_
    have hG'e := (pointed_arrow_cases ha hb hG' hp').1 hno
    rw [hG'e] at hGG
    exact not_equivC_empty_of_not_splitsWellShaped ha hill hGG.symm
  exact ⟨key hE hE' hpt hpt' hd heq, key hE' hE hpt' hpt hd' heq.symm⟩

end ClosedEndpoints

end PairingContexts

/-- **Separation by the hitting function with closed endpoints, proved** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `hittingSeparationClosedEndpoints`): the
two arrows differ at a window of two typed patterns `P` and `Q` (classically). With `c` and `c'`
the generated types' values `genValue`, `h` is `[+i(Q), −o(c')]`.
- If they differ on "two distinct stars inside the window", `p` is `[+i(c), −o(P)]`: the
  composites have two distinct stars iff their arrows have two inside the window
  (`PairingContexts.hits_closedEndpoints`, one copy), and `≃_c` composites have two alike
  (`PairingContexts.hitTwice_iff_of_equivC_pointed`).
- Otherwise they differ on "some star inside the window", and `p` is that star twice: each
  composite has a star iff its arrow has one inside the window, and then has two; `≃_c`
  composites have a star alike (`PairingContexts.hitOnce_iff_of_equivC_doubled`).
Under `HMGU` the composites exist (`exists_selected_perStar`). No atom of sort `1` is used: the
contexts stand at the atoms `a` and `b` of the two arrows. -/
theorem hittingSeparationClosedEndpoints_holds : hittingSeparationClosedEndpoints := by
  intro κ a b A B ha hb F F' hF hF' hnSH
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
  have hc := isValue_genValue A'
  have hc' := isValue_genValue B'
  have hh : PerStarArrow κ b b (oneStarArrow Q (genValue B')) :=
    perStarArrow_oneStarArrow hb hb hQ (InTWith.mono (fun _ _ k => k.elim) hc')
  have hp : ∀ dom : List (Term signature), (∀ g ∈ dom, g = genValue A') →
      PerStarArrow κ a a (groundSplit dom fun _ => P) := fun dom hdom =>
    perStarArrow_groundSplit ha ha fun g hg =>
      ⟨ΓP, hdom g hg ▸ InTWith.mono (fun _ _ k => k.elim) hc, hP⟩
  have hex : ∀ dom : List (Term signature), (∀ g ∈ dom, g = genValue A') → HMGU →
      ∃ E₁ E₁' E E', SelectedCompositeExecution a (groundSplit dom fun _ => P) F E₁ ∧
        SelectedCompositeExecution a (groundSplit dom fun _ => P) F' E₁' ∧
        SelectedCompositeExecution b E₁ (oneStarArrow Q (genValue B')) E ∧
        SelectedCompositeExecution b E₁' (oneStarArrow Q (genValue B')) E' := by
    intro dom hdom hMGU
    obtain ⟨E₁, hE₁⟩ := exists_selected_perStar hMGU ha ha hb (hp dom hdom) hF
    obtain ⟨E₁', hE₁'⟩ := exists_selected_perStar hMGU ha ha hb (hp dom hdom) hF'
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha hb hb
      (keyedJoin_of_selected ha ha hb (hp dom hdom) hF hE₁).1 hh
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha hb hb
      (keyedJoin_of_selected ha ha hb (hp dom hdom) hF' hE₁').1 hh
    exact ⟨E₁, E₁', E, E', hE₁, hE₁', hE, hE'⟩
  have hdom1 : ∀ g ∈ [genValue A'], g = genValue A' := fun g hg => List.mem_singleton.mp hg
  have hdom2 : ∀ g ∈ [genValue A', genValue A'], g = genValue A' := fun g hg => by
    rcases List.mem_cons.mp hg with h | h
    · exact h
    · exact List.mem_singleton.mp h
  by_cases htw : WindowHitTwice κ a b F ΓP P ΓQ Q ↔ WindowHitTwice κ a b F' ΓP P ΓQ Q
  · -- they differ on "some star": the point twice
    refine ⟨groundSplit [genValue A', genValue A'] fun _ => P, oneStarArrow Q (genValue B'),
      hp _ hdom2, hh, fun E₁ E₁' E E' hE₁ hE₁' hE hE' heq => hdiff ⟨?_, htw⟩, hex _ hdom2⟩
    obtain ⟨hEp, hpt, o₁, -, d₂⟩ := PairingContexts.hits_closedEndpoints ha hb hc hc' hdom2
      (Nat.zero_lt_succ 1) hP hQ hF hE₁ hE
    obtain ⟨hEp', hpt', o₁', -, d₂'⟩ := PairingContexts.hits_closedEndpoints ha hb hc hc' hdom2
      (Nat.zero_lt_succ 1) hP hQ hF' hE₁' hE'
    exact o₁.symm.trans ((PairingContexts.hitOnce_iff_of_equivC_doubled ha hb hEp hEp' hpt hpt'
      (fun h => d₂ (Nat.le_refl 2) (o₁.mp h)) (fun h => d₂' (Nat.le_refl 2) (o₁'.mp h)) heq).trans
      o₁')
  · -- they differ on "two distinct stars": the point once
    refine ⟨groundSplit [genValue A'] fun _ => P, oneStarArrow Q (genValue B'), hp _ hdom1, hh,
      fun E₁ E₁' E E' hE₁ hE₁' hE hE' heq => htw ?_, hex _ hdom1⟩
    obtain ⟨hEp, hpt, -, t₂, -⟩ := PairingContexts.hits_closedEndpoints ha hb hc hc' hdom1
      (Nat.zero_lt_succ 0) hP hQ hF hE₁ hE
    obtain ⟨hEp', hpt', -, t₂', -⟩ := PairingContexts.hits_closedEndpoints ha hb hc hc' hdom1
      (Nat.zero_lt_succ 0) hP hQ hF' hE₁' hE'
    exact (t₂ rfl).symm.trans ((PairingContexts.hitTwice_iff_of_equivC_pointed ha hb hEp hEp'
      hpt hpt' heq).trans (t₂' rfl))

/-- **On all per-star arrows, context equivalence is the same capped hitting function, with no
atom of sort `1`, proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the
statement `contextEquivIffSameHittingClosedEndpoints`): (⇐) is T6
(`contextSoundnessHitting_holds`), with no `HMGU`. (⇒): two arrows without the same hitting
function are separated by a two-sided context at their own atoms
(`hittingSeparationClosedEndpoints_holds`), whose composites exist under `HMGU`, against the
two-sided clause of `ContextEquiv`. So #526's `contextEquiv_iff_sameHitting` holds without its
atom of sort `1`, and clause 9 of #533's `contextEquiv_greatestCongruence` takes `HMGU` alone. -/
theorem contextEquivIffSameHittingClosedEndpoints_holds :
    contextEquivIffSameHittingClosedEndpoints := by
  intro hMGU κ a b A B ha hb F F' hF hF'
  refine ⟨fun hce => Classical.byContradiction fun hn => ?_,
    contextSoundnessHitting_holds κ a b A B ha hb F F' hF hF'⟩
  obtain ⟨p, h, hp, hh, hsep, hex⟩ :=
    hittingSeparationClosedEndpoints_holds κ a b A B ha hb F F' hF hF' hn
  obtain ⟨E₁, E₁', E, E', hE₁, hE₁', hE, hE'⟩ := hex hMGU
  exact hsep E₁ E₁' E E' hE₁ hE₁' hE hE'
    (hce.2.2.2 a b A B ha hb p h hp hh E₁ E₁' E E' hE₁ hE₁' hE hE')

end TranscendentalSyntax.MLL.CaseTyped
