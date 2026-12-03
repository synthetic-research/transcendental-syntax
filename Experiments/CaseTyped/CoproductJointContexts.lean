import Experiments.CaseTyped.CoproductContextProofs
import Experiments.CaseTyped.PairingContextProofs

/-!
# R_c⁺: the copairing against the capped hitting function on joint patterns, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module puts #534's copairing (`CaseTyped.Coproducts`,
`CaseTyped.CoproductContexts`) against #537's invariant for contexts with pairing
(`SameJointHitting`, `CaseTyped.PairingContexts`), after the review of #537 (review 6169025961),
item 9. It is a statement-first specification, as those two modules are: every target as a
`def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.CoproductJointContextProofs`; each docstring names its proof. The module was written
in two parts, each stated before its own proof and the second not changing the code of the
first: the interpolation lemma with (a′) to (c′), all proved, none found false; and the
restrictions of a copairing of restrictions, which is to be proved. No statement of #534 or of
#537 is changed, and every declaration here is in the namespace `CoproductJointContexts`.

**The question.** #534 proves that the copairing respects and reflects the capped hitting
function on rectangles (`SameHitting`), with no `HMGU`: a copairing is the tagged sum of its
operands (`CoproductContexts.TaggedJoin`), and the stars of a copairing inside *any* window are
those of `f` inside its restriction to `inl` together with those of `g` inside its restriction
to `inr` (`CoproductContexts.sameHitsAt_taggedJoin`). Typed patterns enter that proof in one
lemma: a rectangle at `B + C`, restricted to a summand, is a rectangle there. #537's invariant
reads all typed patterns of the product sort, and its windows are closed under pull-backs in the
weaker sense that any two of their pairs lie in one typed pattern inside them
(`PairingContexts.IsTwoPointPatternWindow`). The review: "test coproduct tagging (#534) against
the joint-window invariant: tagged restrictions of joint patterns need a typed
interpolation/closure lemma, then the existing arbitrary-window tagged counting should apply."

**What it states.** None is proved here; all are proved in
`CaseTyped.CoproductJointContextProofs`. The letters are #534's: `f, f' : B → A`,
`g, g' : C → A`, and copairings `F, F' : B + C → A`.
- *The interpolation lemma* `summandInterpolation`: the window of a typed joint pattern of
  `(B + C) × A`, restricted to the inputs under one tag (`CoproductContexts.summandWindow`), has
  the two-point property at `B × A`, or at `C × A`. `summandWindowClosure`: so the class of
  windows with the two-point property is closed under the restriction to a summand.
- (a′) `copairSameJointHitting`: a copairing of `f` and `g` and a copairing of `f'` and `g'`
  have the same capped hitting function on joint patterns iff `f` and `f'` have, and `g` and `g'`
  have. No `HMGU`, and no split condition.
- (b′) `copairPairingContextEquiv`: so the copairing respects equivalence in every one-hole
  context with pairing (`PairingContextEquiv`), at a typing for each of the three arrows: from the
  operands' invariant with no `HMGU`, and from their equivalence in every context under `HMGU`,
  with an atom of a product sort in each operand's typing and no atom of sort `1`.
  `copairPairingContextEquivReflects` is its converse, under `HMGU` with an atom of a product
  sort in the copairing's typing.
- (c′) `copairBetaJointHitting`: every selected composite of an injection then a copairing has
  the capped hitting function on joint patterns of the corresponding operand, for every
  execution; `copairBetaPairingContext`: so it is equivalent to that operand in every one-hole
  context with pairing, with no `HMGU`. That the composites exist under `HMGU` is #534's
  `CoproductContexts.copairBetaExists`.
- *The restrictions of a copairing of restrictions* `copairRestrictionsPairingContext`: for
  an arrow `h : B + C → A` and a copairing `F` of its two restrictions, every selected
  composite of an injection then `h` is equivalent, in every one-hole context with pairing,
  to every selected composite of that injection then `F`. No `HMGU`.

**What transfers by inclusion, and what does not.** `PairingContextEquiv` lies inside
`ContextEquiv` (#537's `pairingContextGreatest`, clause 3).
- *η.* #534's failure of η up to `ContextEquiv`, under `HMGU`, at the fixture `2 → 1`
  (`CoproductContexts.copairEtaNotContextual`, proved in
  `CaseTyped.CoproductContextCalibration`), is a failure up to `PairingContextEquiv`: an
  arrow and a copairing of its two restrictions that are `≃_c` and not context-equivalent
  are not equivalent in every one-hole context with pairing.
- *The mediating arrow's uniqueness.* Its failure
  (`CoproductContexts.copairMediatorNotUnique`) does not transfer by inclusion alone: it
  asks for two arrows whose composites with each injection are equivalent, and that is more
  to ask of the finer relation. That half is stated here, for any arrow
  (`copairRestrictionsPairingContext`). With #534's fixture, where the arrow and the
  copairing of its restrictions are not context-equivalent, the failure then holds up to
  `PairingContextEquiv` too; that last step is by hand, not in Lean.

The two failures themselves are not restated as theorems here: #534's fixture is proved in
a calibration module, which no module of this step imports.

**Where `HMGU` and the atoms enter the statements.** The interpolation lemma, its closure, (a′),
the first two clauses of (b′), (c′) with its companion and `copairRestrictionsPairingContext`
are stated with no `HMGU`: the copairing is no execution, and the last three are about
supplied composites. `HMGU` and an atom of a product
sort enter the third clause of (b′) and its converse, where equivalence in every context is read
back as the invariant (`pairingContextCompletenessClosedEndpoints`, of
`CaseTyped.PairingContextReading`), whose reading context must have results. No atom of sort `1`
is asked anywhere.

**Source contract.**
- The review of #537 (review 6169025961), item 9: "test coproduct tagging (#534) against the
  joint-window invariant: tagged restrictions of joint patterns need a typed
  interpolation/closure lemma, then the existing arbitrary-window tagged counting should apply",
  and "Investigate what the stronger equivalence does to categorical eta/terminal laws; retain
  the distinction from CaseHom."
- The brief of this step (porter C3, wave 6 of #58's C3 programme), item 4: "the window of a
  joint pattern of (A + B) × C, restricted to the inputs under one tag, has the two-point
  property at A × C, or at B × C … By hand, not checked: it is even one pattern's window, by
  substituting the tagged variable. Prove whichever is simpler, and say which"; "copairing
  respects and reflects SameJointHitting, with no HMGU: the copairings of f, g and of f′, g′ have
  it iff f, f′ do and g, g′ do"; "β at joint patterns: a selected composite of an injection with
  a copairing has the joint hitting function of the component, for every execution"; and "η and
  the mediator's uniqueness fail up to ContextEquiv (#534), so they fail up to
  PairingContextEquiv, which lies inside it."
- #534, in the library: `CoproductContexts.copairSameHitting` and
  `CoproductContexts.copairBetaHitting` (`CaseTyped.CoproductContexts`, ll. 217 and 296), whose
  form (a′) and (c′) take; `CoproductContexts.copairContextEquiv` (l. 248), for (b′);
  `CoproductContexts.summandWindow` and `CoproductContexts.TaggedJoin`
  (`CaseTyped.CoproductContextProofs`, ll. 372 and 323).
- #537, in the library: `SameJointHitting` and `PairingContextEquiv`
  (`CaseTyped.PairingContexts`, ll. 285 and 760); `PairingContexts.jointWindow` and
  `PairingContexts.IsTwoPointPatternWindow` (`CaseTyped.PairingContextProofs`, ll. 195 and 473).

**What is not claimed.**
- Any proof here: every statement is a `Prop`, proved in
  `CaseTyped.CoproductJointContextProofs`.
- A coproduct up to `PairingContextEquiv`, a universal property up to it, or a category up to
  it: (b′) and (c′) are two laws of the construction, and η fails up to it, as said above.
- That the restricted window of a joint pattern is one typed pattern's window. The brief's hand
  argument for it, by substituting the tagged variable, is not formalised: the two-point
  property is what the counting needs, and it is stated alone.
- Anything about the case-defined arrows: on them the coproduct laws hold up to `≃_c` (#529), and
  the distinction from `CaseHom` stays.
- That (b′)'s third clause and its converse hold at every assignment: they are stated where the
  assignments have an atom of a product sort that the reading context uses. No product type and
  no sum type is formed.
- Anything about the terminal object, pairing and coproducts together, distributivity, a context
  with more than one hole, an identity type, univalence, or anything at N.
- A new pole, a new contextual relation or a class count. `SameJointHitting`,
  `PairingContextEquiv`, `CopairOf` and every existing statement are unchanged.

**Choices made here.**
- *The letters and the typings are #534's*: (a′) and (c′) at the fixed typing `arrowTyping`,
  where #529's copairing lives; (b′), its converse and `copairBetaPairingContext` at a typing for
  each arrow, since `PairingContextEquiv` reads contexts over the atoms of one typing and the
  operands and the copairing have different sorts at their input atom.
- *The interpolation lemma is stated on #537's window class*, with #534's restriction of a
  window to a summand, and for either tag at once.
- *(b′) carries (a′) at the three typings* as its first clause, as #534's proofs module does in
  `sameHitting_copair_typing`.
- *(b′)'s third clause takes a product atom in either order*, in each operand's typing, as (R5)
  of `CaseTyped.PairingContextReading` does: for `f : B → A`, an atom of sort `A × B` or of sort
  `B × A`.
- *Existence of β's composites is not restated*: it is #534's `copairBetaExists`.

**Choice.** `SelectedCompositeExecution` and `PairingContextEquiv` depend on `Classical.choice` in
the library, so the statements here that mention one of them do: (b′) and its converse, (c′) with
its companion, and `copairRestrictionsPairingContext`. `summandInterpolation`,
`summandWindowClosure` and `copairSameJointHitting` depend on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, each stated here and
proved in `CaseTyped.CoproductJointContextProofs`, the last to be proved there, none a target row,
since in the base scope target rows stand only in `CaseTyped.Targets`: `summandInterpolation` and
`summandWindowClosure` (G1.comp, given S0.*); `copairSameJointHitting` (G1.comp, given S0.* and
S1.syntax); `copairBetaJointHitting` and `copairBetaPairingContext` (G1.comp, given S0.*, S1.syntax
and S1.wire); `copairPairingContextEquiv` and `copairPairingContextEquivReflects` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU); `copairRestrictionsPairingContext` (G1.comp, given S0.*,
S1.syntax and S1.wire).

**Imports.** `CaseTyped.CoproductContextProofs`, for `CoproductContexts.summandWindow`; through
it `CaseTyped.Coproducts` (`CopairOf`, `injArrow`, `projSort`) and `CaseTyped.ArrowCategory`
(`arrowTyping`). `CaseTyped.PairingContextProofs`, for `PairingContexts.jointWindow` and
`PairingContexts.IsTwoPointPatternWindow`; through it `CaseTyped.PairingContexts`
(`SameJointHitting`, `PairingContextEquiv`). Both are proof modules of earlier steps, imported
for the two definitions that the interpolation lemma is stated on. No calibration module, and no
proof module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductJointContexts

/-! ## The interpolation lemma: a joint pattern's window, restricted to a summand -/

/-- **The interpolation lemma: the window of a joint pattern at `(B + C) × A`, restricted to a
summand, has the two-point property** (generated, proved in
`CaseTyped.CoproductJointContextProofs`: `summandInterpolation_holds`; ledger G1.comp, given S0.*;
the review of #537, item 9: "tagged restrictions of joint patterns need a typed
interpolation/closure lemma"; the brief of this step, item 4): for a typed pattern `W` of
`T_{(B + C) × A}` under a sort context `Γ`, and either tag, the pairs `(u, z)` such that
`pair(inl u, z)`, or `pair(inr u, z)`, is a closed instance of `W`
(`CoproductContexts.summandWindow` of `PairingContexts.jointWindow`) form a window in which any
two pairs of values of `B × A`, or of `C × A`, lie in one typed pattern of that sort whose window
is inside it (`PairingContexts.IsTwoPointPatternWindow`).

By hand: the anti-unifier of the two tagged pairs, at `(B + C) × A`, is `pair(inl ℓ, m)`, both
being under one tag; its instances are instances of `W`, by minimality (#526's T1); so
`pair(ℓ, m)` is a typed pattern of the summand's product whose window is inside the restriction.
No unification and no `HMGU`. That the restriction is one typed pattern's window where it has a
pair, by substituting the tagged variable, is not stated: this is the weaker fact, and it is what
#537's counting uses. -/
def summandInterpolation : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (c₀ : Bool) (Γ : SortCtx genSignature)
    (W : Term signature), InT genSignature Γ (.prod (.sum B C) A) W →
      PairingContexts.IsTwoPointPatternWindow (projSort c₀ B C) A
        (CoproductContexts.summandWindow c₀ (PairingContexts.jointWindow Γ W))

/-- **Closure: the windows with the two-point property are closed under the restriction to a
summand** (generated, proved in `CaseTyped.CoproductJointContextProofs`:
`summandWindowClosure_holds`; ledger G1.comp, given S0.*; the review of #537, item 9: "a typed
interpolation/closure lemma"): if any two pairs of values of `(B + C) × A` inside a window `W`
lie in one typed pattern inside it, then the same holds, at `B × A` or at `C × A`, of `W`
restricted to the inputs under one tag. So the class that #537's invariant is hitting alike on
(`PairingContexts.sameJointHitting_iff_twoPointPatternWindows`), closed under the four pull-backs
along a star of a context, is closed under #534's restriction too. By hand: from the
interpolation lemma, a pattern through the two tagged pairs being given. No `HMGU`. -/
def summandWindowClosure : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (c₀ : Bool)
    (W : Term signature → Term signature → Prop),
    PairingContexts.IsTwoPointPatternWindow (.sum B C) A W →
      PairingContexts.IsTwoPointPatternWindow (projSort c₀ B C) A
        (CoproductContexts.summandWindow c₀ W)

/-! ## (a′) and (b′): the copairing and the capped hitting function on joint patterns -/

/-- **(a′) The copairing respects and reflects the capped hitting function on joint patterns**
(generated, proved in `CaseTyped.CoproductJointContextProofs`:
`copairSameJointHitting_holds`; ledger G1.comp, given S0.* and S1.syntax; the brief of this step,
item 4: "copairing respects and reflects SameJointHitting, with no HMGU: the copairings of f, g
and of f′, g′ have it iff f, f′ do and g, g′ do"): for per-star arrows `f, f' : B → A` and
`g, g' : C → A` between generated types, a copairing `F` of `f` and `g`, and a copairing `F'` of
`f'` and `g'`, `SameJointHitting F F'` iff `SameJointHitting f f'` and `SameJointHitting g g'`.
#534's `CoproductContexts.copairSameHitting`, with joint patterns for rectangles.

By hand. (⇐) #534's counting step for a copairing holds at any window; the window of a joint
pattern at `(B + C) × A`, restricted to a summand, has the two-point property
(`summandInterpolation`), where the operands hit alike. (⇒) A joint pattern `pair(P₀, Q)` at a
summand is read at `pair(inl P₀, Q)`, or `pair(inr P₀, Q)`, where only that operand's tagged
stars hit, as its stars hit the pattern underneath.

No `HMGU`, the copairing being no execution, and no split condition on the operands. At the fixed
typing, where #529's copairing lives. The relation is `SameJointHitting`, between raw per-star
arrows: no quotient is taken. -/
def copairSameJointHitting : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (f f' g g' F F' : RawConstellation signature),
    PerStarArrow (arrowTyping B A) 0 1 f → PerStarArrow (arrowTyping B A) 0 1 f' →
    PerStarArrow (arrowTyping C A) 0 1 g → PerStarArrow (arrowTyping C A) 0 1 g' →
    CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
      (SameJointHitting (arrowTyping (.sum B C) A) 0 1 F F' ↔
        SameJointHitting (arrowTyping B A) 0 1 f f' ∧ SameJointHitting (arrowTyping C A) 0 1 g g')

/-- **(b′) The copairing respects equivalence in every one-hole context with pairing, in each
argument** (generated, proved in `CaseTyped.CoproductJointContextProofs`:
`copairPairingContextEquiv_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
beyond the brief's list, from (a′), as #534's (b) is from its (a)): for per-star arrows
`f, f' : B → A` at a typing `κf`, `g, g' : C → A` at a typing `κg`, a copairing `F` of `f` and `g`
and a copairing `F'` of `f'` and `g'`, and a typing `κF` with atoms of the sorts `B + C` and `A`,
1. (a′) at the three typings: `F` and `F'` have the same capped hitting function on joint
   patterns at `κF` iff `f` and `f'` have at `κf`, and `g` and `g'` at `κg`. No `HMGU`.
2. If `f` and `f'` have it, and `g` and `g'` have it, then `F` and `F'` are equivalent in every
   one-hole context with pairing at `κF` (`PairingContextEquiv`). No `HMGU`: #537's soundness.
3. With principal unifiers (`HMGU`), an atom of sort `A × B` or `B × A` in `κf`, and an atom of
   sort `A × C` or `C × A` in `κg`: if `f` and `f'` are equivalent in every one-hole context with
   pairing at `κf`, and `g` and `g'` at `κg`, then `F` and `F'` are at `κF`.

With `f' = f` and `g' = g`, clause 2 says that any two copairings of one pair, however their
stars are indexed, are equivalent in every context of the grammar. `HMGU` and the product atoms
enter clause 3 only, where equivalence in every context is read back as the invariant
(`pairingContextCompletenessClosedEndpoints`); no atom of sort `1` is asked. This is a law of the
construction: no coproduct up to `PairingContextEquiv` is claimed. -/
def copairPairingContextEquiv : Prop :=
  ∀ (κf κg κF : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg aF bF : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A → κF aF = some (.sum B C) → κF bF = some A →
    ∀ f f' g g' F F', PerStarArrow κf af bf f → PerStarArrow κf af bf f' →
      PerStarArrow κg ag bg g → PerStarArrow κg ag bg g' →
      CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
        (SameJointHitting κF aF bF F F' ↔
          SameJointHitting κf af bf f f' ∧ SameJointHitting κg ag bg g g') ∧
        (SameJointHitting κf af bf f f' → SameJointHitting κg ag bg g g' →
          PairingContextEquiv κF aF bF F F') ∧
        (HMGU → ∀ df dg : Nat, (κf df = some (.prod A B) ∨ κf df = some (.prod B A)) →
          (κg dg = some (.prod A C) ∨ κg dg = some (.prod C A)) →
          PairingContextEquiv κf af bf f f' → PairingContextEquiv κg ag bg g g' →
            PairingContextEquiv κF aF bF F F')

/-- **(b′), conversely: the copairing reflects equivalence in every one-hole context with
pairing** (generated, proved in `CaseTyped.CoproductJointContextProofs`:
`copairPairingContextEquivReflects_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; beyond the brief's list, from (a′)'s "only if"): in the setting of
`copairPairingContextEquiv`, with principal unifiers (`HMGU`) and an atom of sort `A × (B + C)`
or `(B + C) × A` in `κF`, if `F` and `F'` are equivalent in every one-hole context with pairing
at `κF`, then `f` and `f'` are at `κf`, and `g` and `g'` at `κg`. `HMGU` and the product atom
enter where equivalence in every context is read back as the invariant at `κF`; (a′) and #537's
soundness give the rest. No atom of sort `1`. -/
def copairPairingContextEquivReflects : Prop :=
  ∀ (κf κg κF : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg aF bF : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A → κF aF = some (.sum B C) → κF bF = some A →
    ∀ f f' g g' F F', PerStarArrow κf af bf f → PerStarArrow κf af bf f' →
      PerStarArrow κg ag bg g → PerStarArrow κg ag bg g' →
      CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
        HMGU → ∀ dF : Nat, (κF dF = some (.prod A (.sum B C)) ∨
            κF dF = some (.prod (.sum B C) A)) →
          PairingContextEquiv κF aF bF F F' →
            PairingContextEquiv κf af bf f f' ∧ PairingContextEquiv κg ag bg g g'

/-! ## (c′): β, at joint patterns -/

/-- **(c′) β holds for the capped hitting function on joint patterns** (generated, proved
in `CaseTyped.CoproductJointContextProofs`: `copairBetaJointHitting_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the brief of this step, item 4: "β at joint patterns: a selected
composite of an injection with a copairing has the joint hitting function of the component, for
every execution"): for per-star arrows `f : B → A` and `g : C → A` between generated types and a
copairing `F` of them, every selected composite of the injection `ι₁` then `F` is a per-star
arrow `B → A` with the same capped hitting function on joint patterns as `f`, and every selected
composite of `ι₂` then `F` is one `C → A` with that of `g`. #534's
`CoproductContexts.copairBetaHitting`, with joint patterns for rectangles.

By hand: the composite and the operand cover each other, star for star (#534's
`pointCover_copairBeta`), and mutual point cover gives the invariant at any window (#537's (J7)).
For every selected execution, with no `HMGU`; existence is #534's
`CoproductContexts.copairBetaExists`. -/
def copairBetaJointHitting : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (f g F : RawConstellation signature),
    PerStarArrow (arrowTyping B A) 0 1 f → PerStarArrow (arrowTyping C A) 0 1 g →
    CopairOf (rootSite 0) f g F →
      (∀ E, SelectedCompositeExecution 1 (injArrow false) F E →
        PerStarArrow (arrowTyping B A) 0 1 E ∧ SameJointHitting (arrowTyping B A) 0 1 E f) ∧
      ∀ E, SelectedCompositeExecution 1 (injArrow true) F E →
        PerStarArrow (arrowTyping C A) 0 1 E ∧ SameJointHitting (arrowTyping C A) 0 1 E g

/-- **(c′), for equivalence in every one-hole context with pairing: β holds** (generated,
proved in `CaseTyped.CoproductJointContextProofs`: `copairBetaPairingContext_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; beyond the brief's list, from (c′)): for per-star
arrows `f : B → A` at a typing `κf` and `g : C → A` at a typing `κg`, and a copairing `F` of them,
every selected composite of `ι₁` then `F` is equivalent to `f` in every one-hole context with
pairing at `κf` (`PairingContextEquiv`), and every selected composite of `ι₂` then `F` to `g` at
`κg`. No `HMGU`, no atom of sort `1` and no atom of a product sort: (c′) and #537's soundness.
For every selected execution; existence is #534's `CoproductContexts.copairBetaExists`. It is a
law of the supplied injections and copairing: η fails up to this equivalence at #534's fixture,
as it does up to `ContextEquiv`, which contains it. -/
def copairBetaPairingContext : Prop :=
  ∀ (κf κg : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A →
    ∀ f g F, PerStarArrow κf af bf f → PerStarArrow κg ag bg g → CopairOf (rootSite 0) f g F →
      (∀ E, SelectedCompositeExecution 1 (injArrow false) F E →
        PairingContextEquiv κf af bf E f) ∧
      ∀ E, SelectedCompositeExecution 1 (injArrow true) F E → PairingContextEquiv κg ag bg E g

/-! ## The restrictions of a copairing of restrictions

Added after the statements above were proved, and stated before its own proof; the code above is
unchanged. The failure of η up to `ContextEquiv` (#534) is a failure up to `PairingContextEquiv`
by inclusion. The failure of the mediating arrow's uniqueness is not: it asks for two arrows
whose composites with each injection are equivalent, and the statement below is that half, for
the finer relation and for any arrow. -/

/-- **A copairing of the two restrictions of an arrow has that arrow's restrictions, up to
equivalence in every one-hole context with pairing** (generated, to be proved in
`CaseTyped.CoproductJointContextProofs`: `copairRestrictionsPairingContext_holds`; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; beyond the brief's list, for its remark that "η and the
mediator's uniqueness fail up to ContextEquiv (#534), so they fail up to PairingContextEquiv,
which lies inside it"): for a per-star arrow `h : B + C → A` between generated types, at the
atoms `a` and `b` of a typing `κ`, selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂`
then `h`, its two restrictions, and a copairing `F` of `E₁` and `E₂`: for either injection `ι`,
with an atom `u` of the summand's sort, every selected composite of `ι` then `h` is equivalent,
in every one-hole context with pairing (`PairingContextEquiv`), to every selected composite of
`ι` then `F`.

By hand: a composite of `ι` then `F` has the capped hitting function on joint patterns of the
operand on that side, (c′); that operand is a composite of `ι` then `h`, and two such composites
have the invariant, by #537's (J3); the invariant is transitive, and gives the equivalence by
#537's soundness. For every selected execution, with no `HMGU`, no atom of sort `1` and no atom
of a product sort.

So `h` and `F` cannot be told apart through the injections, up to the finer relation; where they
are not `PairingContextEquiv`, the mediating arrow is not unique up to it. That they are not is
#534's fixture at `2 → 1`, under `HMGU`, read by inclusion; it is proved in a calibration module
and is not restated here. No universal property up to `PairingContextEquiv` is claimed. -/
def copairRestrictionsPairingContext : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat)
    (A B C : CaseSort genSignature.Base) (c₀ : Bool), κ u = some (projSort c₀ B C) →
    κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h → SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
      ∀ D D', SelectedCompositeExecution a (injArrow c₀) h D →
        SelectedCompositeExecution a (injArrow c₀) F D' → PairingContextEquiv κ u b D D'

end CoproductJointContexts

end TranscendentalSyntax.MLL.CaseTyped
