import Experiments.CaseTyped.Coproducts
import Experiments.CaseTyped.ContextualCongruence

/-!
# R_c⁺: the copairing under the contextual congruence, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is a statement-first specification, as
`CaseTyped.ContextualCongruence` is: one definition, and every target and fixture as a
`def … : Prop`, stated before any proof. It follows the review of #529 (the terminal object and
binary coproducts of the case-defined arrows, up to `≃_c`), in its items 7, 1 and 9. The proofs
are in `CaseTyped.CoproductContextProofs` ((a), (b), (c) and the unit at members), the fixture's in
`CaseTyped.CoproductContextCalibration`, and the absence of an initial object in
`CaseTyped.NoInitialObject`; each docstring names its statement's proof.

**The question.** Two relations on per-star arrows are in the library, and they differ.
- `≃_c` (`EquivC`): the same verdict of the pole against every interface test. #529's coproduct
  laws are stated up to it (`CaseTyped.Coproducts`).
- `ContextEquiv` (#526, `CaseTyped.ContextualCongruence`): `≃_c` in every context of selected
  composites. On per-star arrows between generated types it is the same capped hitting function,
  `SameHitting`, under `HMGU` and with an atom of sort `1`
  (`CaseTyped.ContextualCongruenceProofs`' `contextEquiv_iff_sameHitting`).

The review asks where the coproduct structure stands under the finer one: "EquivC and ContextEquiv
must stay distinct even for these familiar constructions … Investigate whether tag copairing
preserves the stronger contextual relation separately, without assuming eta there or claiming a
universal property among all members."

**What it states.** Existence is stated apart from every statement about composites. Every
statement is proved, in the three modules named above. None was found false, and the code of this
module has not changed since the commit that stated it.
- (a) `copairSameHitting`: for per-star arrows, a copairing of `f` and `g` and a copairing of `f'`
  and `g'` have the same capped hitting function iff `f` and `f'` have, and `g` and `g'` have. No
  `HMGU`, and no split condition.
- (b) `copairContextEquiv`: so the copairing respects `ContextEquiv` in each argument, at a typing
  for each of the three arrows: from the operands' hitting functions with no `HMGU`, and from
  their context equivalence under `HMGU`, with an atom of sort `1` in each operand's typing.
  `copairContextEquivReflects` is its converse, under `HMGU` with an atom of sort `1` in the
  copairing's typing.
- (c) `copairBetaHitting`: every selected composite of an injection then a copairing has the
  capped hitting function of the corresponding operand; `copairBetaContext`: so it is
  context-equivalent to it, with no `HMGU`; `copairBetaExists`: under `HMGU` the composites exist.
- (d) *The fixture of the review*, at `2 → 1`: the arrow `2 → 1`, the one generic star `x ↦ ⋆`
  (`toUnitArrow`), against any copairing `F` of its composites with the two injections.
  - `fixtureGenericRestrictions`: `F` has two stars, `inl ⋆ ↦ ⋆` and `inr ⋆ ↦ ⋆`; both are
    case-defined arrows; `F ≃_c` the generic star, with one relation; the window of the variable of
    `2` and of `⋆` is hit by one star of the generic arrow and by two of `F`; so they have neither
    the same capped hitting function nor the same guards.
  - `fixtureGenericRestrictions_separated`: the context that separates them, the generic point
    `[+i(⋆), −o(x)] : 1 → 2`: its composite with the generic star has one star and is a member of
    `⊢ 1^⊥, 1`; its composite with `F` has two stars relating `⋆` to `⋆` and fails every test. It is
    T3's separation at `inl ⋆` and `inr ⋆` (`GuardSeparatedAt`), and under `HMGU` the two arrows
    are not context-equivalent.
  - `fixtureGenericRestrictions_mediators`: the composites of each injection with `F` and with
    the generic star have the same capped hitting function, and are context-equivalent.
  - `fixtureGenericRestrictions_exist`: under `HMGU`, every composite named above exists.
  - `copairEtaNotContextual` and `copairMediatorNotUnique`: so, under `HMGU`, η fails for
    `ContextEquiv` at the arrow `2 → 1`, and two case-defined arrows `2 → 1` with
    context-equivalent composites with each injection are not context-equivalent.
- *Item 1 of the review*, `unitUniquenessMembers`: every member of `⊢ A^⊥, 1` is `≃_c` to the arrow
  `A → 1`. About `≃_c` only: by (d) it fails for `ContextEquiv`.
- *Item 9 of the review*, `constArrowsApart`, `noInitialGeneratedType` and `noInitialCaseHom`: the
  two constant arrows `A → 2` (`constArrow`) are case-defined and not `≃_c`; so no generated type
  has, at every typing, one case-defined arrow into every generated type up to `≃_c`, and in the
  bundled category of #498 every object has two distinct arrows into `2`.

**What the four say together** [Lean; (b)'s clause from context equivalence, its converse, and
(d)'s two failures under `HMGU`]. Under `ContextEquiv`, the copairing is well defined on per-star
arrows (b) and β holds (c), and η and the uniqueness of the mediating arrow fail at the smallest
example (d): the generic star and the copairing of its two restrictions are `≃_c`, by #529's η,
and their composites with each injection are context-equivalent, yet the generic point of `2` in
front separates them. No universal property up to `ContextEquiv` is claimed either way beyond
this.

**Source contract.**
- The review of #529 (pull request review 6164738061).
  - Item 7: "Important contextual limitation / next calibration (#526). EquivC and ContextEquiv
    must stay distinct even for these familiar constructions. Proposed example at B=C=1, h:2→1 the
    single generic terminal star x↦⋆. The copairing of its two restrictions has two tagged
    singleton branches l↦⋆, r↦⋆. They are EquivC by the present eta theorem, but the generic input
    rectangle × unit output hits one versus two stars; #526's capped hitting characterization
    predicts/establishes separation once the concrete residual occurrence characterization is
    supplied. Formalize this after integration (no claim that this fixture is already proved).
    Likewise terminal uniqueness in CaseHom does not mean uniqueness under the unrestricted
    per-star contextual congruence. This is an important mathematical boundary, not a defect in
    #529. Investigate whether tag copairing preserves the stronger contextual relation separately,
    without assuming eta there or claiming a universal property among all members."
  - Item 1: "A named extension of unit uniqueness to arbitrary members via D1-a/IC6/D1-b is a
    useful nonblocking corollary".
  - Item 9: "Separately prove no initial object among inhabited generated case-defined sorts (two
    distinct constant maps to 2 from any inhabited source); coordinate with #528's external
    empty-carrier initial object."
- The brief of this step (porter R7D, wave 6 of #58's C3 programme), which fixes the four
  statements (a)–(d) as hand arguments, to be reported with a counterexample if one is false. None
  is.
- #526, in the library: `CaseTyped.ContextualCongruence` (`ContextEquiv`, `SameHitting`,
  `SameGuards`, `SameRel`, `WindowHit`, `WindowHitTwice`, `StarRelates`, `GuardSeparatedAt`,
  `oneStarArrow`), with the track's note, #58 record 7355264998, l. 31: "The capped hitting function
  records, for each pair of an input pattern and an output pattern, whether no star, one star, or
  several stars have a pair inside that window"; and the review of #526 (6164129859), item 1:
  "SameHitting counts distinct occurrence indices intersecting an independent typed input/output
  pattern rectangle, not pairs, terms, unifiers, or shadow classes."
- #529, in the library: `CaseTyped.Coproducts` (`CopairOf`, `injArrow`, `copairOf_perStarArrow`,
  `copairOf_eta`), `CaseTyped.TerminalObject` (`toUnitArrow`, `equivC_toUnitArrow`), with TFb's
  record 7230026267, §2, l. 49, "C(A+B, C) ≅ C(A, C) × C(B, C) by copairing, unique up to ≃_c", and
  ll. 57–59.
- No initial object: IK's report, l. 335: "No initial object. Every type has a closed value, and
  const a ≄_c const b : I → 2"; VIK's report, l. 185: "No initial object: const a ≠ const b out of
  any inhabited I". There at N; P3's target `Naturals.noInitialObject`, with `IsInitialType`
  (`CaseTyped.Naturals.Targets`), states it for the naturals' signature. Here it is read at the
  generated types.

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`, proved in the module that its docstring
  names.
- A universal property, a coproduct or a terminal object up to `ContextEquiv`, or a category up to
  it: (b) and (c) are two laws of the construction, and (d) is one instance where two others fail.
  That `ContextEquiv` is a congruence for composition is #526's, under `HMGU`.
- Anything about pairing or products under `ContextEquiv`.
- Anything among all members of a sequent, beyond `unitUniquenessMembers`. The statements (a)–(c)
  are about per-star arrows; no category of per-star arrows or of members is defined.
- An initial object, an internal empty type or a type formation: `noInitialGeneratedType` is their
  absence among the generated types, each of which has a closed value. Another category, of finite
  tables between explicit carriers (#528, not in this library yet), has an initial object, its
  empty carrier, which is supplied data and no generated type; nothing is claimed about that
  category here.
- An identity type, or anything about univalence.
- A new pole, a new contextual relation or a class count: #526's definitions are used as they
  are. Gate 0, the targets of `CaseTyped.Targets`, `EquivC`, `PSh`, `SelectedCompositeExecution`,
  `CopairOf` and every existing statement are unchanged.

**Choices made here.**
- *The typings.* #529's copairing lives at the fixed typing `arrowTyping`, each arrow at the atoms
  `0` and `1`; (a) and (c) are stated there. `ContextEquiv` reads contexts over the atoms of one
  typing, and the operands and the copairing have different sorts at the atom `0`: so (b) and
  `copairBetaContext` take a typing for each arrow, with the atoms its hypotheses need. They are
  linked through `SameHitting` and `PerStarArrow`, which read a typing only through the location
  of the two atoms, that is, through their two sorts (`arrowLocation_congr`).
- *The composites are the selected ones* (`SelectedCompositeExecution`), #526's, in (c) and in
  the fixture. For two factors with a star each they are the composites by execution
  (`selectedConservativeNonempty_holds`), which is how #529's η applies to the fixture. The cut's
  atom is immaterial, by definition.
- *(b) has two clauses*, so that `HMGU` is a hypothesis of the one that needs it: from
  `SameHitting` of the operands, with none, and from `ContextEquiv` of the operands, where #526's
  iff is read from left to right. Its converse is stated beside it, beyond the brief's list.
- *The fixture is stated for every* selected composite and every copairing, at every typing with
  atoms of the sorts `1`, `2` and `1`, as #526's fixtures are; its stars are given by their
  relations (`StarRelates`), not as literal stars, a composite being fixed up to variants only.
- *The separating context is written out*, `oneStarArrow unitTerm X`, with the numbers of stars of
  its two composites, beside T3's `GuardSeparatedAt`, whose pattern is an anti-unifier.
- *The constant arrow is one generic star*, `constArrow v = [+(0)(x), −(1)(v)]`, as IK writes
  `const a`. The ground split of a constant function (`caseArrow_groundSplit_values`) is `≃_c` to
  it.
- *No `IsInitial` is added* to `LocalisedStellar.CategoryData`. The absence is stated directly:
  P3's `IsInitialType`, written out at the generated types, and the dual of `IsTerminal`, written
  out on `CaseHom`.
- *Namespace.* Every declaration here is in `CoproductContexts`.

**Choice.** `SelectedCompositeExecution` and `ContextEquiv` depend on `Classical.choice` in the
library, so every statement here that mentions one of them does: (b) and its converse, (c) with
its two companions, the four fixture statements, `copairEtaNotContextual` and
`copairMediatorNotUnique`. The definition `constArrow` and the statements `copairSameHitting`,
`unitUniquenessMembers`, `constArrowsApart`, `noInitialGeneratedType` and `noInitialCaseHom` depend
on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: `constArrow` (S0.sequent).
Generated here, each stated here and proved in the module that its docstring names, none a target
row, since in the base scope target rows stand only in `CaseTyped.Targets`:
- `copairSameHitting` (G1.comp, given S0.* and S1.syntax);
- `copairContextEquiv` and `copairContextEquivReflects` (G1.comp, given S0.*, S1.syntax, S1.wire
  and L.hMGU);
- `copairBetaHitting` and `copairBetaContext` (G1.comp, given S0.*, S1.syntax and S1.wire);
  `copairBetaExists` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
- `unitUniquenessMembers` (G1.comp, given S0.* and S1.syntax);
- `constArrowsApart`, `noInitialGeneratedType` and `noInitialCaseHom` (G1.comp, given S0.*).

Calibration: `fixtureGenericRestrictions` and `fixtureGenericRestrictions_mediators` (G1.comp,
given S0.*, S1.syntax and S1.wire); `fixtureGenericRestrictions_separated`,
`fixtureGenericRestrictions_exist`, `copairEtaNotContextual` and `copairMediatorNotUnique`
(G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU).

**Imports.** `CaseTyped.Coproducts`, for the copairing and the injections (`CopairOf`, `injArrow`);
through it `CaseTyped.TerminalObject` (`toUnitArrow`), `CaseTyped.ArrowCategory` (`arrowTyping`,
`CaseHom`) and `CaseTyped.HubChains` (`twoRayStar`). `CaseTyped.ContextualCongruence`, for #526's
definitions; through it `CaseTyped.CutDischarge` (`SelectedCompositeExecution`) and
`CaseTyped.Exactness` (`genericCtx`). No proof or calibration module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductContexts

/-! ## (a) and (b): the copairing and the capped hitting function -/

/-- **(a) The copairing respects and reflects the capped hitting function** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairSameHitting_holds`; ledger G1.comp, given S0.* and
S1.syntax; the review of #529, item 7: "Investigate whether tag copairing preserves the stronger
contextual relation separately"): for per-star arrows `f, f' : B → A` and `g, g' : C → A` between
generated types, a copairing `F` of `f` and `g`, and a copairing `F'` of `f'` and `g'`,
`SameHitting F F'` iff `SameHitting f f'` and `SameHitting g g'`.

The argument. A typed pattern at `B + C` is a variable, `inl` of a pattern at `B`, or `inr` of a
pattern at `C`. At a window under `inl` only the tagged stars of `f` hit, and they hit as `f`'s
stars do at the pattern underneath; under `inr`, the same with `g`; at a variable the stars that
hit are those of `f` at the variable of `B` together with those of `g` at the variable of `C`, and
"none, one, several" of a disjoint union is determined by "none, one, several" of each part. In
the proof this is a counting step for any window (`hitOnce_taggedJoin`, `hitTwice_taggedJoin`),
with typed patterns in one lemma (`isPatternWindow_summand`).

It takes no `HMGU`, the copairing being no execution, and no split condition on the operands; its
proof uses no `Classical.choice`. At the fixed typing, where #529's copairing lives
(`copairOf_perStarArrow`); `SameHitting` reads a typing through the sorts of its two atoms only,
and `sameHitting_copair_typing` is the same statement at a typing for each arrow. -/
def copairSameHitting : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (f f' g g' F F' : RawConstellation signature),
    PerStarArrow (arrowTyping B A) 0 1 f → PerStarArrow (arrowTyping B A) 0 1 f' →
    PerStarArrow (arrowTyping C A) 0 1 g → PerStarArrow (arrowTyping C A) 0 1 g' →
    CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
      (SameHitting (arrowTyping (.sum B C) A) 0 1 F F' ↔
        SameHitting (arrowTyping B A) 0 1 f f' ∧ SameHitting (arrowTyping C A) 0 1 g g')

/-- **(b) The copairing respects context equivalence in each argument** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairContextEquiv_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #529, item 7): for per-star arrows `f, f' : B → A` at a
typing `κf`, `g, g' : C → A` at a typing `κg`, a copairing `F` of `f` and `g` and a copairing `F'`
of `f'` and `g'`, and a typing `κF` with atoms of the sorts `B + C` and `A`,
- `F` and `F'` are per-star arrows `B + C → A` at `κF`;
- if `f` and `f'` have the same capped hitting function, and `g` and `g'` have, then `F` and `F'`
  are context-equivalent at `κF`, with no `HMGU`;
- with principal unifiers (`HMGU`) and an atom of sort `1` in `κf` and in `κg`, if `f` and `f'`
  are context-equivalent at `κf`, and `g` and `g'` at `κg`, then `F` and `F'` are
  context-equivalent at `κF`.

With `f' = f` and `g' = g`, the second clause says that any two copairings of one pair, however
their stars are indexed, are context-equivalent.

*The typings.* `ContextEquiv` reads contexts over the atoms of its typing, and `f`, `g` and `F`
have different sorts at their inputs, so each has its own typing, with the atoms its hypotheses
need. *The transport* is through `SameHitting` and `PerStarArrow`, which read a typing only
through the location of the two atoms, so through their sorts (`arrowLocation_congr`): the
hypotheses are carried to the fixed typing, (a) is read there, and its conclusion is carried to
`κF`, where #526's T6 (`contextSoundnessHitting_holds`) gives `ContextEquiv` with neither `HMGU`
nor an atom of sort `1`. `HMGU` and those atoms enter the third clause only, where #526's iff
(`contextEquiv_iff_sameHitting`) is read from `ContextEquiv` to `SameHitting`. -/
def copairContextEquiv : Prop :=
  ∀ (κf κg κF : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg aF bF : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A → κF aF = some (.sum B C) → κF bF = some A →
    ∀ f f' g g' F F', PerStarArrow κf af bf f → PerStarArrow κf af bf f' →
      PerStarArrow κg ag bg g → PerStarArrow κg ag bg g' →
      CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
        (PerStarArrow κF aF bF F ∧ PerStarArrow κF aF bF F') ∧
        (SameHitting κf af bf f f' → SameHitting κg ag bg g g' → ContextEquiv κF aF bF F F') ∧
        (HMGU → ∀ uf ug : Nat, κf uf = some .one → κg ug = some .one →
          ContextEquiv κf af bf f f' → ContextEquiv κg ag bg g g' → ContextEquiv κF aF bF F F')

/-- **(b), conversely: the copairing reflects context equivalence** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairContextEquivReflects_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; beyond the brief's list, from (a)'s "only if"): in the setting of
`copairContextEquiv`, with principal unifiers (`HMGU`) and an atom of sort `1` in `κF`, if `F` and
`F'` are context-equivalent at `κF`, then `f` and `f'` are context-equivalent at `κf`, and `g` and
`g'` at `κg`. #526's iff is read from `ContextEquiv` to `SameHitting` at `κF`, where `HMGU` and the
atom enter; (a) and T6 give the rest. -/
def copairContextEquivReflects : Prop :=
  ∀ (κf κg κF : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg aF bF : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A → κF aF = some (.sum B C) → κF bF = some A →
    ∀ f f' g g' F F', PerStarArrow κf af bf f → PerStarArrow κf af bf f' →
      PerStarArrow κg ag bg g → PerStarArrow κg ag bg g' →
      CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g' F' →
        HMGU → ∀ uF : Nat, κF uF = some .one → ContextEquiv κF aF bF F F' →
          ContextEquiv κf af bf f f' ∧ ContextEquiv κg ag bg g g'

/-! ## (c): β, for the capped hitting function -/

/-- **(c) β holds for the capped hitting function** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairBetaHitting_holds`; ledger G1.comp, given S0.*, S1.syntax
and S1.wire): for per-star arrows `f : B → A` and `g : C → A` between generated types and a
copairing `F` of them, every selected composite of the injection `ι₁` then `F` is a per-star arrow
`B → A` with the same capped hitting function as `f`, and every selected composite of `ι₂` then `F`
is one `C → A` with that of `g`.

The argument. A selected composite is a join keyed by the pairs of stars whose relations meet
(#526's `keyedJoin_of_selected`). The injection's one star relates `x` to `inl x`, which the tagged
stars of `f` relate as `f`'s stars relate `x`, and which no tagged star of `g` relates. So the
composite's stars are those of `f`, one for one, with the same relations: the composite and `f`
cover each other (`pointCover_copairBeta`), which is more than the same capped hitting function.

For every selected execution, with no `HMGU`; existence is `copairBetaExists`. With a star in the
copairing the selected composites are the composites by execution
(`selectedConservativeNonempty_holds`). Only the hitting function is compared: #529's
`copairOf_beta` is the same law up to `≃_c`, for case-defined operands. -/
def copairBetaHitting : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (f g F : RawConstellation signature),
    PerStarArrow (arrowTyping B A) 0 1 f → PerStarArrow (arrowTyping C A) 0 1 g →
    CopairOf (rootSite 0) f g F →
      (∀ E, SelectedCompositeExecution 1 (injArrow false) F E →
        PerStarArrow (arrowTyping B A) 0 1 E ∧ SameHitting (arrowTyping B A) 0 1 E f) ∧
      ∀ E, SelectedCompositeExecution 1 (injArrow true) F E →
        PerStarArrow (arrowTyping C A) 0 1 E ∧ SameHitting (arrowTyping C A) 0 1 E g

/-- **(c), for context equivalence: β holds** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairBetaContext_holds`; ledger G1.comp, given S0.*, S1.syntax
and S1.wire): for per-star arrows `f : B → A` at a typing `κf` and `g : C → A` at a typing `κg`, and
a copairing `F` of them, every selected composite of `ι₁` then `F` is context-equivalent to `f` at
`κf`, and every selected composite of `ι₂` then `F` to `g` at `κg`. No `HMGU`, and no atom of sort
`1`: the composite and the operand cover each other, and covering gives `ContextEquiv` with neither
(`contextEquiv_of_pointCover`), as the soundness of the hitting function, T6, would from (c).
Existence is `copairBetaExists`. -/
def copairBetaContext : Prop :=
  ∀ (κf κg : Nat → Option (CaseSort genSignature.Base)) (af bf ag bg : Nat)
    (A B C : CaseSort genSignature.Base), κf af = some B → κf bf = some A → κg ag = some C →
    κg bg = some A →
    ∀ f g F, PerStarArrow κf af bf f → PerStarArrow κg ag bg g → CopairOf (rootSite 0) f g F →
      (∀ E, SelectedCompositeExecution 1 (injArrow false) F E → ContextEquiv κf af bf E f) ∧
      ∀ E, SelectedCompositeExecution 1 (injArrow true) F E → ContextEquiv κg ag bg E g

/-- **β's composites exist, with principal unifiers** (generated, proved in
`CaseTyped.CoproductContextProofs`: `copairBetaExists_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU): for per-star arrows `f : B → A` and `g : C → A` between generated types and a
copairing `F` of them, each injection has a selected composite with `F`. So `copairBetaHitting` and
`copairBetaContext`, quantified over every selected composite, do not hold by vacuity. A copairing
of any two constellations exists with no hypothesis (`exists_copairOf`). `HMGU` enters here only. -/
def copairBetaExists : Prop :=
  HMGU → ∀ (A B C : CaseSort genSignature.Base) (f g F : RawConstellation signature),
    PerStarArrow (arrowTyping B A) 0 1 f → PerStarArrow (arrowTyping C A) 0 1 g →
    CopairOf (rootSite 0) f g F →
      (∃ E, SelectedCompositeExecution 1 (injArrow false) F E) ∧
        ∃ E, SelectedCompositeExecution 1 (injArrow true) F E

/-! ## (d): the fixture of the review, at `2 → 1` -/

/-- **Fixture: the generic star `x ↦ ⋆` against a copairing of its two restrictions**
(calibration, proved in `CaseTyped.CoproductContextCalibration`: `fixtureGenericRestrictions_holds`;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #529, item 7: "Proposed example at
B=C=1, h:2→1 the single generic terminal star x↦⋆. The copairing of its two restrictions has two
tagged singleton branches l↦⋆, r↦⋆. They are EquivC by the present eta theorem, but the generic
input rectangle × unit output hits one versus two stars"): at a typing with atoms `a` of sort `2`
and `b` of sort `1`, let `h = toUnitArrow`, the arrow `2 → 1`, `E₁` and `E₂` be any selected
composites of `ι₁` and of `ι₂` then `h`, and `F` be any copairing of `E₁` and `E₂`. Then
- `h` and `F` are case-defined arrows `2 → 1`;
- `h` has one star, at `0`, which relates every value of `2` to `⋆`;
- `F` has exactly two stars, one relating `inl ⋆` to `⋆` and nothing else, the other `inr ⋆` to
  `⋆` and nothing else;
- `F ≃_c h`, by #529's η (`copairOf_eta`), and they have one relation;
- the window of the variable of `2` and of `⋆` is hit by a star of `h`, not by two, and by two
  distinct stars of `F`;
- so they do not have the same capped hitting function, and they do not have the same guards:
  `h`'s star admits both `inl ⋆` and `inr ⋆`, and no star of `F` does.

No `HMGU`: every clause is about every selected composite and every copairing; existence is
`fixtureGenericRestrictions_exist`. So `≃_c`, and #529's terminal uniqueness and η with it, do not
give the same capped hitting function. -/
def fixtureGenericRestrictions : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some Fixtures.two →
    κ b = some .one →
    ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ →
      SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ →
      CopairOf (rootSite 0) E₁ E₂ F →
        (CaseArrow κ a b toUnitArrow ∧ CaseArrow κ a b F) ∧
        (∀ k x z, StarRelates κ a b toUnitArrow k x z ↔
          k = 0 ∧ IsValue genSignature Fixtures.two x ∧ z = unitTerm) ∧
        (∃ n₁ n₂, n₁ ≠ n₂ ∧ (∀ n, Occurs F n ↔ n = n₁ ∨ n = n₂) ∧
          (∀ x z, StarRelates κ a b F n₁ x z ↔ x = inlTerm unitTerm ∧ z = unitTerm) ∧
          ∀ x z, StarRelates κ a b F n₂ x z ↔ x = inrTerm unitTerm ∧ z = unitTerm) ∧
        (EquivC (arrowLocation κ a b) F toUnitArrow ∧ SameRel κ a b toUnitArrow F) ∧
        (WindowHit κ a b toUnitArrow (genericCtx Fixtures.two) X (fun _ => none) unitTerm ∧
          ¬ WindowHitTwice κ a b toUnitArrow (genericCtx Fixtures.two) X (fun _ => none)
            unitTerm ∧
          WindowHitTwice κ a b F (genericCtx Fixtures.two) X (fun _ => none) unitTerm) ∧
        ¬ SameHitting κ a b toUnitArrow F ∧ ¬ SameGuards κ a b toUnitArrow F

/-- **Fixture: the context that separates the generic star from the copairing of its
restrictions** (calibration, proved in `CaseTyped.CoproductContextCalibration`:
`fixtureGenericRestrictions_separated_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #529, item 7: "#526's capped hitting characterization predicts/establishes
separation once the concrete residual occurrence characterization is supplied"): in the setting of
`fixtureGenericRestrictions`, with an atom `u` of sort `1`, let `p = [+i(⋆), −o(x)]`, the generic
point of `2` as a one-star arrow `1 → 2` (`oneStarArrow unitTerm X`). Then
- `p` is a per-star arrow `1 → 2`;
- every selected composite of `p` then `h` is a member of `⊢ 1^⊥, 1`, with exactly one star,
  which relates `⋆` to `⋆`;
- every selected composite of `p` then `F` fails every test, and has exactly two stars, both
  relating `⋆` to `⋆`;
- `h` and `F` are separated at `inl ⋆` and `inr ⋆` in the sense of #526's T3
  (`GuardSeparatedAt`): `h` covers them with one star and `F` with two, and the one-star context
  whose output is an anti-unifier of the two separates them, a member against a constellation
  that fails every test, both existing under `HMGU`;
- so, with principal unifiers (`HMGU`), `h` and `F` are not context-equivalent.

The first four clauses are about every selected execution, with no `HMGU`; that the composites
with `p` exist is `fixtureGenericRestrictions_exist`. The last is #526's T4, both arrows being
R_c-shaped with a star, one relation and different guards. -/
def fixtureGenericRestrictions_separated : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
    κ a = some Fixtures.two → κ b = some .one →
    ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ →
      SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ →
      CopairOf (rootSite 0) E₁ E₂ F →
        PerStarArrow κ u a (oneStarArrow unitTerm X) ∧
        (∀ E, SelectedCompositeExecution a (oneStarArrow unitTerm X) toUnitArrow E →
          arrowSequent κ u b E ∧
            ∃ o, (∀ o', Occurs E o' ↔ o' = o) ∧ StarRelates κ u b E o unitTerm unitTerm) ∧
        (∀ E', SelectedCompositeExecution a (oneStarArrow unitTerm X) F E' →
          (∀ T, ¬ PSh (arrowLocation κ u b) E' T) ∧
            ∃ o₁ o₂, o₁ ≠ o₂ ∧ (∀ o, Occurs E' o ↔ o = o₁ ∨ o = o₂) ∧
              StarRelates κ u b E' o₁ unitTerm unitTerm ∧
              StarRelates κ u b E' o₂ unitTerm unitTerm) ∧
        GuardSeparatedAt κ u a b Fixtures.two toUnitArrow F (inlTerm unitTerm)
          (inrTerm unitTerm) ∧
        (HMGU → ¬ ContextEquiv κ a b toUnitArrow F)

/-- **Fixture: the generic star and the copairing of its restrictions have the same restrictions,
up to the capped hitting function** (calibration, proved in `CaseTyped.CoproductContextCalibration`:
`fixtureGenericRestrictions_mediators_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire): in
the setting of `fixtureGenericRestrictions`, with an atom `u` of sort `1`, every selected composite
of `ι₁` then `F` has the same capped hitting function as every selected composite of `ι₁` then `h`,
and is context-equivalent to it, at `1 → 1`; and the same with `ι₂`. It is (c) at `F`, whose
operands are composites of the injections with `h`, two selected composites of one pair having the
same capped hitting function. No `HMGU`; existence is `fixtureGenericRestrictions_exist`. So `h` and
`F` are two mediating arrows of one pair. -/
def fixtureGenericRestrictions_mediators : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
    κ a = some Fixtures.two → κ b = some .one →
    ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ →
      SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ →
      CopairOf (rootSite 0) E₁ E₂ F →
        (∀ D G, SelectedCompositeExecution a (injArrow false) toUnitArrow D →
          SelectedCompositeExecution a (injArrow false) F G →
            SameHitting κ u b G D ∧ ContextEquiv κ u b G D) ∧
        ∀ D G, SelectedCompositeExecution a (injArrow true) toUnitArrow D →
          SelectedCompositeExecution a (injArrow true) F G →
            SameHitting κ u b G D ∧ ContextEquiv κ u b G D

/-- **Fixture: the composites exist, with principal unifiers** (calibration, proved in
`CaseTyped.CoproductContextCalibration`: `fixtureGenericRestrictions_exist_holds`; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): under `HMGU`, each injection has a selected composite
with the arrow `2 → 1`; any two constellations have a copairing, with no hypothesis
(`exists_copairOf`); and for every copairing `F` of two such composites, each injection has a
selected composite with `F`, and the generic point `[+i(⋆), −o(x)]` has one with the arrow `2 → 1`
and one with `F`. So no clause of the three fixtures above holds by vacuity. The cut's atom `a` is
immaterial. -/
def fixtureGenericRestrictions_exist : Prop :=
  HMGU → ∀ a : Nat,
    (∃ E₁, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁) ∧
    (∃ E₂, SelectedCompositeExecution a (injArrow true) toUnitArrow E₂) ∧
    (∀ E₁ E₂ : RawConstellation signature, ∃ F, CopairOf (rootSite 0) E₁ E₂ F) ∧
    ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ →
      SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ →
      CopairOf (rootSite 0) E₁ E₂ F →
        (∃ G, SelectedCompositeExecution a (injArrow false) F G) ∧
        (∃ G, SelectedCompositeExecution a (injArrow true) F G) ∧
        (∃ E, SelectedCompositeExecution a (oneStarArrow unitTerm X) toUnitArrow E) ∧
        ∃ E', SelectedCompositeExecution a (oneStarArrow unitTerm X) F E'

/-- **η fails for context equivalence, at the arrow `2 → 1`** (calibration, proved in
`CaseTyped.CoproductContextCalibration`: `copairEtaNotContextual_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #529, item 7: "EquivC and ContextEquiv must stay
distinct even for these familiar constructions … Likewise terminal uniqueness in CaseHom does not
mean uniqueness under the unrestricted per-star contextual congruence"): with principal unifiers
(`HMGU`), at a typing with atoms of the sorts `1`, `2` and `1`, there are selected composites `E₁`
and `E₂` of the two injections with the arrow `2 → 1` and a copairing `F` of them such that `F` is a
case-defined arrow `2 → 1`, `F ≃_c toUnitArrow`, and `F` and `toUnitArrow` are not
context-equivalent. So #529's η (`copairOf_eta`) and terminal uniqueness (`equivC_toUnitArrow`),
which give `≃_c`, do not give `ContextEquiv`. By the fixture it is so for every such `E₁`, `E₂` and
`F`; this statement gathers one, with its existence. -/
def copairEtaNotContextual : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
    κ a = some Fixtures.two → κ b = some .one →
    ∃ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ ∧
      SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ ∧
      CopairOf (rootSite 0) E₁ E₂ F ∧ CaseArrow κ a b F ∧
      EquivC (arrowLocation κ a b) F toUnitArrow ∧ ¬ ContextEquiv κ a b F toUnitArrow

/-- **Under context equivalence a mediating arrow is not unique** (calibration, proved in
`CaseTyped.CoproductContextCalibration`: `copairMediatorNotUnique_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): with principal unifiers (`HMGU`), at a typing with atoms of
the sorts `1`, `2` and `1`, there are two case-defined arrows `k, k' : 2 → 1` such that
- every selected composite of `ι₁` then `k` is context-equivalent to every selected composite of
  `ι₁` then `k'`, at `1 → 1`, and the same with `ι₂`;
- those four composites exist;
- `k` and `k'` are not context-equivalent.

They are the arrow `2 → 1` and a copairing of its two restrictions. So the uniqueness clause of
#529's coproduct (`copairOf_unique`), which holds up to `≃_c`, fails with `ContextEquiv` in the
place of `≃_c`, at the smallest sum. No universal property up to `ContextEquiv` is claimed. -/
def copairMediatorNotUnique : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
    κ a = some Fixtures.two → κ b = some .one →
    ∃ k k', CaseArrow κ a b k ∧ CaseArrow κ a b k' ∧
      (∀ D D', SelectedCompositeExecution a (injArrow false) k D →
        SelectedCompositeExecution a (injArrow false) k' D' → ContextEquiv κ u b D D') ∧
      (∀ D D', SelectedCompositeExecution a (injArrow true) k D →
        SelectedCompositeExecution a (injArrow true) k' D' → ContextEquiv κ u b D D') ∧
      ((∃ D, SelectedCompositeExecution a (injArrow false) k D) ∧
        (∃ D, SelectedCompositeExecution a (injArrow true) k D) ∧
        (∃ D', SelectedCompositeExecution a (injArrow false) k' D') ∧
        ∃ D', SelectedCompositeExecution a (injArrow true) k' D') ∧
      ¬ ContextEquiv κ a b k k'

/-! ## Two corollaries about `≃_c`: the unit at members, and no initial object -/

/-- **Unit uniqueness at every member** (generated, proved in `CaseTyped.CoproductContextProofs`:
`unitUniquenessMembers_holds`, from `CaseTyped.TerminalObject`'s `equivC_toUnitArrow_of_member`,
beside `equivC_toUnitArrow`; ledger G1.comp, given S0.* and S1.syntax; the review of #529, item 1:
"A named extension of unit uniqueness to arbitrary members via D1-a/IC6/D1-b is a useful nonblocking
corollary"): at every typing of `⊢ A^⊥, 1`, `A` a generated type, every member is `≃_c` to the arrow
`A → 1`. A member is R_c-shaped (D1-a) and exhaustive (IC6), so its relation is `{(x, ⋆)}`, the one
value of `1` being `⋆`; D1-b for R_c-shaped arrows gives `≃_c`. Determinacy is not asked: the
members that are no case-defined arrows are included.

A statement about `≃_c` only. It fails with `ContextEquiv` in its place: the copairing of
`fixtureGenericRestrictions` is a member, and a case-defined arrow, that is not context-equivalent
to the arrow `2 → 1` (`copairEtaNotContextual`). No category of members is defined, and no
terminal object among members is claimed. -/
def unitUniquenessMembers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a u : Nat)
    (A : CaseSort genSignature.Base), κ a = some A → κ u = some .one →
    ∀ f, arrowSequent κ a u f → EquivC (arrowLocation κ a u) f toUnitArrow

/-- **The constant arrow at `v`**, `[+(0)(x), −(1)(v)]` (support; ledger S0.sequent; IK report
l. 335, "const a"): one generic star, whose guard is a variable and whose output is the term `v`.
For a closed value `v` of `B` it is a case-defined arrow `A → B` at every generated type `A`, its
variable taking the sort of the input, as for `toUnitArrow`, which is `constArrow unitTerm`. -/
def constArrow (v : Term signature) : RawConstellation signature :=
  twoRayStar (rootSite 0) X (rootSite 1) v

/-- **The two constant arrows into `2` are case-defined and not `≃_c`** (generated, proved in
`CaseTyped.NoInitialObject`: `constArrowsApart_holds`; ledger G1.comp, given S0.*; the review of
#529, item 9: "two distinct constant maps to 2 from any inhabited source"; IK report l. 335: "Every
type has a closed value, and const a ≄_c const b : I → 2"): for every generated type `A`,
`constArrow (inl ⋆)` and `constArrow (inr ⋆)` are case-defined arrows `A → 2`, and they are not
`≃_c`: `A` has a closed value, which one relates to `inl ⋆` and the other to `inr ⋆`, and `≃_c` is
equality of the relations (D1-b). -/
def constArrowsApart : Prop :=
  ∀ A : CaseSort genSignature.Base,
    CaseArrow (arrowTyping A Fixtures.two) 0 1 (constArrow (inlTerm unitTerm)) ∧
    CaseArrow (arrowTyping A Fixtures.two) 0 1 (constArrow (inrTerm unitTerm)) ∧
    ¬ EquivC (arrowLocation (arrowTyping A Fixtures.two) 0 1) (constArrow (inlTerm unitTerm))
      (constArrow (inrTerm unitTerm))

/-- **No generated type is initial** (generated, proved in `CaseTyped.NoInitialObject`:
`noInitialGeneratedType_holds`; ledger G1.comp, given S0.*; the review of #529, item 9: "Separately
prove no initial object among inhabited generated case-defined sorts"; IK report l. 335, "No initial
object"): P3's target `Naturals.noInitialObject`, read at the generated types, its `IsInitialType`
written out. No generated type `I` has, at every typing and into every generated type `B`, a
case-defined arrow `I → B` to which every case-defined arrow `I → B` is `≃_c`: into `2` there are
two that are not `≃_c` (`constArrowsApart`).

It is the absence of an initial object among the generated types, which are all inhabited. No
empty type is formed, and nothing is said of a category with other objects: #528's finite tables
between explicit carriers have an initial object, the empty carrier, which is supplied data and no
generated type. -/
def noInitialGeneratedType : Prop :=
  ∀ I : CaseSort genSignature.Base,
    ¬ ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (i b : Nat)
      (B : CaseSort genSignature.Base), κ i = some I → κ b = some B →
        ∃ f, CaseArrow κ i b f ∧ ∀ g, CaseArrow κ i b g → EquivC (arrowLocation κ i b) g f

/-- **No object of the bundled category is initial** (generated, proved in
`CaseTyped.NoInitialObject`: `noInitialCaseHom_holds`; ledger G1.comp, given S0.*; the review of
#529, item 9): in #498's bundled category of case-defined arrows up to `≃_c` (`caseArrowCategory`,
whose hom-types are `CaseHom`),
- every object `A` has two distinct arrows into `2`, the classes of the two constant arrows;
- so no object `I` has exactly one arrow into every object: the dual of
  `LocalisedStellar.CategoryData`'s `IsTerminal`, relative to every object, written out on the
  hom-types.

The hom-types do not depend on `HMGU`, which is the category's parameter for composition; no
composite enters. No `IsInitial` is added to `LocalisedStellar.CategoryData`. -/
def noInitialCaseHom : Prop :=
  (∀ A : CaseSort genSignature.Base, ∃ f g : CaseHom A Fixtures.two, f ≠ g) ∧
    ∀ I : CaseSort genSignature.Base,
      ¬ ∀ Z : CaseSort genSignature.Base, ∃ f : CaseHom I Z, ∀ f' : CaseHom I Z, f' = f

end CoproductContexts

end TranscendentalSyntax.MLL.CaseTyped
