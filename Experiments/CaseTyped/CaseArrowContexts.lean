import Experiments.CaseTyped.CoproductEta

/-!
# R_c⁺: the case-defined arrows up to the contextual relations, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues #546's `CaseTyped.CoproductEta` after
the review of #546 (review 6173378116), items 5 and 8. #546 proved its terminal obstruction for
the per-star arrows, with an ill-split witness, and its η criterion for any per-star arrow out of
a sum; the review asks for both on the **case-defined arrows** (`CaseArrow`), which include the
intended total functions. It is a statement-first specification: the definitions, and every
target and fixture as a `def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.CaseArrowContextProofs`, and the fixtures' in `CaseTyped.CaseArrowContextCalibration`;
each docstring names its proof. **Status: the seven statements and the two fixtures are proved,
as stated, and none was found false: the review's conjecture of part 2 holds.** The module's code
has not changed since the commit that stated it, all three parts at once, before any proof. No
statement of #534, #537, #541 or #546 is changed, and every declaration here is in the namespace
`CaseArrowContexts`.

**What it states, in three parts.**
- *Part 1, no generated type is terminal for the case-defined arrows*, up to `ContextEquiv` and
  up to `PairingContextEquiv`, under `HMGU` (`noUniversalCaseArrowFromTwo`, at every assignment
  with an atom of sort `2` and one of sort `T`; `noTerminalCaseArrow`, in #546's `TerminalFor`).
  The contrast in one statement (`unitTerminalOnlyUpToEquivC`): `1` is terminal for the
  case-defined arrows up to `≃_c`, and not up to the two contextual relations.
- *Part 2, the η condition on the case-defined arrows.* `TagConfined`: no star relates inputs
  under both tags. The review's and #546's porter's conjecture, stated as an iff on the
  case-defined arrows out of a sum, with its consequences for the supplied restrictions and
  copairing (`caseArrowEtaTagConfinement`); and the dichotomy that the review's sketch goes
  through (`caseArrowTagDichotomy`): a case-defined arrow out of a sum is tag-confined, or it has
  one star, which relates every input (`OneTotalStar`), and not both. Two fixtures:
  `fixtureConstantSplitEta`, the two arrows of #546's `constantSplitApart`, the constant on one
  side of the dichotomy and its split on the other; and `fixtureTwiceCriterion`, the constant
  star taken twice, a per-star arrow and no case-defined arrow, which passes #546's criterion and
  is not tag-confined: the iff is about the case-defined arrows only.
- *Part 3, the one-hole grammar extended with copairing* (the review's item 8: "An explicitly
  extended one-hole grammar with copairing and its adequacy can be a small follow-up"):
  `CopairContext`, #537's four formers with the copairing with a fixed per-star arrow on either
  side; what a context sends an arrow to (`CopairContext.Sends`); the relation of
  indistinguishability by these contexts (`CopairContextEquiv`); its adequacy on the per-star
  arrows (`copairContextAdequacy`); and its totality under `HMGU` (`copairContextTotality`).

**Where `HMGU` and the atoms enter the statements.** `HMGU` is a hypothesis of existence, or of
a clause that needs a separating or reading context's results to exist, and of no law about
supplied executions.
- *Part 1:* every clause takes it, twice over: the typed transitivity of `ContextEquiv` and of
  `PairingContextEquiv` through the universal arrow asks the middle arrow's results in every
  context to exist (`contextEquiv_trans`, #541's `pairingContextEquivTyped`, clause 3), and the
  separation of the constant from its split is #546's `constantSplitApart`, clause 3, where a
  separating context's results must exist. The first conjunct of the contrast, at `≃_c`, takes
  none. No atom of sort `1` and no atom of a product sort is asked; the source `2` and a closed
  value of `T` are.
- *Part 2:* the iff with #546's criterion, the clause on `SameJointHitting` and soundness up to
  `PairingContextEquiv` take no `HMGU`: they are about supplied executions. The last clause,
  completeness up to `PairingContextEquiv`, takes `HMGU` and an atom of sort `A × (B + C)` or
  `(B + C) × A`, as #546's (H4). The dichotomy reads no execution.
- *Part 3:* soundness and the comparison with #537's grammar take nothing; completeness takes
  `HMGU` and an atom of sort `B × A` or `A × B`, where the reading context's pairing lands; and
  totality takes `HMGU`, for each former's selected execution. The formers carry the sorts of
  their atoms, which are the availability hypotheses of the intermediate sorts.

**Source contract.**
- The review of #546 (review 6173378116), item 5: "The more foundational next theorem is no
  terminal generated type for CaseArrow up to ContextEquiv and PairingContextEquiv under HMGU:
  instantiate constantSplitApart at 2→T and use typed symmetry/transitivity to contradict a
  common universal arrow. Check the relevant typing/availability premises explicitly. This would
  exclude even the intended total functional arrows, not just malformed ones. Also prove the
  proposed η iff tag confinement on CaseArrow (or the stated disjoint-input fragment); a
  sum-typed variable guard can cover both tags, and if it covers all inputs, disjointness
  precludes other inhabited guards. Keep this a conjecture until checked."
- The same review, item 8: "Next decision: prove the CaseArrow terminal obstruction and exact η
  condition; then ask whether a restriction or change of admissible tests restores universal
  properties while retaining the distinctions required by #58 B1.5. An explicitly extended
  one-hole grammar with copairing and its adequacy can be a small follow-up, not a new indefinite
  theorem ladder. Distinguish failure of these supplied injections from nonexistence for
  arbitrary injections and any category that has actually been constructed. No
  identity-type/HoTT/univalence conclusions."
- The brief of this step (porter C5, wave 6 of #58's C3 programme), items 1 to 3, for the
  premises: "ContextEquiv's symmetry needs nothing (contextEquiv_symm); its transitivity takes
  HMGU and typed atoms (contextEquiv_trans). PairingContextEquiv is an equivalence relation on
  typed per-star arrows (#541's pairingContextEquivTyped_holds)"; "A case-defined arrow is a
  per-star arrow at its typing"; "T must have a closed value for the constant arrow"; "say
  exactly which assignments the statement covers"; for the grammar: "A datatype of one-hole
  contexts with #541's formers and copairing with a fixed arrow on either side … with its Sends
  relation, as #537's PairingContexts.Context and Sends are", and "the relation of
  indistinguishability by these contexts, on per-star arrows, is SameJointHitting, where the
  assignment has the sorts that the reading context uses; with the availability of intermediate
  sorts as hypotheses".
- The definitions it builds on, none changed: `CaseArrow` and `EquivC` (`CaseTyped.Behaviours`,
  ll. 211 and 105); `ContextEquiv`, `StarRelates` and `SameHitting`
  (`CaseTyped.ContextualCongruence`, ll. 227, 256 and 289); `PairingContextEquiv`,
  `SameJointHitting`, `PairingContexts.Context` and `PairingContexts.Context.Sends`
  (`CaseTyped.PairingContexts`, ll. 760, 285, 698 and 731); `PerStarArrow`
  (`CaseTyped.ArrowPlacement`, l. 392); `HMGU` (`CaseTyped.Execution`, l. 267); `CopairOf`,
  `injArrow` and `injTerm` (`CaseTyped.Coproducts`, ll. 287, 259 and 250);
  `SelectedCompositeExecution` (`CaseTyped.CutDischarge`, l. 2523); `SelectedPairingExecution`
  (`CaseTyped.ProductPairing`, l. 2168); `CoproductContexts.constArrow`
  (`CaseTyped.CoproductContexts`, l. 528), `groundSplit` (`CaseTyped.Realisation`, l. 164) and
  `genValues` (`CaseTyped.PointBiorthogonals`, l. 172); and #546's `CoproductEta.TerminalFor`,
  `CoproductEta.EtaCriterion` and the statements it reads, `terminalForReadsUnit`,
  `constantSplitApart`, `etaCriterionJointHitting` and `etaPairingContextEquiv`
  (`CaseTyped.CoproductEta`, ll. 606, 287, 622, 691, 424 and 452).
- The grammar it extends is #537's (`CaseTyped.PairingContexts`, l. 698), and the copairing
  formers are #546's `PairingContextLaws.RespectedByCopairing` (`CaseTyped.PairingContextLaws`,
  l. 467), as data.

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`.
- *The nonexistence of a terminal object or of a coproduct in any category:* no category is
  defined here. Part 1 is about the class of the case-defined arrows and the relations
  `ContextEquiv` and `PairingContextEquiv`, read with #546's `TerminalFor`; part 2 is η for the
  supplied injections and the supplied copairing, on the case-defined arrows, and refutes no
  other candidate injections or copairing.
- That `PairingContextEquiv` or `CopairContextEquiv` is an equivalence relation on raw
  constellations: `PairingContextEquiv` is one on the typed per-star arrows only, under `HMGU`.
- That part 3's completeness holds at every assignment: it is full abstraction where the
  assignment has the sorts that the reading context uses, an atom of sort `B × A` or `A × B`.
- A quotient type, an identity type, anything about univalence, a context with more than one
  hole, or anything at N.
- A count: "one star" is a star and no other, on the indices of the stars, and "two" is two
  distinct indices at least.
- A new pole, a new observation or a change to any existing relation or statement.

**Choices made here.**
- *Part 1 is stated twice:* at every assignment with an atom `a` of sort `2` and an atom `t` of
  sort `T` (`noUniversalCaseArrowFromTwo`), which is the hand argument's form and says which
  assignments it covers; and in #546's `TerminalFor` (`noTerminalCaseArrow`), which asks a
  universal arrow at every assignment and from every source, so that one assignment with an atom
  of sort `2` refutes it. The class of arrows is `CaseArrow` as #546's `terminalForReadsUnit`
  writes it.
- *Tag confinement is stated on the stars' relations* (`StarRelates`), as #546's
  `StarHitsThroughTag` is, and not on the guards' syntax: a star is confined when it does not
  relate both an input under `inl` and an input under `inr`.
- *The dichotomy names its second side* (`OneTotalStar`): one star, the only one, which relates
  every value of the sum. The review's "a sum-typed variable guard" is how the proof finds it;
  the statement is semantic.
- *The fixtures are at `2 → T`*, with the arrows of #546's `constantSplitApart`, so that the two
  parts read on one pair of arrows; and the constant star taken twice is #546's witness of
  `perStarArrowsApart`, written as the ground split of the guards `x` and `x`.
- *The extended grammar is a new datatype*, not a change of #537's: its first five
  constructors are #537's, its last two the copairing with a fixed per-star arrow, the hole on
  the left and on the right, each carrying the typing that `RespectedByCopairing` asks: the
  hole's source sort, the fixed arrow's source sort, the sum where the copairing stands, and
  the fixed arrow, a per-star arrow at the common target.

**Choice.** `ContextEquiv`, `PairingContextEquiv` and the execution predicates
(`SelectedCompositeExecution`, `SelectedPairingExecution`) depend on `Classical.choice` in the
library, so the statements that mention one of them do: the three of part 1,
`caseArrowEtaTagConfinement`, `fixtureConstantSplitEta`, `CopairContext.Sends`,
`CopairContextEquiv`, `copairContextAdequacy` and `copairContextTotality`. `CaseArrow` and
`CopairOf` do not, and `TagConfined`, `OneTotalStar`, `caseArrowTagDichotomy`,
`fixtureTwiceCriterion` and `CopairContext` depend on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: `TagConfined` and
`OneTotalStar` (S0.sequent), `CopairContext`, `CopairContext.Sends` and `CopairContextEquiv`
(S0.interface); lean targets, as a statement module's definitions are. Generated, each stated
here and proved in `CaseTyped.CaseArrowContextProofs`, none a target row, since in the base scope
target rows stand only in `CaseTyped.Targets`: `noUniversalCaseArrowFromTwo`,
`noTerminalCaseArrow` and `unitTerminalOnlyUpToEquivC` (G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU); `caseArrowEtaTagConfinement` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`caseArrowTagDichotomy` (G1.comp, given S0.*); `copairContextAdequacy` and
`copairContextTotality` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU). Calibration,
proved in `CaseTyped.CaseArrowContextCalibration`: `fixtureConstantSplitEta` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU) and `fixtureTwiceCriterion` (G1.comp, given S0.*).

**Imports.** `CaseTyped.CoproductEta`, for #546's `TerminalFor` and `EtaCriterion`; through it
`CaseTyped.CoproductContextProofs` (`CoproductContexts.constArrow`, `CopairOf`, `injArrow`,
`CaseArrow`, `ContextEquiv`, `groundSplit`, `genValues`) and `CaseTyped.PairingContextProofs`
(`PairingContextEquiv`, `SameJointHitting`, `PairingContexts.Context`,
`SelectedCompositeExecution`, `SelectedPairingExecution`). No proof module of this step and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseArrowContexts

/-! ## Part 1: no generated type is terminal for the case-defined arrows -/

/-- **No case-defined arrow from `2` is universal up to `ContextEquiv` or `PairingContextEquiv`**
(generated, proved in `CaseTyped.CaseArrowContextProofs`: `noUniversalCaseArrowFromTwo_holds`;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #546, item 5: "instantiate
constantSplitApart at 2→T and use typed symmetry/transitivity to contradict a common universal
arrow"): with principal unifiers (`HMGU`), at every assignment `κ` with an atom `a` of sort `2`
and an atom `t` of a generated type `T`, no case-defined arrow `f : 2 → T` is such that every
case-defined arrow `2 → T` is `ContextEquiv` to it; and none is such that every case-defined arrow
`2 → T` is `PairingContextEquiv` to it.

By hand, the review's: such an `f` would be related to both arrows of #546's
`constantSplitApart` at `v`, a closed value of `T`, the constant `x ↦ v` and its ground split
`inl ⋆ ↦ v`, `inr ⋆ ↦ v`, which are case-defined; by symmetry and by transitivity through `f`,
these two would be related, which `constantSplitApart` refutes under `HMGU`. **The premises:**
- *the class:* `f` and the two arrows are case-defined, so per-star arrows at `(a, t)`, a
  case-defined arrow being R_c-shaped (`perStarArrow_of_rcShaped`, which asks the input's sort);
- *the symmetry* of either relation takes no hypothesis;
- *the transitivity* through `f` takes `HMGU`, the sorted atoms `a` and `t`, and `f` a per-star
  arrow (`contextEquiv_trans`; #541's `pairingContextEquivTyped`, clause 3);
- *availability:* `T` has a closed value, as every generated type has; no atom of sort `1` and no
  atom of a product sort is asked, `constantSplitApart` reading `ContextEquiv` through #537's
  closed endpoints.

The relations are `ContextEquiv` and `PairingContextEquiv`, and the class of arrows is the
case-defined arrows, which include the intended total functions: the obstruction is not about
ill-split arrows. It is about one source sort, `2`, at every assignment that has it. -/
def noUniversalCaseArrowFromTwo : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base), κ a = some Fixtures.two → κ t = some T →
      (¬ ∃ f, CaseArrow κ a t f ∧ ∀ g, CaseArrow κ a t g → ContextEquiv κ a t g f) ∧
      ¬ ∃ f, CaseArrow κ a t f ∧ ∀ g, CaseArrow κ a t g → PairingContextEquiv κ a t g f

/-- **No generated type is terminal for the case-defined arrows, up to `ContextEquiv` or up to
`PairingContextEquiv`** (generated, proved in `CaseTyped.CaseArrowContextProofs`:
`noTerminalCaseArrow_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review
of #546, item 5: "no terminal generated type for CaseArrow up to ContextEquiv and
PairingContextEquiv under HMGU"): with principal unifiers (`HMGU`), for every generated type `T`,
`T` is not terminal (#546's `CoproductEta.TerminalFor`) for the case-defined arrows up to
`ContextEquiv`, nor up to `PairingContextEquiv`.

`TerminalFor` asks, at every assignment, from every sorted atom to every atom of sort `T`, a
case-defined arrow to which every case-defined arrow is related. It is refuted at one assignment
with an atom of sort `2` and an atom of sort `T` (`noUniversalCaseArrowFromTwo`): the statement
needs a source of sort `2`, and no atom of any other sort. **`HMGU`**, as there.

#546's `noTerminalPerStar` refutes terminality for the per-star arrows at `≃_c` already, through
an ill-split witness, and says nothing of the case-defined arrows; this is the statement for
them, where the failure is not at `≃_c` (`unitTerminalOnlyUpToEquivC`). A statement about a
class of arrows and two relations: no category is constructed, and no terminal object is
refuted in one. -/
def noTerminalCaseArrow : Prop :=
  HMGU → ∀ T : CaseSort genSignature.Base,
    ¬ CoproductEta.TerminalFor (fun κ a b f => CaseArrow κ a b f) ContextEquiv T ∧
    ¬ CoproductEta.TerminalFor (fun κ a b f => CaseArrow κ a b f) PairingContextEquiv T

/-- **The contrast: `1` is terminal for the case-defined arrows up to `≃_c`, and, under `HMGU`,
not up to `ContextEquiv` nor up to `PairingContextEquiv`** (generated, proved in
`CaseTyped.CaseArrowContextProofs`: `unitTerminalOnlyUpToEquivC_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, item 1: "Up to ≃_c it does not hold:
1 is terminal up to ≃_c on main (terminalForReadsUnit_holds). State the contrast in one statement
if it is short"): the first conjunct is #546's `terminalForReadsUnit`, #529's theorem, with no
hypothesis; the second is `noTerminalCaseArrow` at `1`.

So for the case-defined arrows the terminal object up to the pole is lost when the observation is
refined to the contexts: the constant `x ↦ ⋆ : 2 → 1` and its split are `≃_c` and are told apart
by a context. A statement about one class of arrows and three relations. -/
def unitTerminalOnlyUpToEquivC : Prop :=
  CoproductEta.TerminalFor (fun κ a b f => CaseArrow κ a b f)
      (fun κ a b => EquivC (arrowLocation κ a b)) .one ∧
    (HMGU → ¬ CoproductEta.TerminalFor (fun κ a b f => CaseArrow κ a b f) ContextEquiv .one ∧
      ¬ CoproductEta.TerminalFor (fun κ a b f => CaseArrow κ a b f) PairingContextEquiv .one)

/-! ## Part 2: the η condition on the case-defined arrows -/

section TagConfinement

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **No star of `h` relates inputs under both tags** (support; ledger S0.sequent; the review of
#546, item 5: "the proposed η iff tag confinement on CaseArrow"): for every star `k` of `h`, it is
not the case that `k` relates some input `inl u` to some output and some input `inr u'` to some
output (`StarRelates`, at the atoms `a` and `b`). Read on the stars' relations, by their indices,
at one assignment; the empty constellation is confined. A star of a copairing is confined, each
relating inputs under its own tag. -/
def TagConfined (a b : Nat) (h : RawConstellation signature) : Prop :=
  ∀ k, ¬ ((∃ u z, StarRelates κ a b h k (injTerm false u) z) ∧
    ∃ u z, StarRelates κ a b h k (injTerm true u) z)

/-- **`h` has one star, and that star relates every value of `D`** (support; ledger S0.sequent;
the review of #546, item 5: "a sum-typed variable guard can cover both tags, and if it covers all
inputs, disjointness precludes other inhabited guards"): some star `k` of `h` occurs, every star
of `h` is `k`, and for every closed value `x` of `D` the star relates `x` to some output. "One
star" is on the indices: a star, and no other. At `D = B + C` it is the second side of the
dichotomy (`caseArrowTagDichotomy`), the arrow that does not split at the sum. -/
def OneTotalStar (a b : Nat) (D : CaseSort genSignature.Base) (h : RawConstellation signature) :
    Prop :=
  ∃ k, Occurs h k ∧ (∀ k', Occurs h k' → k' = k) ∧
    ∀ x, IsValue genSignature D x → ∃ z, StarRelates κ a b h k x z

end TagConfinement

/-- **The η condition on the case-defined arrows: #546's criterion holds exactly at the
tag-confined ones** (generated, proved in `CaseTyped.CaseArrowContextProofs`:
`caseArrowEtaTagConfinement_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
the review of #546, item 5: "Also prove the proposed η iff tag confinement on CaseArrow … Keep
this a conjecture until checked"; the brief of this step, item 2: "for a case-defined arrow
h : B + C → A, the η criterion of #546 holds iff no star of h relates inputs under both tags"):
at every assignment with an atom `a` of sort `B + C` and an atom `b` of sort `A`, generated
types, for every case-defined arrow `h : B + C → A` at `(a, b)`,
1. #546's criterion holds at `h` (`CoproductEta.EtaCriterion`) iff `h` is tag-confined
   (`TagConfined`);
2. for all selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂` then `h`, its two
   restrictions, and every copairing `F` of them:
   - `h` and `F` have the same capped hitting function on joint patterns (`SameJointHitting`)
     iff `h` is tag-confined;
   - if `h` is tag-confined, `h` and `F` are `PairingContextEquiv`; no hypothesis;
   - with principal unifiers (`HMGU`) and an atom `d` of sort `A × (B + C)` or `(B + C) × A`, if
     `h` and `F` are `PairingContextEquiv`, `h` is tag-confined.

**Stated as a conjecture, and proved as stated** (`caseArrowEtaTagConfinement_holds`). By hand,
the review's sketch, which the proof follows: a star that relates inputs under both tags has a
typed guard of the sum sort with instances under both tags, so a variable of the sum sort; then
it covers every input, and the guards of a case-defined arrow with two stars are pairwise
non-unifiable, while a variable unifies with every payload: so it is the only star, and it hits
the generic pattern of `(B + C) × A` through both tags as the sole star, where the criterion
fails. Conversely a tag-confined arrow has no star that hits any pattern through both tags. The
other clauses are #546's (H3) and (H4) (`etaCriterionJointHitting`, `etaPairingContextEquiv`),
read through the first.

The relations are `SameJointHitting` and `PairingContextEquiv`, between `h` and the supplied
copairing of its supplied restrictions; the class is the case-defined arrows out of a sum. It is
η **for the supplied injections and the supplied copairing**, not the existence or the
nonexistence of a coproduct. `HMGU` and the product atom are hypotheses of the last clause only,
which is full abstraction where the assignment has the sorts that the reading context uses. That
the restrictions exist under `HMGU` is #546's `etaCopairingsExist`. -/
def caseArrowEtaTagConfinement : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h, CaseArrow κ a b h →
      (CoproductEta.EtaCriterion κ a b h ↔ TagConfined κ a b h) ∧
      ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) h E₁ →
        SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
          (SameJointHitting κ a b h F ↔ TagConfined κ a b h) ∧
          (TagConfined κ a b h → PairingContextEquiv κ a b h F) ∧
          (HMGU → ∀ d : Nat,
            (κ d = some (.prod A (.sum B C)) ∨ κ d = some (.prod (.sum B C) A)) →
            PairingContextEquiv κ a b h F → TagConfined κ a b h)

/-- **The dichotomy of the case-defined arrows out of a sum** (generated, proved in
`CaseTyped.CaseArrowContextProofs`: `caseArrowTagDichotomy_holds`; ledger G1.comp, given S0.*; the
review of #546, item 5: "a sum-typed variable guard can cover both tags, and if it covers all
inputs, disjointness precludes other inhabited guards"): at every assignment with an atom `a` of
sort `B + C` and an atom `b` of sort `A`, generated types, a case-defined arrow `h : B + C → A` is
not tag-confined iff it has one star, the only one, and that star relates every value of `B + C`
(`OneTotalStar`).

So every case-defined arrow out of a sum either splits at the sum, each of its stars relating
inputs under one tag, or does not split at all, being one star whose guard covers the sum, as
`x ↦ ⋆ : 2 → 1` and the identity `x ↦ x` of a sum are. By hand: as in
`caseArrowEtaTagConfinement`, a star under both tags has a variable for its guard, which is
then the only guard and has every value for an instance; conversely one star that relates every
value relates `inl` of a value of `B` and `inr` of a value of `C`, the generated types being
inhabited. On the stars' relations; no execution, and no `HMGU`. -/
def caseArrowTagDichotomy : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h, CaseArrow κ a b h → (¬ TagConfined κ a b h ↔ OneTotalStar κ a b (.sum B C) h)

/-! ## Part 2's fixtures, stated -/

/-- **Fixture: the constant from `2` fails η, and its split passes** (calibration, proved in
`CaseTyped.CaseArrowContextCalibration`: `fixtureConstantSplitEta_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, item 2): at every typing with an atom
`a` of sort `2` and an atom `t` of a generated type `T`, for every closed value `v` of `T`, the
two arrows of #546's `constantSplitApart`,
- *the constant `x ↦ v`* (`CoproductContexts.constArrow`) is case-defined, is not tag-confined,
  has one star that relates every value of `2` (`OneTotalStar`), fails #546's criterion, and, for
  all selected restrictions and every copairing `F` of them, does not have `SameJointHitting`
  with `F`, and, with principal unifiers (`HMGU`) and an atom of sort `T × 2` or `2 × T`, is not
  `PairingContextEquiv` to `F`;
- *its ground split* `inl ⋆ ↦ v`, `inr ⋆ ↦ v` is case-defined, is tag-confined, passes the
  criterion, and has `SameJointHitting` with every such `F` and is `PairingContextEquiv` to it,
  with no `HMGU`.

So the two arrows that the contexts separate in part 1 are the two sides of the dichotomy: η for
the supplied copairing fails at the arrow that does not split, and holds at the one that does,
with the same relation. #534's fixture `x ↦ ⋆ : 2 → 1` is the case `T = 1`. A failure for the
supplied injections and copairing, not the nonexistence of a coproduct. -/
def fixtureConstantSplitEta : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base) (v : Term signature), κ a = some Fixtures.two →
    κ t = some T → IsValue genSignature T v →
      (CaseArrow κ a t (CoproductContexts.constArrow v) ∧
        ¬ TagConfined κ a t (CoproductContexts.constArrow v) ∧
        OneTotalStar κ a t Fixtures.two (CoproductContexts.constArrow v) ∧
        ¬ CoproductEta.EtaCriterion κ a t (CoproductContexts.constArrow v) ∧
        ∀ E₁ E₂ F,
          SelectedCompositeExecution a (injArrow false) (CoproductContexts.constArrow v) E₁ →
          SelectedCompositeExecution a (injArrow true) (CoproductContexts.constArrow v) E₂ →
          CopairOf (rootSite 0) E₁ E₂ F →
            ¬ SameJointHitting κ a t (CoproductContexts.constArrow v) F ∧
            (HMGU → ∀ d : Nat,
              (κ d = some (.prod T Fixtures.two) ∨ κ d = some (.prod Fixtures.two T)) →
              ¬ PairingContextEquiv κ a t (CoproductContexts.constArrow v) F)) ∧
      (CaseArrow κ a t (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        TagConfined κ a t (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        CoproductEta.EtaCriterion κ a t (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        ∀ E₁ E₂ F,
          SelectedCompositeExecution a (injArrow false)
            (groundSplit (genValues Fixtures.two) fun _ => v) E₁ →
          SelectedCompositeExecution a (injArrow true)
            (groundSplit (genValues Fixtures.two) fun _ => v) E₂ →
          CopairOf (rootSite 0) E₁ E₂ F →
            SameJointHitting κ a t (groundSplit (genValues Fixtures.two) fun _ => v) F ∧
            PairingContextEquiv κ a t (groundSplit (genValues Fixtures.two) fun _ => v) F)

/-- **Fixture: the iff is about the case-defined arrows only** (calibration, proved in
`CaseTyped.CaseArrowContextCalibration`: `fixtureTwiceCriterion_holds`; ledger G1.comp, given
S0.*): at every typing with an atom `a` of sort `2` and an atom `t` of a generated type `T`, for
every closed value `v` of `T`, the constant star taken twice, the two stars `x ↦ v` and `x ↦ v`
(the ground split of the guards `x` and `x`, #546's witness of `perStarArrowsApart`),
- is a per-star arrow `2 → T`, and no case-defined arrow, its two stars relating one input;
- is not tag-confined;
- and passes #546's criterion (`CoproductEta.EtaCriterion`): a pattern that one of its stars
  hits through both tags is hit by the other too.

So on the per-star arrows the criterion does not imply tag confinement, and
`caseArrowEtaTagConfinement` needs its hypothesis that the arrow is case-defined: what it uses
of it is that two guards of a case-defined arrow do not unify. "Two stars" is two distinct
indices. No execution and no `HMGU`. -/
def fixtureTwiceCriterion : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base) (v : Term signature), κ a = some Fixtures.two →
    κ t = some T → IsValue genSignature T v →
      PerStarArrow κ a t (groundSplit [X, X] fun _ => v) ∧
      ¬ CaseArrow κ a t (groundSplit [X, X] fun _ => v) ∧
      ¬ TagConfined κ a t (groundSplit [X, X] fun _ => v) ∧
      CoproductEta.EtaCriterion κ a t (groundSplit [X, X] fun _ => v)

/-! ## Part 3: the one-hole grammar extended with copairing, as data -/

/-- **The one-hole contexts with composition, pairing and copairing** (support; ledger
S0.interface; the review of #546, item 8: "An explicitly extended one-hole grammar with copairing
and its adequacy"; the brief of this step, item 3: "A datatype of one-hole contexts with #541's
formers and copairing with a fixed arrow on either side"): `CopairContext κ a b a' b'` takes an
arrow at the atoms `(a, b)` to an arrow at `(a', b')`. It is the hole, or a context wrapped in one
former:
- `compLeft`, `compRight`, `pairLeft` and `pairRight`: #537's four formers
  (`PairingContexts.Context`), with their typings, unchanged;
- `copairLeft`: the copairing `[□, g]` with a fixed per-star arrow `g : C₀ → T'` at `(c, b')`,
  the hole's arrow standing at `(a', b')` with `a'` of sort `B₀`; the result stands at `(e, b')`,
  `e` an atom of the sum sort `B₀ + C₀`;
- `copairRight`: the copairing `[g, □]`; the result stands at `(e, b')`, `e` of sort `C₀ + B₀`.

The copairing formers carry what #546's `PairingContextLaws.RespectedByCopairing` asks of an
instance: the hole's source sort, the fixed arrow's source sort, the sum where the copairing
stands and the fixed arrow, a per-star arrow at the common target. The common target is not asked
a sort, as there. **The hole occurs exactly once**: the fixed arrows are constants, in which the
hole does not occur, so `[□, □]` and `⟨□, □⟩` are no contexts of this grammar. -/
inductive CopairContext (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) :
    Nat → Nat → Type
  /-- The hole: an arrow at `(a, b)`, as it is. -/
  | hole : CopairContext κ a b a b
  /-- Selected composition with a per-star arrow `p`, at `(x, a')`, in front. -/
  | compLeft {a' b' : Nat} (x : Nat) (U : CaseSort genSignature.Base)
      (p : RawConstellation signature) (hx : κ x = some U) (hp : PerStarArrow κ x a' p)
      (C : CopairContext κ a b a' b') : CopairContext κ a b x b'
  /-- Selected composition with a per-star arrow `h`, at `(b', c)`, behind. -/
  | compRight {a' b' : Nat} (c : Nat) (V : CaseSort genSignature.Base)
      (h : RawConstellation signature) (hc : κ c = some V) (hh : PerStarArrow κ b' c h)
      (C : CopairContext κ a b a' b') : CopairContext κ a b a' c
  /-- The selected pairing `⟨□, G⟩` with a fixed per-star arrow `G`, at `(a', c)`; the result
  stands at `(a', d)`, with `d` of sort `B' × V`. -/
  | pairLeft {a' b' : Nat} (c d : Nat) (B' V : CaseSort genSignature.Base)
      (G : RawConstellation signature) (hb : κ b' = some B') (hc : κ c = some V)
      (hd : κ d = some (.prod B' V)) (hG : PerStarArrow κ a' c G)
      (C : CopairContext κ a b a' b') : CopairContext κ a b a' d
  /-- The selected pairing `⟨G, □⟩` with a fixed per-star arrow `G`, at `(a', c)`; the result
  stands at `(a', d)`, with `d` of sort `V × B'`. -/
  | pairRight {a' b' : Nat} (c d : Nat) (B' V : CaseSort genSignature.Base)
      (G : RawConstellation signature) (hb : κ b' = some B') (hc : κ c = some V)
      (hd : κ d = some (.prod V B')) (hG : PerStarArrow κ a' c G)
      (C : CopairContext κ a b a' b') : CopairContext κ a b a' d
  /-- The copairing `[□, g]` with a fixed per-star arrow `g`, at `(c, b')`; the hole's arrow
  stands at `(a', b')`, with `a'` of sort `B₀`, and the result at `(e, b')`, with `e` of sort
  `B₀ + C₀`. -/
  | copairLeft {a' b' : Nat} (c e : Nat) (B₀ C₀ : CaseSort genSignature.Base)
      (g : RawConstellation signature) (ha : κ a' = some B₀) (hc : κ c = some C₀)
      (he : κ e = some (.sum B₀ C₀)) (hg : PerStarArrow κ c b' g)
      (C : CopairContext κ a b a' b') : CopairContext κ a b e b'
  /-- The copairing `[g, □]` with a fixed per-star arrow `g`, at `(c, b')`; the hole's arrow
  stands at `(a', b')`, with `a'` of sort `B₀`, and the result at `(e, b')`, with `e` of sort
  `C₀ + B₀`. -/
  | copairRight {a' b' : Nat} (c e : Nat) (B₀ C₀ : CaseSort genSignature.Base)
      (g : RawConstellation signature) (ha : κ a' = some B₀) (hc : κ c = some C₀)
      (he : κ e = some (.sum C₀ B₀)) (hg : PerStarArrow κ c b' g)
      (C : CopairContext κ a b a' b') : CopairContext κ a b e b'

/-- **A context of the extended grammar sends `F` to `E`** (support; ledger S0.interface; the
brief of this step, item 3: "with its Sends relation, as #537's PairingContexts.Context and Sends
are"): by recursion on the context, as #537's `PairingContexts.Context.Sends`. The hole sends `F`
to `F` alone. A context wrapped in a former sends `F` to every result of that former on a
constellation that the inner context sends `F` to: a selected composite with the fixed arrow in
front, or behind (`SelectedCompositeExecution`); a selected pairing with it, the hole on the left
or on the right (`SelectedPairingExecution`); or a copairing with it, the hole on the left or on
the right (`CopairOf`, at the input `rootSite 0`, for every indexing of its stars). A relation:
a context may send `F` to several constellations, or, without `HMGU`, to none. -/
def CopairContext.Sends {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat} :
    {a' b' : Nat} → CopairContext κ a b a' b' → RawConstellation signature →
      RawConstellation signature → Prop
  | _, _, .hole, F, E => E = F
  | _, _, .compLeft (a' := a') _ _ p _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ SelectedCompositeExecution a' p E₁ E
  | _, _, .compRight (b' := b') _ _ h _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ SelectedCompositeExecution b' E₁ h E
  | _, _, .pairLeft (a' := a') _ _ _ _ G _ _ _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ SelectedPairingExecution a' E₁ G E
  | _, _, .pairRight (a' := a') _ _ _ _ G _ _ _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ SelectedPairingExecution a' G E₁ E
  | _, _, .copairLeft _ _ _ _ g _ _ _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ CopairOf (rootSite 0) E₁ g E
  | _, _, .copairRight _ _ _ _ g _ _ _ _ C, F, E =>
      ∃ E₁, C.Sends F E₁ ∧ CopairOf (rootSite 0) g E₁ E

/-- **`F` and `F'` are equivalent in every one-hole context with composition, pairing and
copairing** (support; ledger S0.interface; the brief of this step, item 3: "the relation of
indistinguishability by these contexts"): for every context `C` of `CopairContext`, to any atoms
`(a', b')`, every constellation that `C` sends `F` to is `≃_c`, at `⊢ A'^⊥, B'`, to every
constellation that `C` sends `F'` to. The observation is `≃_c` alone, at the result's location,
as for `PairingContextEquiv`. A relation between raw constellations: no quotient is taken, each
context has one hole, and it is not claimed to be an equivalence relation on raw constellations.
-/
def CopairContextEquiv (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature) : Prop :=
  ∀ (a' b' : Nat) (C : CopairContext κ a b a' b') (E E' : RawConstellation signature),
    C.Sends F E → C.Sends F' E' → EquivC (arrowLocation κ a' b') E E'

/-- **Adequacy of the grammar with copairing: on the per-star arrows it is the joint-window
invariant, where the assignment has the reading context's sorts** (generated, proved in
`CaseTyped.CaseArrowContextProofs`: `copairContextAdequacy_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #546, item 8: "An explicitly extended one-hole
grammar with copairing and its adequacy"; the brief of this step, item 3: "the relation of
indistinguishability by these contexts, on per-star arrows, is SameJointHitting, where the
assignment has the sorts that the reading context uses; with the availability of intermediate
sorts as hypotheses"): for per-star arrows `F, F' : A → B` between generated types, at the atoms
`a` and `b`, with or without stars,
1. *soundness*: if `F` and `F'` have the same capped hitting function on joint patterns
   (`SameJointHitting`), they are equivalent in every context of the extended grammar
   (`CopairContextEquiv`). No hypothesis: by induction on the context, the six formers keeping
   the invariant on the per-star arrows (#546's `jointHittingGreatestWithCopairing`, clause 2),
   and the invariant lying inside `≃_c` (#537).
2. *the old grammar is inside*: if they are equivalent in every context of the extended grammar,
   they are `PairingContextEquiv`, each context of #537's grammar being one of the extended
   grammar with the same results. No hypothesis.
3. *completeness*: with principal unifiers (`HMGU`) and an atom `d` of sort `B × A` or `A × B`,
   if they are equivalent in every context of the extended grammar, they have the same capped
   hitting function on joint patterns: by 2 and #541's
   `pairingContextCompletenessClosedEndpoints`, whose reading context uses no copairing.

So on the per-star arrows `A → B`, under `HMGU` and where `κ` has an atom of one of the two
product sorts, `CopairContextEquiv`, `PairingContextEquiv` and `SameJointHitting` agree: adding
the copairing to the formers changes the contextual relation nowhere. **This is full
abstraction where the assignment has the sorts that the reading context uses, not a
characterisation at every assignment**; the formers carry the sorts of their own atoms, which are
the availability hypotheses of the intermediate sorts. No product or sum type is formed, and the
grammar has one hole. -/
def copairContextAdequacy : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' →
      (SameJointHitting κ a b F F' → CopairContextEquiv κ a b F F') ∧
      (CopairContextEquiv κ a b F F' → PairingContextEquiv κ a b F F') ∧
      (HMGU → ∀ d : Nat, (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
        CopairContextEquiv κ a b F F' → SameJointHitting κ a b F F')

/-- **Totality and closure of the grammar with copairing** (generated, proved in
`CaseTyped.CaseArrowContextProofs`: `copairContextTotality_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the brief of this step, item 3, so that the relation does not hold
by vacuity): with principal unifiers (`HMGU`), for a per-star arrow `F : A → B` between generated
types, with or without a star, every context `C` of the extended grammar from `(a, b)` sends `F`
to some constellation, which is a per-star arrow between generated types at `C`'s target atoms.
`HMGU` is the hypothesis of existence of each composition's and each pairing's selected
execution; a copairing exists with no hypothesis (`exists_copairOf`). -/
def copairContextTotality : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : CopairContext κ a b a' b'), ∃ E, C.Sends F E ∧
      ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E

end CaseArrowContexts

end TranscendentalSyntax.MLL.CaseTyped
