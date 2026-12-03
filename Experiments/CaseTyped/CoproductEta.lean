import Experiments.CaseTyped.CoproductContextProofs
import Experiments.CaseTyped.PairingContextProofs

/-!
# R_c⁺: the exact η criterion for the copairing, up to the contexts with pairing, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues #534's copairing under the contextual
congruences (`CaseTyped.CoproductContexts`, `CaseTyped.CoproductJointContexts`), after the review
of #541 (review 6170615542), items 7 and 5. It is a statement-first specification, as those
modules are: the definitions, and every target and fixture as a `def … : Prop`, stated before any
proof. The proofs are in `CaseTyped.CoproductEtaProofs`, and the fixtures' in
`CaseTyped.CoproductJointContextCalibration`; each docstring names its proof. The module was
written in two parts, each stated before its own proofs: the η criterion; and whether any
generated type is terminal. **Status: the ten statements and the two fixtures are proved, as
stated, and none was found false.** The code of each part has not changed since the commit that
stated it. No statement of #534, of #537 or of #541 is changed, and every declaration here is in
the namespace `CoproductEta`.

**The question.** #534 proves that η fails for the supplied copairing up to `ContextEquiv`, at
the arrow `2 → 1`: the one generic star `x ↦ ⋆` and a copairing of its two restrictions are
`≃_c`, and the generic point in front separates them. #541 proves that copairing keeps the
invariant for contexts with pairing, `SameJointHitting`, and that η's failure transfers to
`PairingContextEquiv`. Neither says *at which arrows* η holds. The review: "The finer invariant
now supports a direct exact eta criterion from the key-splitting argument: for every joint window
on sum×output, a sole original hitting occurrence must not contribute a hit through both tags.
Multiple original hits cannot become fewer; splitting preserves zero/nonzero. Prove the exact
per-key splitting and counting before making the iff a theorem."

**The setting, fixed for every statement.** A typing `κ` with an atom `a` of sort `B + C` and an
atom `b` of sort `A`, generated types; a per-star arrow `h : B + C → A` at `(a, b)`, with or
without a star; selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂` then `h`, its two
restrictions; and a copairing `F` of `E₁` and `E₂`. Every statement holds for every such `E₁`,
`E₂` and `F`; that they exist is stated apart, under `HMGU`.

**What it defines.**
- `StarHitsThroughTag`: star `k` of `h` has a pair inside the joint pattern `W` whose input is
  under the tag `c`, `inl` for `false` and `inr` for `true`.
- `HitThroughBothTags`: one star of `h` hits `W` through both tags.
- `SoleStarThroughBothTags`: exactly one star of `h` hits `W`, and it hits it through both tags.
- `EtaCriterion`: for no typed pattern `W` of `(B + C) × A` does exactly one star of `h` hit `W`
  through both tags. `EtaCriterionTwoStars`: every typed pattern of `(B + C) × A` that one star
  of `h` hits through both tags is hit by two distinct stars of `h`. The second is the first
  with its double negation removed; no count enters either.
- `TagSplit`: `F` is `h` split by tags, by `key`. The keyed correspondence of occurrences that
  the counting needs: each star of `F` is keyed by a tag and a star of `h`, and relates what that
  star relates at the inputs under that tag; distinct stars have distinct keys; and every pair
  of a tag and a star of `h` that relates an input under it is a key.

**What it states.** None is proved here; the six statements are proved in
`CaseTyped.CoproductEtaProofs`.
- *Existence, apart* (`etaCopairingsExist`): under `HMGU` the two restrictions exist; a
  copairing of any two constellations exists with no hypothesis.
- (H1) `etaKeySplitting`: `F` is a per-star arrow `B + C → A`, and `h` split by tags
  (`TagSplit`), for every execution: each star of `F` comes from one star of `h` and one tag,
  and a star of `h` gives a star of `F` under a tag exactly when it relates an input under that
  tag.
- (H2) `etaCounting`: at every joint pattern `W`, `F` hits `W` iff `h` does; and `F` hits `W`
  twice iff `h` hits it twice, or one star of `h` hits it through both tags.
- (H3) `etaCriterionJointHitting`: `SameJointHitting h F` iff the criterion holds
  (`EtaCriterion`), which is `EtaCriterionTwoStars`.
- (H4) `etaPairingContextEquiv`: if the criterion holds, `h` and `F` are `PairingContextEquiv`,
  with no hypothesis; and, under `HMGU` with an atom of sort `A × (B + C)` or `(B + C) × A`, if
  they are `PairingContextEquiv` the criterion holds.
- *The exact one-pattern restriction* `summandPatternRestriction` (the review's item 5): the
  window of a typed joint pattern of `(B + C) × A`, restricted to the inputs under one tag, is
  the window of one typed pattern of the summand's product exactly when it has a pair.
- (H5) *The fixtures*: `fixtureEtaCriterionFails`, at #534's arrow `2 → 1` the criterion fails,
  at the pattern of the variable of `2` and of `⋆`; `fixtureEtaCriterionHolds`, at `2 → 2` the
  two stars `x ↦ y` and `x ↦ x` are no copairing of per-star arrows, the criterion holds, and so
  does η up to `PairingContextEquiv`.

**The second part: is any generated type terminal?** (the review of #541, items 7 and 9: "the
supplied unit terminal arrow is not unique under this observation, but any-terminal-object
nonexistence needs a separate proof", and "Study terminal/coproduct nonexistence versus failure
of these particular constructors; do not infer all universal properties from the equality
refinement"). Its four statements are proved in `CaseTyped.CoproductEtaProofs`. **For the
per-star arrows the answer is no, and at `≃_c` already.**
- `TerminalFor`: what it is for a generated type to be terminal for a class of arrows up to a
  relation, at every assignment and from every generated type; the class and the relation are
  its parameters. `terminalForReadsUnit`: read at the case-defined arrows and `≃_c`, it holds of
  `1`, which is #529's theorem.
- `perStarArrowsApart`: between any two generated types there are two per-star arrows that are
  not `≃_c`, a member and an arrow with ill-shaped splits.
- `noTerminalPerStar`: so no generated type is terminal for the per-star arrows, up to `≃_c`,
  up to `ContextEquiv` or up to `PairingContextEquiv`. No `HMGU`: the failure is at `≃_c`, and
  no context has to exist.
- `constantSplitApart`: what the contexts add. From `2` into any generated type, the generic
  constant star and the two split constant stars are case-defined arrows that are `≃_c`, do not
  have `SameHitting`, and, under `HMGU`, are neither `ContextEquiv` nor `PairingContextEquiv`.

**Where `HMGU` and the atoms enter the statements.** (H1), (H2), (H3), the first clause of (H4),
the restriction statement and the fixtures' clauses about supplied restrictions and copairings
are stated with no `HMGU`: they are about supplied executions, or about no execution. `HMGU` is a
hypothesis of `etaCopairingsExist`, where the restrictions must exist, and of the second clause
of (H4) and the last clause of `fixtureEtaCriterionFails`, where equivalence in every context is
read back as the invariant by a reading context whose results must exist
(`pairingContextCompletenessClosedEndpoints`, #541's (R5)). That clause also takes an atom of a
product sort, where the reading context's pairing lands; no atom of sort `1` is asked anywhere.
In the second part, `HMGU` is a hypothesis of the last clause of `constantSplitApart` only, where
a separating context's results must exist; no atom of sort `1` and no atom of a product sort is
asked.

**Source contract.**
- The review of #541 (review 6170615542), item 7, quoted above, and item 5: "Nonempty exact
  pattern restriction is worth proving separately by decomposing W into pair(P,Q); when P is a
  variable of sum sort, specialize it to the chosen tag of a fresh variable THROUGHOUT P and Q,
  preserving any shared occurrences in Q; constructor cases use tag inversion. A whole-product
  variable first reduces to independent typed component variables. This is a suggested proof,
  not a theorem here."
- The brief of this step (porter C4, wave 6 of #58's C3 programme), item 1 (b), for (H1) to
  (H5): "(H1) The splitting of keys: each star of F comes from one star of h and one tag, and a
  star of h gives a star of F under a tag exactly when it relates an input under that tag. State
  it as the keyed correspondence that the counting needs, for every execution. (H2) The counting
  at a joint window W of (B + C) × A: F hits W iff h does; and F hits W twice iff h hits it
  twice, or one star of h hits it through both tags. (H3) The criterion: SameJointHitting h F
  iff for no joint pattern W exactly one star of h hits W and that star hits it through both
  tags. By hand, the review's and mine, not checked. (H4) η up to PairingContextEquiv … soundness
  takes none, and completeness takes HMGU and a product atom, as #541's (R5). (H5) At #534's
  fixture the criterion fails …; and one fixture where it holds and η holds, with an arrow that
  is no copairing by construction"; and item 5, for the restriction: "The exact one-pattern
  restriction, where it has a pair … Statement first, beside (H1)."
- #534's remark by hand (the description of #534, "A remark by hand, not in Lean"): "η holds at
  a per-star h up to the hitting function exactly when no output pattern Q is such that exactly
  one star of h hits the window of the variable and Q, and that star relates both an inl input
  and an inr input into Q … The generic star twice, at 2 → 1, would pass." It is the criterion
  on rectangles; this module states it on joint patterns.
- The definitions it builds on: `CopairOf` and `injArrow` (`CaseTyped.Coproducts`, ll. 287 and
  259); `SameJointHitting`, `StarHitsJointWindow`, `JointWindowHit`, `JointWindowHitTwice` and
  `PairingContextEquiv` (`CaseTyped.PairingContexts`, ll. 285, 257, 263, 270 and 760);
  `StarRelates` (`CaseTyped.ContextualCongruence`, l. 256); `SelectedCompositeExecution`
  (`CaseTyped.CutDischarge`); `CoproductContexts.summandWindow`
  (`CaseTyped.CoproductContextProofs`, l. 372) and `PairingContexts.jointWindow`
  (`CaseTyped.PairingContextProofs`, l. 195), on which the restriction is stated. None is
  changed.
- The keyed correspondences it is modelled on: `KeyedJoin`
  (`CaseTyped.ContextualCongruenceProofs`, l. 734), for a selected composite, and
  `CoproductContexts.TaggedJoin` (`CaseTyped.CoproductContextProofs`, l. 323), for a copairing.
- For the second part: the review's items 7 and 9, quoted above; the brief's item 4: "By hand,
  mine, not checked: no generated type is terminal up to ContextEquiv. From 2 into any inhabited
  T, the generic constant star and the two split constant stars are per-star arrows that the
  generic point in front separates. State it, statement first, for per-star arrows up to
  ContextEquiv and up to PairingContextEquiv, and prove it or report what fails. Say what
  'terminal' quantifies over: which arrows, and which relation. Nothing about the nonexistence of
  a coproduct is asked here." The definitions: `ContextEquiv` and `SameHitting`
  (`CaseTyped.ContextualCongruence`, ll. 227 and 289); `CaseArrow` (`CaseTyped.Behaviours`,
  l. 211); `CoproductContexts.constArrow` (`CaseTyped.ConstantArrowsAt`, l. 280, its module since
  the helpers' consolidation) and `groundSplit` (`CaseTyped.Realisation`, l. 164); the notion it
  parametrises, `CoproductContexts.noInitialGeneratedType` (`CaseTyped.CoproductContexts`,
  l. 555); #529's `toUnitArrow_terminal_at` (`CaseTyped.TerminalObject`, l. 336); and #534's
  `CoproductContexts.unitUniquenessMembers` (`CaseTyped.CoproductContexts`, l. 524).

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`.
- A coproduct, or its nonexistence, up to `PairingContextEquiv`, or a universal property up to
  it: the criterion says at which arrows η holds *for the supplied injections and the supplied
  copairing*. It refutes no other candidate. The second part is about terminal types only.
- A terminal object, or its absence, among the case-defined arrows or among the members up to a
  contextual relation: `noTerminalPerStar` is about the per-star arrows, and `constantSplitApart`
  about two named arrows. No category of per-star arrows is defined.
- Anything about the laws of the case-defined arrows up to `≃_c` (#529), where η holds; the
  distinction from `CaseHom` stays.
- That (H4)'s second clause holds at every assignment: it is full abstraction where the
  assignment has the sorts that the reading context uses, an atom of sort `A × (B + C)` or of
  sort `(B + C) × A`, and not a characterisation at every assignment. No product type and no sum
  type is formed.
- A category, a quotient type or an identity type, anything about univalence, a context with
  more than one hole, or anything at N.
- A count: "exactly one star" is "a star, and no other", on the indices of the stars, and "two"
  is two distinct indices at least, never exactly two.
- A new pole, a new contextual relation or a class count. `SameJointHitting`,
  `PairingContextEquiv`, `CopairOf` and every existing statement are unchanged.

**Choices made here.**
- *The typing* is one assignment `κ` with atoms `a` and `b`, as #541's
  `copairRestrictionsPairingContext` is stated: the restrictions and the copairing are named by
  the execution predicates and by `CopairOf`, which read no assignment.
- *`EtaCriterion` is the brief's wording*, "for no joint pattern exactly one star …", and
  `EtaCriterionTwoStars` its positive form; (H3) states that the two agree. They quantify over
  the sorts of the two atoms, as `SameJointHitting` does.
- *(H2) is stated for every sort context and every term `W`*: where `W` is a typed pattern of
  `(B + C) × A` it is the count at its joint window, and the typing is not used.
- *(H1) names the correspondence by a definition* (`TagSplit`), three clauses as `KeyedJoin` and
  `TaggedJoin` have, so that (H2) and (H3) can be read off it at any constellation that it holds
  of; its fourth conjunct says which pairs are keys.
- *(H4) is two implications*, so that `HMGU` and the product atom are hypotheses of one
  direction only, as #526's T4 is stated; the product atom is of either order, as (R5)'s.
- *The restriction statement is an iff*: one typed pattern's window always has a pair, the
  generated types being inhabited, so "where it has a pair" is exact.
- *The fixtures are spelled out* on `toUnitArrow` and on `rowTable`, since no statement module
  imports a calibration module. "No copairing by construction" is stated as: one star relates an
  input under each tag, and the arrow is a copairing of no two per-star arrows.
- *`TerminalFor` takes the class of arrows and the relation as parameters*, in the form of
  #529's `noInitialGeneratedType`: at every assignment, an arrow of the class to which every
  arrow of the class is related. It asks the relation of every arrow towards the chosen one, and
  no symmetry.
- *`noTerminalPerStar` is stated with no `HMGU`*, the brief's hand argument giving it under
  `HMGU`: on the per-star arrows the failure is at `≃_c`. The hand argument's two arrows are
  stated apart, as `constantSplitApart`, where `HMGU` enters.
- *The split constant* is the ground split of the values of `2` (`groundSplit`, `genValues`), as
  #529 writes the arrows of a function.

**Choice.** `SelectedCompositeExecution` and `PairingContextEquiv` depend on `Classical.choice`
in the library, so the statements here that mention one of them do: `etaCopairingsExist`,
`etaKeySplitting`, `etaCounting`, `etaCriterionJointHitting`, `etaPairingContextEquiv` and the
two fixtures. The six definitions and `summandPatternRestriction` depend on `propext` and
`Quot.sound` at most. In the second part, `noTerminalPerStar` and `constantSplitApart` mention
`ContextEquiv` and `PairingContextEquiv`, and depend on it.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: `StarHitsThroughTag`,
`HitThroughBothTags`, `SoleStarThroughBothTags`, `EtaCriterion` and `EtaCriterionTwoStars`
(S0.sequent); `TagSplit` (S0.exec). Generated here, each stated here and proved in
`CaseTyped.CoproductEtaProofs`, none a target row, since in the base scope target rows stand only
in `CaseTyped.Targets`: `etaKeySplitting`, `etaCounting` and `etaCriterionJointHitting` (G1.comp,
given S0.*, S1.syntax and S1.wire); `etaCopairingsExist` and `etaPairingContextEquiv` (G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU); `summandPatternRestriction` (G1.comp, given S0.*).
Calibration, proved in `CaseTyped.CoproductJointContextCalibration`:
`fixtureEtaCriterionFails` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU) and
`fixtureEtaCriterionHolds` (G1.comp, given S0.*, S1.syntax and S1.wire). The second part, each
proved in `CaseTyped.CoproductEtaProofs`: support, `TerminalFor` (S0.interface; a lean target,
as a statement module's definitions are); calibration, `terminalForReadsUnit` (G1.comp, given
S0.* and S1.syntax); generated, `perStarArrowsApart` (G1.comp, given S0.*), `noTerminalPerStar`
(G1.comp, given S0.*, S1.syntax and S1.wire) and `constantSplitApart` (G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU).

**Imports.** `CaseTyped.CoproductContextProofs`, for `CoproductContexts.summandWindow`; through
it `CaseTyped.Coproducts` (`CopairOf`, `injArrow`, `injTerm`), `CaseTyped.TerminalObject`
(`toUnitArrow`), `CaseTyped.CoproductContexts` (`CoproductContexts.constArrow`) and
`CaseTyped.ArrowCategory` (`arrowTyping`). `CaseTyped.PairingContextProofs`,
for `PairingContexts.jointWindow`; through it `CaseTyped.PairingContexts` (`SameJointHitting`,
`PairingContextEquiv`) and `CaseTyped.CutDischarge` (`SelectedCompositeExecution`, `rowTable`).
Both are proof modules of earlier steps, imported for the two definitions that the restriction
is stated on, as `CaseTyped.CoproductJointContexts` imports them. No calibration module, and no
proof module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductEta

/-! ## Hitting a joint pattern through a tag, and the criterion -/

section Criterion

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **Star `k` of `h` hits the joint pattern `W` through the tag `c`** (support; ledger
S0.sequent; the review of #541, item 7: "a hit through both tags"): the star relates
(`StarRelates`) an input under the tag, `inl u` for `c = false` and `inr u` for `c = true`, to
some `z` such that the pair is a closed instance of `W` under its sort context `Γ`. `W` is meant
to be a typed pattern of `(B + C) × A`. A star that hits `W` through a tag hits it
(`StarHitsJointWindow`); a star of an arrow out of a sum that hits `W` hits it through a tag. -/
def StarHitsThroughTag (a b : Nat) (h : RawConstellation signature) (Γ : SortCtx genSignature)
    (W : Term signature) (c : Bool) (k : Nat) : Prop :=
  ∃ u z, InstanceSet genSignature Γ W (pairTerm (injTerm c u) z) ∧
    StarRelates κ a b h k (injTerm c u) z

/-- **One star of `h` hits the joint pattern through both tags** (support; ledger S0.sequent):
some star of `h` has a pair inside `W` at an input under `inl` and a pair inside `W` at an input
under `inr`. A copairing of its two restrictions holds that star twice, once under each tag, so
it hits `W` with two distinct stars. -/
def HitThroughBothTags (a b : Nat) (h : RawConstellation signature) (Γ : SortCtx genSignature)
    (W : Term signature) : Prop :=
  ∃ k, StarHitsThroughTag κ a b h Γ W false k ∧ StarHitsThroughTag κ a b h Γ W true k

/-- **Exactly one star of `h` hits the joint pattern, and it hits it through both tags**
(support; ledger S0.sequent; the brief of this step, (H3): "exactly one star of h hits W and that
star hits it through both tags"; the review of #541, item 7: "a sole original hitting
occurrence"): some star `k` of `h` hits `W` through `inl` and through `inr`, and every star of
`h` that hits `W` is `k`. The obstruction to η at `W`: `h` hits it once, and a copairing of the
restrictions of `h` hits it twice. "Exactly one" is on the stars' indices; no count is taken. -/
def SoleStarThroughBothTags (a b : Nat) (h : RawConstellation signature)
    (Γ : SortCtx genSignature) (W : Term signature) : Prop :=
  ∃ k, StarHitsThroughTag κ a b h Γ W false k ∧ StarHitsThroughTag κ a b h Γ W true k ∧
    ∀ k', StarHitsJointWindow κ a b h Γ W k' → k' = k

/-- **The η criterion** (support; ledger S0.sequent; the brief of this step, (H3): "for no joint
pattern W exactly one star of h hits W and that star hits it through both tags"; the review of
#541, item 7: "for every joint window on sum×output, a sole original hitting occurrence must not
contribute a hit through both tags"): for every typed pattern `W` of the product sort
`(B + C) × A`, under its own sort context, it is not the case that exactly one star of `h` hits
`W` and hits it through both tags. A property of one arrow, at the atoms `a` of a sum sort and
`b`; it reads the stars' relations only, and names no copairing. -/
def EtaCriterion (a b : Nat) (h : RawConstellation signature) : Prop :=
  ∀ (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ (Γ : SortCtx genSignature) (W : Term signature),
      InT genSignature Γ (.prod (.sum B C) A) W → ¬ SoleStarThroughBothTags κ a b h Γ W

/-- **The η criterion, as "two stars"** (support; ledger S0.sequent; the review of #541, item 7:
"Multiple original hits cannot become fewer"): every typed pattern `W` of `(B + C) × A` that one
star of `h` hits through both tags is hit by two distinct stars of `h`
(`JointWindowHitTwice`). `EtaCriterion` with its double negation removed: the two agree
(`etaCriterionJointHitting`), classically in one direction. "Two" is two distinct indices at
least. -/
def EtaCriterionTwoStars (a b : Nat) (h : RawConstellation signature) : Prop :=
  ∀ (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ (Γ : SortCtx genSignature) (W : Term signature),
      InT genSignature Γ (.prod (.sum B C) A) W → HitThroughBothTags κ a b h Γ W →
        JointWindowHitTwice κ a b h Γ W

/-- **`F` is `h` split by tags, by `key`** (support; ledger S0.exec; the brief of this step,
(H1): "each star of F comes from one star of h and one tag, and a star of h gives a star of F
under a tag exactly when it relates an input under that tag. State it as the keyed correspondence
that the counting needs"): `key` gives each star of `F` a tag, `false` for `inl` and `true` for
`inr`, and a star of `h`, such that
- the star of `F` relates `x` to `z` exactly when `x` is under its tag and its star of `h`
  relates `x` to `z`: it is that star of `h`, restricted to the inputs under the tag;
- distinct stars of `F` have distinct keys;
- every pair of a tag and a star of `h` that relates an input under that tag is the key of a
  star of `F`.

It reads the stars' relations only, in one assignment, as `KeyedJoin` does for a selected
composite and `CoproductContexts.TaggedJoin` for a copairing; it names neither a restriction nor
a copairing. A copairing of the two restrictions of a per-star arrow is one
(`etaKeySplitting`). -/
def TagSplit (a b : Nat) (h F : RawConstellation signature) (key : Nat → Bool × Nat) : Prop :=
  (∀ n c k, Occurs F n → key n = (c, k) → ∀ x z, StarRelates κ a b F n x z ↔
      (∃ u, x = injTerm c u) ∧ StarRelates κ a b h k x z) ∧
    (∀ n n', Occurs F n → Occurs F n' → key n = key n' → n = n') ∧
    ∀ c k u z, StarRelates κ a b h k (injTerm c u) z → ∃ n, Occurs F n ∧ key n = (c, k)

end Criterion

/-! ## Existence, stated apart -/

/-- **The restrictions exist under `HMGU`, and a copairing exists** (generated, proved in
`CaseTyped.CoproductEtaProofs`: `etaCopairingsExist_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; the brief of this step: "Existence apart, under HMGU"): for a per-star arrow
`h : B + C → A` between generated types, with or without a star,
- with principal unifiers (`HMGU`), each injection has a selected composite with `h`;
- any two constellations have a copairing, with no hypothesis (`exists_copairOf`).

So the statements below, which quantify over every restriction and every copairing, do not hold
by vacuity under `HMGU`. `HMGU` is the hypothesis of the first clause only. -/
def etaCopairingsExist : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h, PerStarArrow κ a b h →
      (HMGU → (∃ E₁, SelectedCompositeExecution a (injArrow false) h E₁) ∧
        ∃ E₂, SelectedCompositeExecution a (injArrow true) h E₂) ∧
      ∀ E₁ E₂ : RawConstellation signature, ∃ F, CopairOf (rootSite 0) E₁ E₂ F

/-! ## (H1) and (H2): the splitting of keys, and the counting -/

/-- **(H1) The splitting of keys** (generated, proved in `CaseTyped.CoproductEtaProofs`:
`etaKeySplitting_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #541,
item 7: "Prove the exact per-key splitting and counting before making the iff a theorem"; the
brief of this step, (H1)): for a per-star arrow `h : B + C → A` between generated types, at the
atoms `a` and `b`, selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂` then `h`, and a
copairing `F` of `E₁` and `E₂`,
- `F` is a per-star arrow `B + C → A`, at `(a, b)`;
- `F` is `h` split by tags, under some key (`TagSplit`): each star of `F` comes from one star of
  `h` and one tag, and relates what that star relates at the inputs under the tag; distinct
  stars of `F` have distinct keys; and every star of `h` that relates an input under a tag is
  the source of a star of `F` under that tag;
- and conversely each key of a star of `F` is a tag and a star of `h` that relates an input
  under it: so a star of `h` gives a star of `F` under a tag *exactly when* it relates an input
  under that tag.

By hand: a restriction is a join keyed by the pairs of the injection's one star and a star of
`h` whose relations meet (`keyedJoin_of_selected`), so by the stars of `h` that relate an input
under the tag; and a copairing is the tagged sum of its operands
(`CoproductContexts.taggedJoin_of_copairOf`). For every selected execution and every copairing;
no `HMGU`. The correspondence is of occurrences, by their indices, with each key's relation; it
is not an equality of constellations or of stars. -/
def etaKeySplitting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h →
      SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
        PerStarArrow κ a b F ∧ ∃ key, TagSplit κ a b h F key ∧
          ∀ n c k, Occurs F n → key n = (c, k) → ∃ u z, StarRelates κ a b h k (injTerm c u) z

/-- **(H2) The counting at a joint pattern** (generated, proved in
`CaseTyped.CoproductEtaProofs`: `etaCounting_holds`; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; the review of #541, item 7: "Multiple original hits cannot become fewer; splitting
preserves zero/nonzero"; the brief of this step, (H2): "F hits W iff h does; and F hits W twice
iff h hits it twice, or one star of h hits it through both tags"): in the setting of
`etaKeySplitting`, for every sort context `Γ` and every term `W`,
- some star of `F` hits `W` iff some star of `h` does;
- two distinct stars of `F` hit `W` iff two distinct stars of `h` do, or one star of `h` hits
  `W` through both tags (`HitThroughBothTags`).

Where `W` is a typed pattern of `(B + C) × A` this is the count at its joint window; the typing
of `W` is not used. By hand, from (H1): a star of `F` hits `W` as its star of `h` hits it through
its tag; two distinct stars of `F` have two distinct stars of `h`, or one star of `h` under the
two tags; and a star of `h` that hits `W` hits it at an input of the sum, so through a tag. For
every selected execution and every copairing; no `HMGU`. "Twice" is two distinct indices at
least, never exactly two. -/
def etaCounting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h →
      SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
      ∀ (Γ : SortCtx genSignature) (W : Term signature),
        (JointWindowHit κ a b F Γ W ↔ JointWindowHit κ a b h Γ W) ∧
        (JointWindowHitTwice κ a b F Γ W ↔
          JointWindowHitTwice κ a b h Γ W ∨ HitThroughBothTags κ a b h Γ W)

/-! ## (H3) and (H4): the criterion -/

/-- **(H3) The exact η criterion, for the capped hitting function on joint patterns**
(generated, proved in `CaseTyped.CoproductEtaProofs`: `etaCriterionJointHitting_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #541, item 7: "a direct exact eta
criterion from the key-splitting argument: for every joint window on sum×output, a sole original
hitting occurrence must not contribute a hit through both tags"; the brief of this step, (H3)):
in the setting of `etaKeySplitting`,
- `h` and `F` have the same capped hitting function on joint patterns (`SameJointHitting`) iff
  for no typed pattern `W` of `(B + C) × A` exactly one star of `h` hits `W` and that star hits
  it through both tags (`EtaCriterion`);
- and that criterion holds iff every typed pattern of `(B + C) × A` that one star of `h` hits
  through both tags is hit by two distinct stars of `h` (`EtaCriterionTwoStars`).

By hand, from (H2), at the typed patterns: "some star hits" always agrees, and "two distinct
stars hit" disagrees exactly where one star of `h` hits through both tags and no two distinct
stars of `h` hit. For every selected execution and every copairing; no `HMGU`. It is η for the
supplied injections and the supplied copairing, up to the invariant: nothing is said of another
candidate coproduct. -/
def etaCriterionJointHitting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h →
      SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
        (SameJointHitting κ a b h F ↔ EtaCriterion κ a b h) ∧
        (EtaCriterion κ a b h ↔ EtaCriterionTwoStars κ a b h)

/-- **(H4) η up to the one-hole contexts with pairing** (generated, proved in
`CaseTyped.CoproductEtaProofs`: `etaPairingContextEquiv_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the brief of this step, (H4): "h and F are PairingContextEquiv iff
the criterion holds, with the hypotheses that the two directions take said: soundness takes none,
and completeness takes HMGU and a product atom, as #541's (R5)"): in the setting of
`etaKeySplitting`,
- *soundness*: if the criterion holds (`EtaCriterion`), `h` and `F` are equivalent in every
  one-hole context with pairing (`PairingContextEquiv`). No hypothesis: (H3), then #537's
  `pairingContextSoundness`.
- *completeness*: with principal unifiers (`HMGU`) and an atom `d` of sort `A × (B + C)` or of
  sort `(B + C) × A`, if `h` and `F` are equivalent in every one-hole context with pairing, the
  criterion holds. #541's `pairingContextCompletenessClosedEndpoints`, then (H3).

`HMGU` makes the reading context's results exist, and the product atom is where its pairing
lands; no atom of sort `1` is asked. The second clause is full abstraction where the assignment
has such an atom, not a characterisation at every assignment, and no product type is formed.
For every selected execution and every copairing. This is η for the supplied injections and the
supplied copairing: where the criterion fails it is their η that fails, and not the existence of
a coproduct up to `PairingContextEquiv`. -/
def etaPairingContextEquiv : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h →
      SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
        (EtaCriterion κ a b h → PairingContextEquiv κ a b h F) ∧
        (HMGU → ∀ d : Nat,
          (κ d = some (.prod A (.sum B C)) ∨ κ d = some (.prod (.sum B C) A)) →
          PairingContextEquiv κ a b h F → EtaCriterion κ a b h)

/-! ## The exact one-pattern restriction, where it has a pair -/

/-- **The window of a joint pattern at `(B + C) × A`, restricted to a summand, is one typed
pattern's window exactly when it has a pair** (generated, proved in
`CaseTyped.CoproductEtaProofs`: `summandPatternRestriction_holds`; ledger G1.comp, given S0.*;
the review of #541, item 5:
"Nonempty exact pattern restriction is worth proving separately by decomposing W into pair(P,Q);
when P is a variable of sum sort, specialize it to the chosen tag of a fresh variable THROUGHOUT
P and Q, preserving any shared occurrences in Q; constructor cases use tag inversion. A
whole-product variable first reduces to independent typed component variables"; the brief of
this step, item 5): for a typed pattern `W` of `T_{(B + C) × A}` under `Γ`, and either tag, the
pairs `(u, z)` such that `pair(inl u, z)`, or `pair(inr u, z)`, is a closed instance of `W`
(`CoproductContexts.summandWindow` of `PairingContexts.jointWindow`) include some pair iff they
are the window of one typed pattern of `T_{B × A}`, or of `T_{C × A}`, under some sort context.

#541's `CoproductJointContexts.summandInterpolation` proves the two-point property of that
restriction, which is what the counting uses, and notes that "one pattern's window" is false
where the restriction is empty: the window of `pair(inl P₀, Q)` has no pair under `inr`, and a
typed pattern at generated types has an instance. This is the exact form. By hand, the review's:
`W` has the window of a pair `pair(P, Q)` under one context; where `P` is `inl P₀`, or
`inr P₀`, the restriction to its own tag is the window of `pair(P₀, Q)`, and the restriction to
the other tag is empty; where `P` is a variable of the sum sort, the restriction is the window
of the pattern with that variable set to the tag of a variable of the summand's sort, in `P` and
in `Q` at once, so that an occurrence shared with `Q` stays shared. No unification and no
`HMGU`. -/
def summandPatternRestriction : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (c₀ : Bool) (Γ : SortCtx genSignature)
    (W : Term signature), InT genSignature Γ (.prod (.sum B C) A) W →
      ((∃ u z, CoproductContexts.summandWindow c₀ (PairingContexts.jointWindow Γ W) u z) ↔
        ∃ (Γ' : SortCtx genSignature) (W' : Term signature),
          InT genSignature Γ' (.prod (projSort c₀ B C) A) W' ∧
          ∀ u z, PairingContexts.jointWindow Γ' W' u z ↔
            CoproductContexts.summandWindow c₀ (PairingContexts.jointWindow Γ W) u z)

/-! ## (H5): the fixtures, stated -/

/-- **Fixture: at #534's arrow `2 → 1` the criterion fails** (calibration, proved in
`CaseTyped.CoproductJointContextCalibration`: `fixtureEtaCriterionFails_holds`; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, (H5): "At #534's fixture the
criterion fails, which gives (a)'s first clause again"): at a typing with atoms `a` of sort `2`
and `b` of sort `1`, for `h = toUnitArrow`, the one generic star `x ↦ ⋆`,
- the pattern `pair(x, ⋆)`, `x` the variable of `2`, is a typed pattern of `2 × 1`;
- exactly one star of `h` hits it, and it hits it through both tags
  (`SoleStarThroughBothTags`): at `(inl ⋆, ⋆)` and at `(inr ⋆, ⋆)`;
- so the criterion fails at `h` (`EtaCriterion`);
- so, for all selected composites `E₁` and `E₂` of the injections with `h` and every copairing
  `F` of them, `h` and `F` do not have the same capped hitting function on joint patterns, by
  (H3); and, with principal unifiers (`HMGU`) and an atom of sort `1 × 2` or `2 × 1`, they are
  not equivalent in the one-hole contexts with pairing, by (H4).

The last clause is the failure of η up to `PairingContextEquiv` that
`CaseTyped.CoproductJointContextCalibration`'s `calEtaMediator_joined` proves by inclusion, with
no atom of a product sort; here it is read off the criterion, whose completeness takes one. A
failure for the supplied injections and copairing, not the nonexistence of every coproduct. -/
def fixtureEtaCriterionFails : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some Fixtures.two →
    κ b = some .one →
      InT genSignature (genericCtx Fixtures.two) (.prod Fixtures.two .one)
        (pairTerm X unitTerm) ∧
      SoleStarThroughBothTags κ a b toUnitArrow (genericCtx Fixtures.two) (pairTerm X unitTerm) ∧
      ¬ EtaCriterion κ a b toUnitArrow ∧
      ∀ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ →
        SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ →
        CopairOf (rootSite 0) E₁ E₂ F →
          ¬ SameJointHitting κ a b toUnitArrow F ∧
          (HMGU → ∀ d : Nat, (κ d = some (.prod .one Fixtures.two) ∨
              κ d = some (.prod Fixtures.two .one)) →
            ¬ PairingContextEquiv κ a b toUnitArrow F)

/-- **Fixture: an arrow that is no copairing, at which the criterion and η hold** (calibration,
proved in `CaseTyped.CoproductJointContextCalibration`: `fixtureEtaCriterionHolds_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this step, (H5): "one fixture where it
holds and η holds, with an arrow that is no copairing by construction"): at a typing with atoms
`a` and `b` of sort `2`, for `h` the table of the rows `(x, y)` and `(x, x)`, the two stars
`x ↦ y` and `x ↦ x` at `2 → 2`,
- `h` is a per-star arrow `2 → 2`;
- *no copairing, by construction*: its star `x ↦ y` relates an input under each tag, `inl ⋆` to
  `inr ⋆` and `inr ⋆` to `inl ⋆`; so `h` is a copairing of no two per-star arrows, each star of
  a copairing relating inputs under one tag only;
- the criterion holds at `h` (`EtaCriterion`): a typed pattern of `2 × 2` that the star `x ↦ y`
  hits through both tags holds `(inl ⋆, inl ⋆)` or `(inr ⋆, inr ⋆)`, where the star `x ↦ x`
  hits it too, and a pattern that `x ↦ x` hits is hit by `x ↦ y`;
- so, for all selected composites `E₁` and `E₂` of the injections with `h` and every copairing
  `F` of them, `h` and `F` have the same capped hitting function on joint patterns, by (H3), and
  are equivalent in every one-hole context with pairing, by (H4), with no `HMGU`;
- *the equivalence is not between two arrows that the pole rejects everywhere*: the closed
  pattern `pair(inl ⋆, inr ⋆)` is hit by a star of `h`, and by no two distinct stars.

The typed patterns of `2 × 2` through `(inl ⋆, inr ⋆)` and `(inr ⋆, inl ⋆)` hold every pair, the
two pairs disagreeing at both components. `h` is ill-split, its two stars relating one input, and
is no member: by hand, an arrow with no two stars at one input passes the criterion only if each
of its stars relates inputs under one tag. That the restrictions exist under `HMGU` is
`etaCopairingsExist`. -/
def fixtureEtaCriterionHolds : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some Fixtures.two →
    κ b = some Fixtures.two →
      PerStarArrow κ a b (rowTable [(X, .var 1), (X, X)]) ∧
      (StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 0 (inlTerm unitTerm)
          (inrTerm unitTerm) ∧
        StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 0 (inrTerm unitTerm)
          (inlTerm unitTerm)) ∧
      (∀ f g, PerStarArrow (arrowTyping .one Fixtures.two) 0 1 f →
        PerStarArrow (arrowTyping .one Fixtures.two) 0 1 g →
        ¬ CopairOf (rootSite 0) f g (rowTable [(X, .var 1), (X, X)])) ∧
      EtaCriterion κ a b (rowTable [(X, .var 1), (X, X)]) ∧
      (∀ E₁ E₂ F,
        SelectedCompositeExecution a (injArrow false) (rowTable [(X, .var 1), (X, X)]) E₁ →
        SelectedCompositeExecution a (injArrow true) (rowTable [(X, .var 1), (X, X)]) E₂ →
        CopairOf (rootSite 0) E₁ E₂ F →
          SameJointHitting κ a b (rowTable [(X, .var 1), (X, X)]) F ∧
          PairingContextEquiv κ a b (rowTable [(X, .var 1), (X, X)]) F) ∧
      (JointWindowHit κ a b (rowTable [(X, .var 1), (X, X)]) (fun _ => none)
          (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∧
        ¬ JointWindowHitTwice κ a b (rowTable [(X, .var 1), (X, X)]) (fun _ => none)
          (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)))

/-! ## The second part: is any generated type terminal?

Added after the statements above were proved, and stated before its own proofs; the code above
is unchanged. #529 proves that `1` is terminal for the case-defined arrows up to `≃_c`
(`toUnitArrow_terminal_at`), and #534 that the arrow `2 → 1` is not the only member up to
`ContextEquiv`. The review of #541, item 7: "the supplied unit terminal arrow is not unique under
this observation, but any-terminal-object nonexistence needs a separate proof." The statements
below are that proof's, for the per-star arrows. -/

/-- **A generated type is terminal, for a class of arrows up to a relation** (support; ledger
S0.interface; the brief of this step, item 4: "Say what 'terminal' quantifies over: which
arrows, and which relation"): `T` is terminal for the arrows `Arr` up to `R` when, at every
assignment `κ`, from every atom `a` of a generated type `A` to every atom `t` of sort `T`, there
is an arrow of the class to which every arrow of the class is related by `R`, at that
assignment.

It quantifies over
- *the assignments and the atoms*: every `κ`, every sorted atom `a`, and every atom `t` of
  sort `T`; `R` is read at `κ`, so a relation defined by the contexts of the grammar quantifies
  over the contexts that `κ` allows;
- *the arrows*: the constellations `f` with `Arr κ a t f`; for the per-star arrows,
  `PerStarArrow`, with or without a star, members or not;
- *the relation*: `R κ a t`, between raw constellations, from each arrow of the class to the
  chosen one. `R` need not be an equivalence relation, and no quotient is taken.

It is #529's `CoproductContexts.noInitialGeneratedType`'s notion, dual and with the class and
the relation as parameters. An object of no category: none is defined here. -/
def TerminalFor
    (Arr : (Nat → Option (CaseSort genSignature.Base)) → Nat → Nat →
      RawConstellation signature → Prop)
    (R : (Nat → Option (CaseSort genSignature.Base)) → Nat → Nat →
      RawConstellation signature → RawConstellation signature → Prop)
    (T : CaseSort genSignature.Base) : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (A : CaseSort genSignature.Base), κ a = some A → κ t = some T →
      ∃ f, Arr κ a t f ∧ ∀ g, Arr κ a t g → R κ a t g f

/-- **The notion, read at the known case: `1` is terminal for the case-defined arrows up to
`≃_c`** (calibration, proved in `CaseTyped.CoproductEtaProofs`: `terminalForReadsUnit_holds`;
ledger G1.comp, given S0.* and S1.syntax): `TerminalFor`, at the case-defined arrows and `≃_c`,
holds of
`1`. This is #529's `toUnitArrow_terminal_at` in this module's words, and it is stated to fix
what `TerminalFor` means: nothing new is said of the case-defined arrows. -/
def terminalForReadsUnit : Prop :=
  TerminalFor (fun κ a b f => CaseArrow κ a b f) (fun κ a b => EquivC (arrowLocation κ a b))
    .one

/-- **Between any two generated types there are two per-star arrows that are not `≃_c`**
(generated, proved in `CaseTyped.CoproductEtaProofs`: `perStarArrowsApart_holds`; ledger
G1.comp, given S0.*): at every assignment, from every atom `a` of a generated type `A` to every
atom `t` of a generated type `T`, there are two per-star arrows `A → T` that the pole separates.

By hand: a constant arrow, a member, and its star taken twice, an arrow with ill-shaped splits,
which fails every test. No context is taken, and no `HMGU`. The per-star arrows are the arrows of
the contextual relations, and they are not all members: so uniqueness up to `≃_c`, which holds
among the members of `⊢ A^⊥, 1` (#534's `unitUniquenessMembers`), fails among them at every pair
of types, for a reason that is not contextual. -/
def perStarArrowsApart : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (A T : CaseSort genSignature.Base), κ a = some A → κ t = some T →
    ∃ f g, PerStarArrow κ a t f ∧ PerStarArrow κ a t g ∧ ¬ EquivC (arrowLocation κ a t) f g

/-- **No generated type is terminal for the per-star arrows, up to `≃_c`, up to `ContextEquiv`
or up to `PairingContextEquiv`** (generated, proved in `CaseTyped.CoproductEtaProofs`:
`noTerminalPerStar_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this
step, item 4: "no generated type is terminal up to ContextEquiv … State it, statement
first, for per-star arrows up to ContextEquiv and up to PairingContextEquiv"; the review of #541,
item 7: "any-terminal-object nonexistence needs a separate proof"): for every generated type
`T`, `T` is not terminal (`TerminalFor`) for the per-star arrows up to `≃_c`; nor up to
`ContextEquiv`; nor up to `PairingContextEquiv`.

By hand: the two relations of the contexts lie inside `≃_c`, at the hole; an arrow to which
every per-star arrow is related would be `≃_c` to two per-star arrows that are not `≃_c`
(`perStarArrowsApart`), `≃_c` being symmetric and transitive. **No `HMGU`**: no context has to
exist, the failure being at `≃_c` already.

So the answer is no, and for the per-star arrows it is not a matter of the refinement: it is the
non-members among them. What the contexts add is `constantSplitApart`. Nothing is said of the
case-defined arrows, among which `1` is terminal up to `≃_c`; no category is defined, and the
nonexistence of a coproduct is not addressed. -/
def noTerminalPerStar : Prop :=
  ∀ T : CaseSort genSignature.Base,
    ¬ TerminalFor PerStarArrow (fun κ a b => EquivC (arrowLocation κ a b)) T ∧
    ¬ TerminalFor PerStarArrow ContextEquiv T ∧
    ¬ TerminalFor PerStarArrow PairingContextEquiv T

/-- **The generic constant and the split constant, from `2`, are `≃_c` and not
context-equivalent** (generated, proved in `CaseTyped.CoproductEtaProofs`:
`constantSplitApart_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief
of this step, item 4, by hand: "From 2 into any inhabited T, the generic constant star and the
two split constant stars are per-star arrows that the generic point in front separates"): at
every typing with an atom `a` of sort `2` and an atom `t` of a generated type `T`, for every
closed value `v` of `T`, the constant arrow `x ↦ v`, one generic star
(`CoproductContexts.constArrow`), and the split constant, the two stars `inl ⋆ ↦ v` and
`inr ⋆ ↦ v` (the ground split of the values of `2`),
1. are case-defined arrows `2 → T`, and `≃_c`: they have one relation;
2. do not have the same capped hitting function on rectangles (`SameHitting`): the window of the
   variable of `2` and of `v` is hit by one star of the first and by two of the second;
3. under `HMGU`, are not context-equivalent (`ContextEquiv`), and so are not equivalent in the
   one-hole contexts with pairing (`PairingContextEquiv`), which lies inside.

`HMGU` is a hypothesis of clause 3 only, where a separating context's results must exist; it is
#537's reading with closed endpoints (`contextEquivIffSameHittingClosedEndpoints`), which asks
no atom of sort `1`, where the hand argument's generic point in front asks one. Every generated
type has a closed value, so this is at every `T`.

So the arrows into any generated type are not unique up to the two contextual relations even
between two arrows that the pole identifies: #534's failure of the unit arrow's uniqueness, at
every target. A statement about two named arrows and the relations `≃_c`, `SameHitting`,
`ContextEquiv` and `PairingContextEquiv`. No terminal object is claimed or refuted among the
case-defined arrows, where no contextual relation is defined as an equality of arrows; the
extensional `CaseHom` stays apart. -/
def constantSplitApart : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base) (v : Term signature), κ a = some Fixtures.two →
    κ t = some T → IsValue genSignature T v →
      (CaseArrow κ a t (CoproductContexts.constArrow v) ∧
        CaseArrow κ a t (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        EquivC (arrowLocation κ a t) (CoproductContexts.constArrow v)
          (groundSplit (genValues Fixtures.two) fun _ => v)) ∧
      ¬ SameHitting κ a t (CoproductContexts.constArrow v)
        (groundSplit (genValues Fixtures.two) fun _ => v) ∧
      (HMGU →
        ¬ ContextEquiv κ a t (CoproductContexts.constArrow v)
          (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        ¬ PairingContextEquiv κ a t (CoproductContexts.constArrow v)
          (groundSplit (genValues Fixtures.two) fun _ => v))

end CoproductEta

end TranscendentalSyntax.MLL.CaseTyped
