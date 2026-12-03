import Experiments.CaseTyped.ContextualCongruenceLaws
import Experiments.CaseTyped.ProductPairing

/-!
# R_c⁺: contexts with pairing, and the capped hitting function on joint patterns, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues the contextual-congruence track
(`CaseTyped.ContextualCongruence`, #526, with its laws in `CaseTyped.ContextualCongruenceLaws`,
#533) to contexts that also pair with a fixed arrow (`CaseTyped.ProductPairing`, #532). It is a
statement-first specification, as that track's was: the definitions, and every target and fixture
as a `def … : Prop`, stated before any proof. The proofs are in `CaseTyped.PairingContextProofs`,
the fixture's in `CaseTyped.PairingContextCalibration`; each docstring names its proof. Every
statement here is proved. The module was written in three parts, each stated before its own
proofs and none changing the code of the parts before it: the invariant with (J1) to (J7); the
grammar of one-hole contexts as data; and the completeness of #526 with no atom of sort `1`.

**The question.** #526 characterises the contexts built by selected composition alone: two
per-star arrows `A → B` are interchangeable in them exactly when they have the same capped hitting
function on the *rectangles* `P × Q` of typed patterns (`SameHitting`). The product-context note
(7357204609) computes, in a bounded abstract model, that a context which also pairs with a fixed
arrow reads more: the identity star with the star `l ↦ r`, against the three stars `l ↦ l`,
`l ↦ r` and `r ↦ r`, agree on every rectangle, and the context "pair with the identity, then the
guard `pair(y, y)`" tells them apart (`CaseTyped.PairingContextCalibration`'s
`calPairingContext_joined`, in Lean). The note predicts the invariant for contexts with pairing:
the capped hitting function on *all* typed patterns of the product sort `A × B`, a rectangle being
a pattern `pair(P, Q)` whose two components share no variable, and the diagonal `pair(y, y)` the
smallest pattern that is none. This module states that invariant and what is to be proved of it.

**What it defines.**
- *The invariant* `SameJointHitting F F′`: for every typed pattern `W` of the product sort
  `A × B`, under its own sort context, some star of `F` relates a pair that is an instance of `W`
  iff some star of `F′` does, and two distinct stars of `F` do iff two distinct stars of `F′` do
  (`StarHitsJointWindow`, `JointWindowHit`, `JointWindowHitTwice`, over #526's `StarRelates`).
  No count is taken, as for `SameHitting`.
- *For the bundled statement*, in the namespace `PairingContexts`:
  `PairingContexts.PerStarSameJointHitting`, the invariant restricted to the per-star arrows
  between generated types, and `PairingContexts.RespectedByFormers`, the relations inside `≃_c`
  that the four one-hole formers keep: selected composition with a per-star arrow on the left and
  on the right (#533's `RespectedInsideEquivC`), and the selected pairing with a fixed per-star
  arrow, the hole on the left and on the right.
- *The grammar, as data*: `PairingContexts.Context κ a b a' b'`, the one-hole contexts that take
  an arrow at the atoms `(a, b)` to one at `(a', b')`, built from the hole by those four formers,
  each carrying its typing; `PairingContexts.Context.Sends`, what a context sends an arrow to, a
  relation, since executions are not functions; and `PairingContextEquiv`, "every result of `F` is
  `≃_c` to every result of `F′`", in every context of the grammar. **The hole occurs exactly
  once:** the fixed arrows are constants. Contexts with several holes are not specified.

**The setting, fixed for every statement.**
- *The domain*: the generated types and the per-star arrows of #503 (`PerStarArrow`), with or
  without a star, over the atoms of one assignment `κ`.
- *Composition* is the selected execution (`SelectedCompositeExecution`, #512), and *pairing* the
  selected pairing (`SelectedPairingExecution`, #532): with a star in each factor it is the
  ordinary pairing by execution, and with an empty factor it is the empty constellation.
- *The typing of a pairing, in one assignment*: for `F : A → B` at the atoms `a` and `b` and
  `G : A → C` at `a` and `c`, a pairing `⟨F, G⟩ : A → B × C` stands at `a` and an atom `d` with
  `κ d = B × C`. The pairing's own atoms are immaterial (`pairingExecution_cutAtom`); what a
  statement reads of `κ` is the sorts of the atoms it names.
- *The observation* is the pole alone: `EquivC` at the result's location. No class count and no
  new pole enters a definition.
- *Quantifiers*: every statement about composites or pairings holds for every selected execution
  of each side. Existence is stated apart, under `HMGU`.

**What it states.** None is proved here; all are proved in the two modules named above.
- *Existence, apart* (`selectedPairingsExist`): a selected pairing of per-star arrows exists under
  `HMGU`; every one is a per-star arrow `A → B × C` whose relation pairs the factors' on one
  input.
- (J1) `jointHittingRefinesRectangles`: `SameJointHitting` gives `SameHitting`. The fixture
  `Fixtures.fixtureJointHittingStrict`: the pair of the product-context note has `SameHitting` and
  not `SameJointHitting`, at the diagonal.
- (J2) `jointHittingEquivC`: per-star arrows with `SameJointHitting` are `≃_c`.
- (J3) `jointHittingSelected`: selected composition keeps `SameJointHitting`, on each side, for
  every execution.
- (J4) `jointHittingPairing`: the selected pairing with a fixed per-star arrow keeps it, with the
  hole on either side, for every execution.
- (J5) `jointWindowRead`: the context "pair with the identity; the generic point in front; the
  guard `pair(Q, P)` with output `⋆` behind" reads the count of the stars of `F` that hit the
  joint pattern `pair(P, Q)`: its result has no star, one star or several as `F` has none, one or
  several such stars, and is then the empty constellation, a member of `⊢ 1^⊥, 1`, or a
  constellation that fails every test. `jointHittingSeparation`: two results that are `≃_c` come
  from arrows with the same capped count there; so arrows without `SameJointHitting` are
  separated by such a context. Existence apart, under `HMGU`.
- (J6) `jointHittingGreatest`: the bundle. On the per-star arrows between generated types,
  `SameJointHitting` lies inside `≃_c`, is an equivalence relation, is kept by the four formers,
  and contains every relation inside `≃_c` that they keep; and it refines `SameHitting`.
- (J7) `jointHittingOfPointCover`: two arrows that cover each other (`PointCover`) have
  `SameJointHitting`.
- *The grammar*: `pairingContextSoundness`, `SameJointHitting` gives `PairingContextEquiv`, at
  any depth; `pairingContextCompleteness`, the converse, under `HMGU` with the two atoms;
  `pairingContextGreatest`, `PairingContextEquiv` is the greatest relation inside `≃_c` that the
  four formers keep, with no hypothesis, it refines `ContextEquiv`, and on per-star arrows it is
  `SameJointHitting` under `HMGU` with the two atoms.
- *With no atom of sort `1`*: `hittingSeparationClosedEndpoints`, two per-star arrows `A → B`
  without `SameHitting` are separated by a two-sided context by composition that starts at `A`
  and ends at `B`; `contextEquivIffSameHittingClosedEndpoints`, so #526's iff holds under `HMGU`
  alone.

**Where `HMGU` and the atoms enter the statements.** `HMGU` is a hypothesis of existence only: of
`selectedPairingsExist`'s first clause, of the existence clauses of (J5), of (J6)'s greatest
clause and of `pairingContextCompleteness`, which need the separating composites to exist, and of
the direction from the contexts to the invariant in the two statements with no atom of sort `1`.
(J1), (J2), (J3), (J4), (J7) and `pairingContextSoundness` are stated with no `HMGU`: the hand
argument for (J3) and (J4) pulls a window back through a star, and this specification does not
grant it a most general unifier of two typed patterns. They are proved with none: the proofs read
the pull-back two pairs at a time through anti-unifiers (#526's T1), and never show it to be one
typed pattern's instances. An atom of sort `1`
and an atom of the product sort `B × A` are hypotheses of (J5) and of (J6)'s greatest clause: the
separating context starts and ends at `1`, and its pairing lands at `B × A`.

**Source contract.**
- The brief of this step (porter C2, wave 6 of #58's C3 programme), item 2, which fixes the
  invariant's wording ("for every typed pattern W of the product sort A × B, under its own sort
  context, some star of F relates a pair that is an instance of W iff some star of F′ does, and
  two distinct stars of F do iff two distinct stars of F′ do") and the targets (J1) to (J7); item
  3, for the grammar ("contexts with one hole, built from the hole by selected composition with a
  per-star arrow on either side and by pairing with a fixed per-star arrow on either side; what it
  is for a context to send an arrow to a constellation, as a relation, since executions are not
  functions; and the equivalence 'every result of F is ≃_c to every result of F′'. Then: it is
  the relation of (J6)"); and item 4, for the atom of sort `1`.
- The review of #532 (review 6165622414), item 7: "General next target: typed joint-pattern
  hitting at A×B, pullback of a window through a fixed per-star context via scoped unification
  (including typing, empty/no-solution and singleton sorts), capped sum transport, and
  completeness via reading each joint window using pairing with identity and a typed guard. Test
  nested contexts, empty factors and witness independence. State whether the grammar permits
  multiple occurrences of the hole; prove one-hole congruence first".
- The review of #533 (review 6166037431), item 2: "mutual PointCover preserves one/two hits for
  ANY window of pairs, not just rectangles (via existing arbitrary-window SameHitsAt); the
  masked-star result therefore remains a promising sufficient rule for the joint-window invariant,
  but pairing congruence itself needs its own proof"; item 8: "investigate joint-pattern transport
  and completeness separately. Keep selected pairing closure over empty factors and bracketings
  explicit"; item 10: "general joint-pattern invariant (typed pullbacks through selected
  composition/pairing, arbitrary windows and empty cases, actual keys); test if the unit-atom
  premise can be removed using arbitrary closed endpoints and three distinct verdicts".
- The product-context note, #58 record 7357204609, "The invariant, and why", ll. 36–43: "A star
  A → B is one pattern of sort A × B, and a family is a multiset of them … Counts transport … Each
  count is read by one context: the one above, with z as the guard"; and ll. 25–34, "A smallest
  separated pair". The note computes in a bounded abstract model, which is not Lean: it is the
  source of the conjectures and evidence for them, and nowhere a checked result.
- The definitions it builds on: `SameHitting`, `StarRelates`, `ContextEquiv`, `oneStarArrow`
  (`CaseTyped.ContextualCongruence`); `PointCover` (`CaseTyped.ContextualCongruenceProofs`);
  `RespectedInsideEquivC` (`CaseTyped.ContextualCongruenceLaws`); `SelectedPairingExecution`
  (`CaseTyped.ProductPairing`). None is changed.

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`.
- Anything about the case-defined arrows. On them pairing respects `≃_c` (#519's
  `pairing_congr`), and the invariant's new content is on ill-split arrows only.
- A category, a quotient type or an identity type, or anything about univalence: this states one
  relation between raw per-star arrows and what four operations do to it.
- A context with more than one hole: each former has one hole, and a fixed arrow beside it, and
  the grammar's contexts have exactly one. The pairing of an arrow with itself is no context here.
- That (J5) and (J6)'s greatest clause hold at every assignment `κ`. They are full abstraction
  where `κ` has the sorts that the reading context uses, an atom of sort `1` and one of sort
  `B × A`. With no atom of a product sort the greatest clause fails
  (`calNoProductAtom_greatest`, in `CaseTyped.PairingContextCalibration`). That the atom must be
  of sort `B × A` is not shown: an atom of sort `A × B` supports the pairing in the other order,
  and other product atoms may suffice. No product type is formed. Whether the atom of sort `1`
  can be dropped is not stated; for the contexts by composition it can
  (`contextEquivIffSameHittingClosedEndpoints`).
- That the pole tells the empty constellation from an R_c-shaped arrow with a star outside
  `1 → 1`: the statements with closed endpoints are arranged not to need it.
- Anything about coproducts, at other sort signatures, or at R00 sites.
- A new pole or observation. `P_sh`, `≃_c`, Gate 0, `SelectedCompositeExecution`,
  `PairingExecution`, `SelectedPairingExecution`, `ContextEquiv`, `SameHitting` and every existing
  statement are unchanged.
- The product-context note's class counts (120 against 124, and the others): they are computed in
  a bounded abstract model, and are not checked results.

**Choices made here,** where the brief leaves something open.
- *One assignment `κ`*, and a pairing lands at a further atom `d` of the product sort. The
  library's pairing lemmas type the two factors at the same atoms under two assignments; here the
  three arrows are read at the atoms `(a, b)`, `(a, c)` and `(a, d)` of one, which the pairing's
  indifference to its atoms allows. So a statement about a pairing asks for an atom of the product
  sort, as #526's statements about a context from `1` ask for an atom of sort `1`.
- *`SameJointHitting`* is stated on every typed pattern of sort `A × B`, a variable of that sort
  included, and without a count, as `SameHitting` is.
- *The pairing* is the selected one everywhere, so that a factor with no star is covered; (J4)
  states both orders, `⟨F, G⟩` and `⟨G, F⟩`.
- *(J5)'s context* is #532's fixture with the diagonal replaced by any joint pattern: the pairing
  `⟨F, id⟩ : A → B × A`, with the guard read at `B × A`, so the joint pattern `pair(P, Q)` of
  `A × B` gives the guard `pair(Q, P)`. The patterns are given by their two components under one
  sort context; a variable of sort `A × B` has the instances of a pair of two variables. The
  identity is `oneStarArrow X X`, at the atoms `(a, a)`; the generic point is
  `oneStarArrow ⋆ X`.
- *(J5) is two statements*: what the context reads on one arrow (`jointWindowRead`), and the
  comparison of two arrows (`jointHittingSeparation`). The first states the count on the stars of
  the result (`Occurs`), and the three verdicts.
- *(J6)'s relations* are indexed by the atoms of one `κ`, as #533's `RespectedInsideEquivC` is,
  which its first component is. The equivalence clauses are in the bundle; they take no
  hypothesis.
- *(J1)'s fixture* is spelled out on `rowTable`, since no statement module imports a calibration
  module: the two tables are `calIdentityLR` and `calThreePoints`
  (`CaseTyped.ContextualCongruenceLawsCalibration`), which are `calDiagSplit` and `calTriple`
  (`CaseTyped.PerStarPairingCalibration`).
- *The grammar is an indexed family*, `Context κ a b a' b'`, whose formers carry their typing as
  arguments: the sorts of their atoms and the per-star typing of their fixed arrow. A context is
  written from the hole outwards: the outermost former is applied last. `Sends` is defined by
  recursion on the context, with `E = F` at the hole.
- *`PairingContextEquiv`* has no clause for `≃_c` apart: the hole is a context.
- *The statements with no atom of sort `1`* are about the contexts by composition, #526's, and
  their contexts stand at the two arrows' own atoms, `(a, a)` and `(b, b)`.

**Choice.** `SelectedCompositeExecution` and `SelectedPairingExecution` depend on
`Classical.choice` in the library, so every definition and statement here that mentions a selected
composite or pairing does, fourteen of the 29 declarations: `PairingContexts.RespectedByFormers`,
`PairingContexts.Context.Sends`, `PairingContextEquiv`, `selectedPairingsExist`,
`jointHittingSelected`, `jointHittingPairing`, `jointWindowRead`, `jointHittingSeparation`,
`jointHittingGreatest`, `pairingContextSoundness`, `pairingContextCompleteness`,
`pairingContextGreatest`, `hittingSeparationClosedEndpoints` and
`contextEquivIffSameHittingClosedEndpoints`. `StarHitsJointWindow`, `JointWindowHit`,
`JointWindowHitTwice`, `SameJointHitting`, `PairingContexts.PerStarSameJointHitting`,
`PairingContexts.Context` with its five constructors, `jointHittingRefinesRectangles`,
`jointHittingEquivC`,
`jointHittingOfPointCover` and the fixture's statement depend on `propext` and `Quot.sound` at
most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: the invariant's four
definitions (S0.sequent); the bundle's two relations, the grammar `PairingContexts.Context` with
its constructors, `PairingContexts.Context.Sends` and `PairingContextEquiv` (S0.interface).
Generated here, each stated here and proved in `CaseTyped.PairingContextProofs`, none a target
row, since in the base scope target rows stand only in `CaseTyped.Targets`:
`jointHittingRefinesRectangles` and `jointHittingOfPointCover` (G1.comp, given S0.*);
`jointHittingEquivC` (G1.eqc, given S0.*); `jointHittingSelected` (G1.comp, given S0.* and
S1.wire); `jointHittingPairing` and `pairingContextSoundness` (G1.comp, given S0.*, S1.syntax and
S1.wire); `selectedPairingsExist`, `jointWindowRead`, `jointHittingSeparation`,
`jointHittingGreatest`, `pairingContextCompleteness` and `pairingContextGreatest` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU); `hittingSeparationClosedEndpoints` and
`contextEquivIffSameHittingClosedEndpoints` (G1.comp, given S0.*, S1.wire and L.hMGU).
Calibration: `Fixtures.fixtureJointHittingStrict` (G1.comp, given S0.*), proved in
`CaseTyped.PairingContextCalibration`.

**Imports.** `CaseTyped.ContextualCongruenceLaws`, for `RespectedInsideEquivC`; through it
`CaseTyped.ContextualCongruenceProofs` (`PointCover`), `CaseTyped.ContextualCongruence`
(`SameHitting`, `StarRelates`, `oneStarArrow`), `CaseTyped.CutDischarge`
(`SelectedCompositeExecution`, `rowTable`), `CaseTyped.Exactness` (`genericCtx`) and
`CaseTyped.Targets` (`Fixtures.two`). `CaseTyped.ProductPairing`, for
`SelectedPairingExecution`. No calibration module, and no module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The invariant: the capped hitting function on joint patterns -/

section JointHitting

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **Star `k` of `F` has a pair inside the joint pattern `W`** (support; ledger S0.sequent; the
brief of this step: "some star of F relates a pair that is an instance of W"): the star relates
(`StarRelates`) some `x` to some `z` such that `pair(x, z)` is a closed instance of `W` under its
sort context `Γ`. `W` is meant to be a typed pattern of the product sort `A × B`; the two
components of the pair may share variables of `W`, which a rectangle (`StarHitsWindow`) does not
allow. -/
def StarHitsJointWindow (a b : Nat) (F : RawConstellation signature) (Γ : SortCtx genSignature)
    (W : Term signature) (k : Nat) : Prop :=
  ∃ x z, InstanceSet genSignature Γ W (pairTerm x z) ∧ StarRelates κ a b F k x z

/-- **Some star of `F` has a pair inside the joint pattern** (support; ledger S0.sequent): the
hitting number is not zero. -/
def JointWindowHit (a b : Nat) (F : RawConstellation signature) (Γ : SortCtx genSignature)
    (W : Term signature) : Prop :=
  ∃ k, StarHitsJointWindow κ a b F Γ W k

/-- **Two distinct stars of `F` have a pair inside the joint pattern** (support; ledger
S0.sequent): the hitting number is more than one. Distinct stars are distinct indices: two equal
stars count twice. -/
def JointWindowHitTwice (a b : Nat) (F : RawConstellation signature) (Γ : SortCtx genSignature)
    (W : Term signature) : Prop :=
  ∃ k k', k ≠ k' ∧ StarHitsJointWindow κ a b F Γ W k ∧ StarHitsJointWindow κ a b F Γ W k'

/-- **The same capped hitting function on joint patterns** (support; ledger S0.sequent; the brief
of this step: "for every typed pattern W of the product sort A × B, under its own sort context,
some star of F relates a pair that is an instance of W iff some star of F′ does, and two distinct
stars of F do iff two distinct stars of F′ do"; the product-context note, #58 record 7357204609,
l. 9: "the capped hitting function on all patterns of A × B"): for every typed pattern `W` of
`T_{A × B}`, `F` has a star hitting it iff `F'` has one, and `F` has two distinct stars hitting it
iff `F'` has two. No count is taken: none is "no `JointWindowHit`", one is "`JointWindowHit` and
no `JointWindowHitTwice`", several is `JointWindowHitTwice`. A rectangle of `SameHitting` is the
pattern `pair(P, Q)` with the variables of `P` and of `Q` apart; the diagonal `pair(y, y)` is the
smallest pattern that is no rectangle. A relation between raw constellations: no quotient is
taken. -/
def SameJointHitting (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  ∀ (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ (Γ : SortCtx genSignature) (W : Term signature), InT genSignature Γ (.prod A B) W →
      (JointWindowHit κ a b F Γ W ↔ JointWindowHit κ a b F' Γ W) ∧
        (JointWindowHitTwice κ a b F Γ W ↔ JointWindowHitTwice κ a b F' Γ W)

end JointHitting

/-! ## The relations of the bundled statement -/

namespace PairingContexts

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **The same capped hitting function on joint patterns, on the per-star arrows between generated
types** (support; ledger S0.interface): `F` and `F'` are per-star arrows from `a` to `b`, atoms
that `κ` sorts, and have the same capped hitting function on joint patterns. The restriction is
written into the relation so that it can be one of the relations of `RespectedByFormers`, as
#533's `PerStarContextEquiv` is for `RespectedInsideEquivC`. A relation between raw
constellations: no quotient is taken. -/
def PerStarSameJointHitting (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  (∃ A, κ a = some A) ∧ (∃ B, κ b = some B) ∧ PerStarArrow κ a b F ∧ PerStarArrow κ a b F' ∧
    SameJointHitting κ a b F F'

/-- **A relation inside `≃_c` that the four one-hole formers keep** (support; ledger S0.interface;
the brief of this step, (J6): "every relation inside ≃_c that those four operations keep"): a
relation `R` between constellations, at each pair of atoms, such that
- it is inside `≃_c`, and every selected composite with a per-star arrow on the left, and on the
  right, keeps it (#533's `RespectedInsideEquivC`);
- every selected pairing with a fixed per-star arrow `G : A → C` keeps it, the hole on the left:
  if `R` relates `F` and `F'` at `(a, b)`, it relates every selected pairing `⟨F, G⟩` and every
  selected pairing `⟨F', G⟩` at `(a, d)`, `d` an atom of sort `B × C`;
- and the hole on the right: it relates every `⟨G, F⟩` and every `⟨G, F'⟩`, at an atom of sort
  `C × B`.

Each former has one hole. Nothing is asked of the related constellations, and `R` need not be an
equivalence relation. Composition and pairing are the selected executions, for every execution of
each side. -/
def RespectedByFormers
    (R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop) : Prop :=
  RespectedInsideEquivC κ R ∧
    (∀ (a b c d : Nat) (B C : CaseSort genSignature.Base)
      (G F F' P P' : RawConstellation signature),
      κ b = some B → κ c = some C → κ d = some (.prod B C) → PerStarArrow κ a c G → R a b F F' →
      SelectedPairingExecution a F G P → SelectedPairingExecution a F' G P' → R a d P P') ∧
    ∀ (a b c d : Nat) (B C : CaseSort genSignature.Base)
      (G F F' P P' : RawConstellation signature),
      κ b = some B → κ c = some C → κ d = some (.prod C B) → PerStarArrow κ a c G → R a b F F' →
      SelectedPairingExecution a G F P → SelectedPairingExecution a G F' P' → R a d P P'

end PairingContexts

/-! ## Existence, stated apart -/

/-- **Selected pairings of per-star arrows exist, and are per-star arrows** (generated, proved in
`CaseTyped.PairingContextProofs`: `selectedPairingsExist_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and
L.hMGU; the brief of this step: "Existence apart, under HMGU"; the review of #533, item 8: "Keep
selected pairing closure over empty factors … explicit"): for per-star arrows `F : A → B`, at the
atoms `a` and `b`, and `G : A → C`, at `a` and `c`, between generated types, with or without a
star, and an atom `d` of sort `B × C`,
- with principal unifiers (`HMGU`), a selected pairing exists;
- every selected pairing is a per-star arrow `A → B × C`, at `a` and `d`, whose relation holds of
  `x` and `w` exactly when `w = pair(e₁, e₂)` with `(x, e₁)` in the relation of `F` and `(x, e₂)`
  in that of `G`.

So the statements below, which quantify over every selected pairing, do not hold by vacuity under
`HMGU`, and a pairing composes within the domain. The library has both facts under two
assignments on one pair of atoms (`exists_selectedPairingExecution`,
`pairing_execution_perStarArrow`, `selectedPairingExecution_eq_empty`); this is their form in one
assignment. -/
def selectedPairingsExist : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some (.prod B C) →
    ∀ F G, PerStarArrow κ a b F → PerStarArrow κ a c G →
      (HMGU → ∃ P, SelectedPairingExecution a F G P) ∧
      ∀ P, SelectedPairingExecution a F G P → PerStarArrow κ a d P ∧
        ∀ x w, ArrowRel genSignature (arrowLocation κ a d) (rootSite 0) (rootSite 1) P x w ↔
          ∃ e₁ e₂, w = pairTerm e₁ e₂ ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x e₁ ∧
            ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) G x e₂

/-! ## The targets, stated -/

/-- **(J1) The invariant refines the rectangle invariant** (generated, proved in
`CaseTyped.PairingContextProofs`: `jointHittingRefinesRectangles_holds`; ledger G1.comp, given
S0.*; the brief of this step, (J1):
"SameJointHitting → SameHitting"): two constellations with the same capped hitting function on
joint patterns have the same capped hitting function on rectangles. A rectangle of two typed
patterns, each under its own context, is the joint pattern of their pair once their variables are
renamed apart. That the refinement is strict is the fixture `Fixtures.fixtureJointHittingStrict`.
No hypothesis on the two constellations, and no `HMGU`. -/
def jointHittingRefinesRectangles : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature), SameJointHitting κ a b F F' → SameHitting κ a b F F'

/-- **(J2) The invariant decides the pole** (generated, proved in
`CaseTyped.PairingContextProofs`: `jointHittingEquivC_holds`; ledger G1.eqc, given S0.*; the
brief of this step, (J2): "two
per-star arrows with SameJointHitting are ≃_c"): two per-star arrows `A → B` between generated
types, with or without a star, that have the same capped hitting function on joint patterns are
`≃_c` at `⊢ A^⊥, B`. By hand: whether a star relates a closed pair, and whether two distinct stars
relate one closed input, are read at joint patterns, and decide the pole's verdict
(`equivC_of_poleView`). No `HMGU`. -/
def jointHittingEquivC : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → SameJointHitting κ a b F F' →
      EquivC (arrowLocation κ a b) F F'

/-- **(J3) Selected composition keeps the invariant, on each side** (generated, proved in
`CaseTyped.PairingContextProofs`: `jointHittingSelected_holds`; ledger G1.comp, given S0.* and
S1.wire; the brief of this step,
(J3): "Selected composition keeps it, on each side, for every execution"): for per-star arrows
`F` and `F'` from `A` to `B`, generated types, with the same capped hitting function on joint
patterns,
- for every per-star `p : U → A`, every selected composite of `p` then `F` and every selected
  composite of `p` then `F'` have the same capped hitting function on joint patterns, at `U × B`;
- for every per-star `h : B → C`, every selected composite of `F` then `h` and every one of `F'`
  then `h` have it, at `A × C`.

For every selected execution of each side. Stated with no `HMGU`, and proved with none: the stars
of a composite inside a joint pattern are counted through the pattern pulled back along each star
of the context; the proof does not show that pull-back to be one typed pattern's instances, which
would take a most general unifier of two typed patterns, and reads it two pairs at a time through
anti-unifiers. The composites are per-star arrows (`keyedJoin_of_selected`), so the statement
applies to them again. -/
def jointHittingSelected : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → SameJointHitting κ a b F F' →
      (∀ (x : Nat) (U : CaseSort genSignature.Base) (p E E' : RawConstellation signature),
        κ x = some U → PerStarArrow κ x a p → SelectedCompositeExecution a p F E →
        SelectedCompositeExecution a p F' E' → SameJointHitting κ x b E E') ∧
      ∀ (c : Nat) (C : CaseSort genSignature.Base) (h E E' : RawConstellation signature),
        κ c = some C → PerStarArrow κ b c h → SelectedCompositeExecution b F h E →
        SelectedCompositeExecution b F' h E' → SameJointHitting κ a c E E'

/-- **(J4) Pairing with a fixed per-star arrow keeps the invariant, on each side** (generated,
proved in `CaseTyped.PairingContextProofs`: `jointHittingPairing_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire;
the brief of this step, (J4): "Pairing with a fixed per-star arrow keeps it, on each side, for
every execution. Use #532's SelectedPairingExecution, so that an empty factor is covered"): for
per-star arrows `F` and `F'` from `A` to `B`, at the atoms `a` and `b`, with the same capped
hitting function on joint patterns, and a per-star arrow `G : A → C`, at `a` and `c`, all between
generated types, with or without stars,
- the hole on the left: for an atom `d` of sort `B × C`, every selected pairing `⟨F, G⟩` and every
  selected pairing `⟨F', G⟩` have the same capped hitting function on joint patterns, at
  `A × (B × C)`;
- the hole on the right: for an atom `d` of sort `C × B`, every `⟨G, F⟩` and every `⟨G, F'⟩` have
  it, at `A × (C × B)`.

For every selected execution of each side; with a factor that has no star the selected pairing is
the empty constellation (`selectedPairingExecution_eq_empty`). Stated with no `HMGU`, and proved
with none, as (J3) is. The pairings are per-star arrows (`selectedPairingsExist`). -/
def jointHittingPairing : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ F F' G, PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ a c G →
      SameJointHitting κ a b F F' →
      (κ d = some (.prod B C) → ∀ P P', SelectedPairingExecution a F G P →
        SelectedPairingExecution a F' G P' → SameJointHitting κ a d P P') ∧
      (κ d = some (.prod C B) → ∀ P P', SelectedPairingExecution a G F P →
        SelectedPairingExecution a G F' P' → SameJointHitting κ a d P P')

/-- **(J5) The context that reads the count at a joint pattern** (generated, proved in
`CaseTyped.PairingContextProofs`: `jointWindowRead_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; the
brief of this step, (J5): "pair each with the identity, put the one-star arrow whose guard is W
(read at B × A …) and whose output is ⋆ behind, and the generic point in front. For every
execution the composite has as many stars as F has stars hitting W: none, one, or several … This
is #532's fixture with the diagonal replaced by any W"): for a per-star arrow `F : A → B` between
generated types, at the atoms `a` and `b`, with or without a star, an atom `u` of sort `1`, an
atom `d` of sort `B × A`, and typed patterns `P` of `T_A` and `Q` of `T_B` under one sort context
`Γ`, so that `pair(P, Q)` is a joint pattern of `A × B`:
- the identity `[+i(x), −o(x)] : A → A`, the generic point `[+i(⋆), −o(x)] : 1 → A` and the guard
  `[+i(pair(Q, P)), −o(⋆)] : B × A → 1` are per-star arrows;
- *every execution*: for every selected pairing `P₁` of `F` with the identity, every selected
  composite `Q₁` of the generic point then `P₁`, and every selected composite `E` of `Q₁` then the
  guard, `E` is a per-star arrow `1 → 1`, and
  - `E` has a star iff some star of `F` hits `pair(P, Q)`, and two distinct stars iff two distinct
    stars of `F` hit it;
  - if no star of `F` hits it, `E` is the empty constellation;
  - if one star does and no two distinct stars do, `E` is a member of `⊢ 1^⊥, 1`;
  - if two distinct stars do, `E` fails every test;
- *existence, apart*: under `HMGU`, such `P₁`, `Q₁` and `E` exist.

The count is of the stars of `E`, by their indices (`Occurs`); nothing is said of shadow classes.
That the three verdicts are pairwise not `≃_c` is `jointHittingSeparation`'s first clause. -/
def jointWindowRead : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b d : Nat)
    (A B : CaseSort genSignature.Base), κ u = some .one → κ a = some A → κ b = some B →
    κ d = some (.prod B A) →
    ∀ F, PerStarArrow κ a b F →
    ∀ (Γ : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q →
      PerStarArrow κ a a (oneStarArrow X X) ∧ PerStarArrow κ u a (oneStarArrow unitTerm X) ∧
      PerStarArrow κ d u (oneStarArrow (pairTerm Q P) unitTerm) ∧
      (∀ P₁ Q₁ E, SelectedPairingExecution a F (oneStarArrow X X) P₁ →
        SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ →
        SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E →
          PerStarArrow κ u u E ∧
          ((∃ o, Occurs E o) ↔ JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
          ((∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ↔
            JointWindowHitTwice κ a b F Γ (pairTerm P Q)) ∧
          (¬ JointWindowHit κ a b F Γ (pairTerm P Q) → E = emptyConstellation signature) ∧
          (JointWindowHit κ a b F Γ (pairTerm P Q) →
            ¬ JointWindowHitTwice κ a b F Γ (pairTerm P Q) → arrowSequent κ u u E) ∧
          (JointWindowHitTwice κ a b F Γ (pairTerm P Q) →
            ∀ T, ¬ PSh (arrowLocation κ u u) E T)) ∧
      (HMGU → ∃ P₁ Q₁ E, SelectedPairingExecution a F (oneStarArrow X X) P₁ ∧
        SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ ∧
        SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E)

/-- **(J5) Completeness: arrows that differ at a joint pattern are separated** (generated, proved
in `CaseTyped.PairingContextProofs`: `jointHittingSeparation_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and
L.hMGU; the brief of this step, (J5): "Completeness, with the context exhibited … The three
verdicts are pairwise not ≃_c. Existence apart, under HMGU"): for per-star arrows `F` and `F'`
from `A` to `B`, generated types, at the atoms `a` and `b`, an atom `u` of sort `1` and an atom
`d` of sort `B × A`,
- *the verdicts are told apart*: for typed patterns `P` of `T_A` and `Q` of `T_B` under one
  context, and any results `E` of `F` and `E'` of `F'` in the context of `jointWindowRead` (the
  pairing with the identity, the generic point in front, the guard `pair(Q, P)` behind), if `E`
  and `E'` are `≃_c` at `⊢ 1^⊥, 1`, then `F` and `F'` hit the joint pattern `pair(P, Q)` alike:
  no star for both, one for both, or several for both;
- *separation*: if `F` and `F'` do not have the same capped hitting function on joint patterns,
  there are such `P` and `Q` for which no result of `F` is `≃_c` to a result of `F'`; and, under
  `HMGU`, results of both exist.

So, under `HMGU`, two arrows without `SameJointHitting` are not interchangeable in the contexts
built by selected composition and pairing with the identity. For every selected execution of each
side. -/
def jointHittingSeparation : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b d : Nat)
    (A B : CaseSort genSignature.Base), κ u = some .one → κ a = some A → κ b = some B →
    κ d = some (.prod B A) →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' →
      (∀ (Γ : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ A P →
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
              JointWindowHitTwice κ a b F' Γ (pairTerm P Q))) ∧
      (¬ SameJointHitting κ a b F F' →
        ∃ (Γ : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ A P ∧
          InT genSignature Γ B Q ∧
          (∀ P₁ Q₁ E P₁' Q₁' E', SelectedPairingExecution a F (oneStarArrow X X) P₁ →
            SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ →
            SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E →
            SelectedPairingExecution a F' (oneStarArrow X X) P₁' →
            SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁' Q₁' →
            SelectedCompositeExecution d Q₁' (oneStarArrow (pairTerm Q P) unitTerm) E' →
              ¬ EquivC (arrowLocation κ u u) E E') ∧
          (HMGU → ∃ P₁ Q₁ E P₁' Q₁' E', SelectedPairingExecution a F (oneStarArrow X X) P₁ ∧
            SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁ Q₁ ∧
            SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) unitTerm) E ∧
            SelectedPairingExecution a F' (oneStarArrow X X) P₁' ∧
            SelectedCompositeExecution a (oneStarArrow unitTerm X) P₁' Q₁' ∧
            SelectedCompositeExecution d Q₁' (oneStarArrow (pairTerm Q P) unitTerm) E'))

/-- **(J6) The bundle: the capped hitting function on joint patterns is the greatest relation
inside `≃_c` that selected composition and pairing with a fixed arrow keep** (generated, proved
in `CaseTyped.PairingContextProofs`: `jointHittingGreatest_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and
L.hMGU; the brief of this step, (J6): "The bundle, as #533's contextEquiv_greatestCongruence is:
on typed per-star arrows, SameJointHitting lies inside ≃_c, selected composition and pairing with
a fixed arrow keep it on each side, and every relation inside ≃_c that those four operations keep
lies inside it. Say which clauses take HMGU and which an atom of sort 1"): for one assignment `κ`
of generated types to atoms, seven clauses, each with the hypotheses it takes and no other.
1. *Inside `≃_c`*: per-star arrows between generated types with the same capped hitting function
   on joint patterns are `≃_c` (J2). No hypothesis.
2. *Reflexive.* No hypothesis.
3. *Symmetric.* No hypothesis.
4. *Transitive.* No hypothesis: the invariant compares the two arrows' own stars, so no composite
   has to exist.
5. *The four formers keep it*: restricted to the per-star arrows between generated types
   (`PairingContexts.PerStarSameJointHitting`), it is one of the relations of clause 6
   (`PairingContexts.RespectedByFormers`): inside `≃_c`, and kept by every selected composite with
   a per-star arrow on the left and on the right (J3) and by every selected pairing with a fixed
   per-star arrow, the hole on either side (J4). Stated with no `HMGU`.
6. *Greatest*: every relation of that kind, on per-star arrows `A → B` between generated types,
   is inside it (J5). **`HMGU`, an atom of sort `1`, and an atom of sort `B × A`**: the separating
   context pairs with the identity, starts and ends at `1`, and its composites must exist.
7. *It refines the rectangle invariant* (J1). No hypothesis.

So, under `HMGU` and where `κ` has those two atoms, `SameJointHitting` is the greatest relation of
clause 6's kind on the per-star arrows between generated types: one of them, and containing every
other. That is full abstraction where the assignment has the sorts that the reading context
uses, not a characterisation at every `κ`: with no atom of a product sort clause 6 fails
(`calNoProductAtom_greatest`), and that the atom must be of sort `B × A` is not shown. Every
clause about composites or pairings is for every selected execution of each side.
The relation is between raw constellations: no quotient is taken, no category is claimed, each
former has one hole, and nothing is said of the case-defined arrows. -/
def jointHittingGreatest : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)),
    (∀ (a b : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
      κ a = some A → κ b = some B → PerStarArrow κ a b F → PerStarArrow κ a b F' →
      SameJointHitting κ a b F F' → EquivC (arrowLocation κ a b) F F') ∧
    (∀ (a b : Nat) (F : RawConstellation signature), SameJointHitting κ a b F F) ∧
    (∀ (a b : Nat) (F F' : RawConstellation signature), SameJointHitting κ a b F F' →
      SameJointHitting κ a b F' F) ∧
    (∀ (a b : Nat) (F F' F'' : RawConstellation signature), SameJointHitting κ a b F F' →
      SameJointHitting κ a b F' F'' → SameJointHitting κ a b F F'') ∧
    PairingContexts.RespectedByFormers κ (PairingContexts.PerStarSameJointHitting κ) ∧
    (HMGU → ∀ R, PairingContexts.RespectedByFormers κ R →
      ∀ (u a b d : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
        κ u = some .one → κ a = some A → κ b = some B → κ d = some (.prod B A) →
        PerStarArrow κ a b F → PerStarArrow κ a b F' → R a b F F' →
          SameJointHitting κ a b F F') ∧
    ∀ (a b : Nat) (F F' : RawConstellation signature), SameJointHitting κ a b F F' →
      SameHitting κ a b F F'

/-- **(J7) Mutual point cover is sufficient** (generated, proved in
`CaseTyped.PairingContextProofs`: `jointHittingOfPointCover_holds`; ledger G1.comp, given S0.*;
the brief of this step, (J7): "two
arrows that cover each other have SameJointHitting"; the review of #533, item 2: "mutual
PointCover preserves one/two hits for ANY window of pairs, not just rectangles"): two
constellations each of which covers the other (`PointCover`) have the same capped hitting function
on joint patterns. So the masked-star rule (`pointCover_of_maskedStar`), T5 and the two
bracketings of three arrows (`pointCover_bracketings`) give `SameJointHitting`. Whether the
converse holds is not settled: #533's witness against the converse for `SameHitting`
(`calIdentityLR_pointCover`) lacks `SameJointHitting`, the diagonal separating its two arrows,
so it says nothing here. No hypothesis on the two constellations, and no `HMGU`. -/
def jointHittingOfPointCover : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature), PointCover κ a b F F' → PointCover κ a b F' F →
      SameJointHitting κ a b F F'

/-! ## The fixture, stated -/

namespace Fixtures

/-- **Fixture: the pair of the product-context note has one hitting function on rectangles and
two on joint patterns** (calibration, proved in `CaseTyped.PairingContextCalibration`:
`Fixtures.fixtureJointHittingStrict_holds`;
ledger G1.comp, given S0.*; the brief of this step, (J1): "F, F′ of item 1 have SameHitting and
not SameJointHitting, at the diagonal"; the product-context note, #58 record 7357204609, l. 34:
"The context reads the diagonal of 2 × 2: one star of F meets it, and two stars of F′ do"): at
`2 → 2`, with `F` the table of the rows `(x, x)` and `(l, r)` and `F′` the table of the rows
`(l, l)`, `(l, r)` and `(r, r)`,
- they have the same capped hitting function on rectangles (`SameHitting`);
- the diagonal `pair(x, x)`, under the context that sorts `x` at `2`, is a typed pattern of
  `2 × 2`;
- some star of each hits the diagonal;
- no two distinct stars of `F` hit it, and two distinct stars of `F′` do;
- so they do not have the same capped hitting function on joint patterns.

So (J1) is strict. The two tables are `calIdentityLR` and `calThreePoints` of
`CaseTyped.ContextualCongruenceLawsCalibration`, spelled out; both are ill-split, and neither is a
member. -/
def fixtureJointHittingStrict : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some two →
    κ b = some two →
      SameHitting κ a b (rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)])
        (rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
          (inrTerm unitTerm, inrTerm unitTerm)]) ∧
      InT genSignature (genericCtx two) (.prod two two) (pairTerm X X) ∧
      JointWindowHit κ a b (rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)])
        (genericCtx two) (pairTerm X X) ∧
      JointWindowHit κ a b
        (rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
          (inrTerm unitTerm, inrTerm unitTerm)]) (genericCtx two) (pairTerm X X) ∧
      ¬ JointWindowHitTwice κ a b (rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)])
        (genericCtx two) (pairTerm X X) ∧
      JointWindowHitTwice κ a b
        (rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
          (inrTerm unitTerm, inrTerm unitTerm)]) (genericCtx two) (pairTerm X X) ∧
      ¬ SameJointHitting κ a b (rowTable [(X, X), (inlTerm unitTerm, inrTerm unitTerm)])
        (rowTable [(inlTerm unitTerm, inlTerm unitTerm), (inlTerm unitTerm, inrTerm unitTerm),
          (inrTerm unitTerm, inrTerm unitTerm)])

end Fixtures

/-! ## The grammar of one-hole contexts, as data

Added after the statements above were proved, and stated before its own proofs; the statements
above are unchanged. (J6) fixes the four formers and the observation. Here the contexts they
generate are a datatype, what a context does to an arrow is a relation, executions not being
functions, and the contextual equivalence quantifies over all of them. -/

namespace PairingContexts

/-- **The one-hole contexts over the atoms of one assignment** (support; ledger S0.interface; the
brief of this step, item 3: "contexts with one hole, built from the hole by selected composition
with a per-star arrow on either side and by pairing with a fixed per-star arrow on either side";
the review of #532, item 7: "Make the context grammar and observation domain explicit … State
whether the grammar permits multiple occurrences of the hole; prove one-hole congruence first"):
`Context κ a b a' b'` is a context that takes an arrow at the atoms `(a, b)` to an arrow at
`(a', b')`. It is the hole, or a context wrapped in one former:
- `compLeft`: selected composition with a per-star arrow `p : U → A'` in front, `x` an atom of
  sort `U`; the result stands at `(x, b')`;
- `compRight`: selected composition with a per-star arrow `h : B' → V` behind, `c` an atom of
  sort `V`; the result stands at `(a', c)`;
- `pairLeft`: the selected pairing `⟨□, G⟩` with a fixed per-star arrow `G : A' → V`, at
  `(a', c)`; the result stands at `(a', d)`, `d` an atom of sort `B' × V`;
- `pairRight`: the selected pairing `⟨G, □⟩`; the result stands at `(a', d)`, `d` of sort
  `V × B'`.

**The hole occurs exactly once:** a context is a list of formers around one hole, and the fixed
arrows are constants, in which the hole does not occur. So `⟨□, □⟩`, the pairing of an arrow with
itself, is no context of this grammar; contexts with several holes are not part of this
specification. Each former carries the typing that makes it apply: its atoms are sorted by `κ`,
and its fixed arrow is a per-star arrow at them. The contexts of `ContextEquiv` are the three of
depth at most two built by `compLeft` and `compRight`. -/
inductive Context (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) :
    Nat → Nat → Type
  /-- The hole: an arrow at `(a, b)`, as it is. -/
  | hole : Context κ a b a b
  /-- Selected composition with a per-star arrow `p`, at `(x, a')`, in front. -/
  | compLeft {a' b' : Nat} (x : Nat) (U : CaseSort genSignature.Base)
      (p : RawConstellation signature) (hx : κ x = some U) (hp : PerStarArrow κ x a' p)
      (C : Context κ a b a' b') : Context κ a b x b'
  /-- Selected composition with a per-star arrow `h`, at `(b', c)`, behind. -/
  | compRight {a' b' : Nat} (c : Nat) (V : CaseSort genSignature.Base)
      (h : RawConstellation signature) (hc : κ c = some V) (hh : PerStarArrow κ b' c h)
      (C : Context κ a b a' b') : Context κ a b a' c
  /-- The selected pairing `⟨□, G⟩` with a fixed per-star arrow `G`, at `(a', c)`; the result
  stands at `(a', d)`, with `d` of sort `B' × V`. -/
  | pairLeft {a' b' : Nat} (c d : Nat) (B' V : CaseSort genSignature.Base)
      (G : RawConstellation signature) (hb : κ b' = some B') (hc : κ c = some V)
      (hd : κ d = some (.prod B' V)) (hG : PerStarArrow κ a' c G) (C : Context κ a b a' b') :
      Context κ a b a' d
  /-- The selected pairing `⟨G, □⟩` with a fixed per-star arrow `G`, at `(a', c)`; the result
  stands at `(a', d)`, with `d` of sort `V × B'`. -/
  | pairRight {a' b' : Nat} (c d : Nat) (B' V : CaseSort genSignature.Base)
      (G : RawConstellation signature) (hb : κ b' = some B') (hc : κ c = some V)
      (hd : κ d = some (.prod V B')) (hG : PerStarArrow κ a' c G) (C : Context κ a b a' b') :
      Context κ a b a' d

/-- **A context sends `F` to `E`** (support; ledger S0.interface; the brief of this step, item 3:
"what it is for a context to send an arrow to a constellation, as a relation, since executions
are not functions"): by recursion on the context. The hole sends `F` to `F` alone. A context
wrapped in a former sends `F` to every selected execution of that former on a constellation that
the inner context sends `F` to: a selected composite with the fixed arrow in front, or behind
(`SelectedCompositeExecution`), or a selected pairing with it, the hole on the left or on the
right (`SelectedPairingExecution`). A relation: a context may send `F` to several constellations,
one for each choice of executions, or, without `HMGU`, to none. -/
def Context.Sends {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat} :
    {a' b' : Nat} → Context κ a b a' b' → RawConstellation signature →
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

end PairingContexts

/-- **`F` and `F'` are equivalent in every one-hole context with pairing** (support; ledger
S0.interface; the brief of this step, item 3: "the equivalence 'every result of F is ≃_c to every
result of F′'"; the review of #533, item 8: "define the expanded one-hole context relation"): for
every context `C` of `PairingContexts.Context`, to any atoms `(a', b')`, every constellation that
`C` sends `F` to is `≃_c`, at `⊢ A'^⊥, B'`, to every constellation that `C` sends `F'` to. The
hole gives `≃_c` itself; the contexts of depth at most two with composition alone give
`ContextEquiv`. The observation is `≃_c` alone, at the result's location. A relation between raw
constellations: no quotient is taken, and each context has one hole.

*It is not claimed to be an equivalence relation on raw constellations.* It compares every result
with every result, so it is reflexive at `F` only where all the results of each context at `F`
are `≃_c`. On the per-star arrows between generated types it is reflexive, by
`pairingContextSoundness`, and it is symmetric as `≃_c` is; transitivity there is through the
invariant, under the hypotheses of `pairingContextGreatest`'s fourth clause. -/
def PairingContextEquiv (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature) : Prop :=
  ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b') (E E' : RawConstellation signature),
    C.Sends F E → C.Sends F' E' → EquivC (arrowLocation κ a' b') E E'

/-- **Soundness: the capped hitting function on joint patterns gives equivalence in every
one-hole context with pairing** (generated, proved in `CaseTyped.PairingContextProofs`:
`pairingContextSoundness_holds`;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief of this step, item 3: "Then: it is
the relation of (J6)"): two per-star arrows `A → B` between generated types, with or without a
star, that have the same capped hitting function on joint patterns are equivalent in every
context of the grammar, of any depth. By hand: by induction on the context, (J3) and (J4) carry
the invariant through each former, and (J2) reads it. For every selected execution of each side
at each former. Stated with no `HMGU`. -/
def pairingContextSoundness : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → SameJointHitting κ a b F F' →
      PairingContextEquiv κ a b F F'

/-- **Completeness: equivalence in every one-hole context with pairing gives the capped hitting
function on joint patterns** (generated, proved in `CaseTyped.PairingContextProofs`:
`pairingContextCompleteness_holds`; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU): with principal unifiers, an atom `u` of sort
`1` and an atom `d` of sort `B × A`, two per-star arrows `A → B` between generated types that
are equivalent in every context of the grammar have the same capped hitting function on joint
patterns. By hand: (J5)'s reading context is a context of the grammar, of depth three. `HMGU`
makes its results exist. -/
def pairingContextCompleteness : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b d : Nat)
    (A B : CaseSort genSignature.Base), κ u = some .one → κ a = some A → κ b = some B →
    κ d = some (.prod B A) →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → HMGU →
      PairingContextEquiv κ a b F F' → SameJointHitting κ a b F F'

/-- **The equivalence in one-hole contexts with pairing is the greatest relation inside `≃_c`
that the four formers keep, and it is the relation of (J6)** (generated, proved in
`CaseTyped.PairingContextProofs`: `pairingContextGreatest_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the
brief of this step, item 3: "Then: it is the relation of (J6)"; the review of #533, item 8:
"define the expanded one-hole context relation and prove strict refinement"): for one assignment
`κ`, four clauses, each with the hypotheses it takes and no other.
1. *It is one of the relations that the four formers keep*
   (`PairingContexts.RespectedByFormers`): inside `≃_c`, by the hole, and kept by each former,
   a context of a result being a context. No hypothesis: no `HMGU`, and nothing asked of the
   related constellations.
2. *It contains every such relation.* No hypothesis.
3. *It refines `ContextEquiv`*, whose contexts are among the grammar's. No hypothesis.
4. *On the per-star arrows between generated types it is `SameJointHitting`.* **`HMGU`, an atom
   of sort `1` and an atom of sort `B × A`**, for the direction from the contexts to the
   invariant; the other direction, `pairingContextSoundness`, takes none.

By 1 and 2 it is the greatest relation inside `≃_c` that the four formers keep, with no
hypothesis, which `ContextEquiv` is for composition alone only under `HMGU`: its contexts stop at
depth two, and a context of a composite has to be rebracketed. That the refinement of clause 3 is
strict is `calPairingContext_strict`, in `CaseTyped.PairingContextCalibration`. No quotient is
taken, no category is claimed, and each context has one hole. -/
def pairingContextGreatest : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)),
    PairingContexts.RespectedByFormers κ (PairingContextEquiv κ) ∧
    (∀ R, PairingContexts.RespectedByFormers κ R →
      ∀ (a b : Nat) (F F' : RawConstellation signature), R a b F F' →
        PairingContextEquiv κ a b F F') ∧
    (∀ (a b : Nat) (F F' : RawConstellation signature), PairingContextEquiv κ a b F F' →
      ContextEquiv κ a b F F') ∧
    (HMGU → ∀ (u a b d : Nat) (A B : CaseSort genSignature.Base)
      (F F' : RawConstellation signature), κ u = some .one → κ a = some A → κ b = some B →
      κ d = some (.prod B A) → PerStarArrow κ a b F → PerStarArrow κ a b F' →
        (PairingContextEquiv κ a b F F' ↔ SameJointHitting κ a b F F'))

/-! ## Completeness without an atom of sort `1`

Added last, and stated before its own proofs; the statements above are unchanged. #526's
completeness (T7, `hittingSeparation`) and its iff take an atom of sort `1`: the separating
contexts start and end at `1`, where a per-star arrow is the empty constellation, a member, or
ill-split, and the pole tells the three apart. The review of #533, item 10, asks whether closed
endpoints at any sort do as well. By hand they do, with two contexts instead of one, and the
statements below say so for the contexts by composition. -/

/-- **Separation by the hitting function, with closed endpoints at the arrow's own sorts**
(generated, proved in `CaseTyped.PairingContextProofs`:
`hittingSeparationClosedEndpoints_holds`; ledger G1.comp, given S0.*, S1.wire
and L.hMGU; the review of #533, item 10: "test if the unit-atom premise can be removed using
arbitrary closed endpoints and three distinct verdicts"; the brief of this step, item 4): for
per-star arrows `F` and `F'` from `A` to `B`, generated types, at the atoms `a` and `b`, that do
not have the same capped hitting function on rectangles, there are a per-star arrow `p : A → A`,
at `(a, a)`, and a per-star arrow `h : B → B`, at `(b, b)`, such that
- no selected composite of (a selected composite of `p` then `F`) then `h` is `≃_c`, at
  `⊢ A^⊥, B`, to a selected composite of (a selected composite of `p` then `F'`) then `h`;
- under `HMGU`, such composites exist on both sides.

No atom of sort `1` is asked: the contexts start at `A` and end at `B`. By hand: for typed
patterns `P` and `Q` at which the two differ, `h` is `[+i(Q), −o(c')]` with `c'` a closed value
of `B`, and `p` is `[+i(c), −o(P)]` with `c` a closed value of `A`, once or twice. With `p` once,
the composite has as many stars as the arrow has stars inside the window, all at the input `c`:
"several" is ill-split, which is `≃_c` neither to the empty constellation nor to an R_c-shaped
arrow with a star. With `p` twice, each star inside the window gives two stars at `c`: "none" is
the empty constellation and "at least one" is ill-split. So "none" against "one" is read by the
second context, and the pole is not asked to tell the empty constellation from an R_c-shaped
arrow with a star, which the library proves at `1 → 1` only. -/
def hittingSeparationClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → ¬ SameHitting κ a b F F' →
      ∃ p h, PerStarArrow κ a a p ∧ PerStarArrow κ b b h ∧
        (∀ E₁ E₁' E E', SelectedCompositeExecution a p F E₁ →
          SelectedCompositeExecution a p F' E₁' → SelectedCompositeExecution b E₁ h E →
          SelectedCompositeExecution b E₁' h E' → ¬ EquivC (arrowLocation κ a b) E E') ∧
        (HMGU → ∃ E₁ E₁' E E', SelectedCompositeExecution a p F E₁ ∧
          SelectedCompositeExecution a p F' E₁' ∧ SelectedCompositeExecution b E₁ h E ∧
          SelectedCompositeExecution b E₁' h E')

/-- **On all per-star arrows, context equivalence is the same capped hitting function, with no
atom of sort `1`** (generated, proved in `CaseTyped.PairingContextProofs`:
`contextEquivIffSameHittingClosedEndpoints_holds`; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; the review of #533, item 10; the brief of this step, item 4:
"For #526's iff … a statement, or a fixture that shows the premise is needed"): with principal
unifiers, two per-star arrows `A → B` between generated types, with or without a star, are
context-equivalent iff they have the same capped hitting function on rectangles. #526's
`contextEquiv_iff_sameHitting` without its atom of sort `1`: the direction from the contexts to
the invariant is `hittingSeparationClosedEndpoints`, whose contexts are two-sided contexts of
`ContextEquiv` at the atoms `a` and `b` themselves. `HMGU` is a hypothesis of that direction
only. -/
def contextEquivIffSameHittingClosedEndpoints : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' →
      (ContextEquiv κ a b F F' ↔ SameHitting κ a b F F')

end TranscendentalSyntax.MLL.CaseTyped
