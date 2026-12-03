import Experiments.CaseTyped.PairingContexts
import Experiments.CaseTyped.Coproducts

/-!
# R_c⁺: laws of the one-hole contexts with pairing on typed per-star arrows, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues the typed contexts of
`CaseTyped.PairingContextReading` (#541), after the review of #541 (review 6170615542), item 3.
It is a statement-first specification, as that module is: every target as a `def … : Prop`,
stated before any proof. The proofs are in `CaseTyped.PairingContextLawProofs`, and the
fixtures' in `CaseTyped.CoproductJointContextCalibration`; each docstring names its proof. The
module was written in two parts, each stated before its own proofs: the laws of the review's
item 3; and, for its item 9, two questions about the invariant. **Status: the five statements
and the three fixtures are proved, as stated, and none was found false.** The code of each part
has not changed since the commit that stated it, but, for the first part, for one import line
that the second part's statements read (`CaseTyped.Coproducts`). No statement of #534, of #537
or of #541 is changed, and every declaration here is in the namespace `PairingContextLaws`.

**The question.** #541 proves, on the per-star arrows between generated types, that two results
of one context of the grammar at one arrow are `≃_c` (`pairingContextWitnessIndependence`), and
that `PairingContextEquiv` is reflexive, symmetric and, under `HMGU`, transitive, and kept by
each of the four one-hole formers (`pairingContextEquivTyped`). The review asks for two things
more before any quotient is formed: "any two results of a single typed context have
SameJointHitting by the existing induction at F against itself, hence PairingContextEquiv by
soundness, without HMGU or special atoms. Export this as the stronger witness-independence
theorem"; and "For simultaneous substitution of two equivalent factors at a binary former, use
HMGU to choose a mixed intermediate result, apply the two one-factor preservation laws and typed
transitivity".

**The setting** is `CaseTyped.PairingContexts`': the per-star arrows between generated types
over the atoms of one assignment `κ`; composition is the selected execution and pairing the
selected pairing; the observation is the pole alone, `≃_c` at the result's location; every
statement about composites or pairings holds for every selected execution of each side.

**What it states.** None is proved here; the first part's three statements are proved in
`CaseTyped.PairingContextLawProofs`.
- *Stronger witness independence* (`witnessJointHitting`): two results of one context of the
  grammar at one per-star arrow between generated types have the same capped hitting function on
  joint patterns (`SameJointHitting`), and are equivalent in every one-hole context with pairing
  (`PairingContextEquiv`). No `HMGU`, no atom of sort `1` and no atom of a product sort.
- *Two factors at once, at composition* (`compositionRespectsBoth`): under `HMGU`, for per-star
  arrows `F, F' : A → B` and `G, G' : B → C` between generated types with `F` and `F'`
  `PairingContextEquiv` and `G` and `G'` `PairingContextEquiv`, every selected composite of `F`
  then `G` is `PairingContextEquiv` to every selected composite of `F'` then `G'`.
- *Two factors at once, at pairing* (`pairingRespectsBoth`): the same for the selected pairings
  `⟨F, G⟩` and `⟨F', G'⟩` of arrows `F, F' : A → B` and `G, G' : A → C` out of one atom, landing
  at an atom of sort `B × C`.

**Where `HMGU` and the atoms enter the statements.** `witnessJointHitting` takes none. The two
laws of the binary formers take `HMGU`, for two things: a mixed result must exist, a selected
composite of `F'` then `G`, or a selected pairing `⟨F', G⟩`; and the equivalence is transitive
through that mixed result only where the mixed result has a result in every context
(`pairingContextTotality`). No statement here takes an atom of sort `1`, and none takes an atom
of a product sort beyond the atom where a pairing lands: no joint pattern is read.

**What the two laws are, and are not.** Each is a law of *one former at two pairs of factors*:
each of the former's two arguments is replaced once by an equivalent arrow. They are the laws
that a well-defined operation on the classes of `PairingContextEquiv` would need, in both
arguments at once. **They are not statements about contexts with several holes.** The grammar of
`PairingContexts.Context` keeps its one hole; no datatype of contexts with several holes is
defined, no equivalence "in every context with several holes" is stated, and nothing is proved
by induction on such contexts. A context whose holes share one scope, such as `⟨□, □⟩`, is
another matter and is not treated here. (Where the two pairs of factors of `pairingRespectsBoth`
are one pair, its instance is about the selected pairings of an arrow with itself, read as two
factors; it defines no context with two holes.) No quotient type is formed and no category is
claimed.

**The second part: two questions** (the review of #541, item 9: "Investigate whether mutual
PointCover is necessary for SameJointHitting, and whether the joint-pattern congruence is
greatest for an explicitly extended grammar including copairing (state availability hypotheses
for intermediate sorts)").
- *Is mutual point cover necessary for `SameJointHitting`?* **No.** #537's (J7) proves it
  sufficient, and leaves the converse open. Stated here, and proved: `copairRestrictionsCover`
  (in `CaseTyped.PairingContextLawProofs`), for a per-star arrow `h : B + C → A` and a copairing
  `F` of its two restrictions, `F` covers `h`, and `h` covers `F` iff any two pairs that one
  star of `h` relates under the two tags are related by two distinct stars of `h`; the fixture
  `fixturePointCoverNotNecessary`, the two
  stars `x ↦ y` and `x ↦ x` at `2 → 2` (`fullDiag`) and the four stars of that arrow split by
  tags (`fullDiagSplit`) have `SameJointHitting`, the second covers the first, and the first
  does not cover the second; the fixture `fixtureNeitherCovers`, the copairing of the two and the
  copairing of the two in the other order, at `2 + 2 → 2`, have `SameJointHitting` and neither
  covers the other; and `pointCoverNotNecessary`, so two per-star arrows between generated types
  with `SameJointHitting`, neither of which covers the other, exist. The three fixtures are
  proved in `CaseTyped.CoproductJointContextCalibration`.
- *The formers with copairing*, proved in `CaseTyped.PairingContextLawProofs`: the invariant is
  the greatest relation inside `≃_c` that the six formers keep, where the assignment has the
  reading context's sorts. `RespectedByCopairing`: what it is for a relation to be kept by
  the copairing with a fixed per-star arrow, the hole on either side. The sort that an instance
  of it needs is that of an atom where the copairing stands, of the sum sort; where the
  assignment has no such atom, the clause asks nothing. `RespectedBySixFormers`: a relation
  inside `≃_c` that #537's four formers keep, and those two. `jointHittingGreatestWithCopairing`,
  three clauses: the class of the relations that the six formers keep is *contained in* the
  class of those that the four keep, a relation being asked more; the invariant, on the per-star
  arrows between generated types, is one of the six formers' relations, with no `HMGU`; and,
  under `HMGU`, with an atom of sort `B × A` or `A × B`, it contains every one of them on
  per-star arrows `A → B`. The third clause is #541's (R4) through the first, the copairing
  clauses not being read; the second is new in its copairing clauses, from #541's (a′). That
  `PairingContextEquiv` itself is kept by the copairing, under `HMGU` and with product atoms, is
  #541's (b′), `CoproductJointContexts.copairPairingContextEquiv`, and is not restated.

**Source contract.**
- The review of #541 (review 6170615542), item 3: "One useful strengthening: any two results of
  a single typed context have SameJointHitting by the existing induction at F against itself,
  hence PairingContextEquiv by soundness, without HMGU or special atoms. Export this as the
  stronger witness-independence theorem before constructing a quotient; the same induction does
  the work. For simultaneous substitution of two equivalent factors at a binary former, use HMGU
  to choose a mixed intermediate result, apply the two one-factor preservation laws and typed
  transitivity; distinguish this from a multiple-hole context that shares the same variable
  scope. No category is established merely by the Equivalence bundle."
- The brief of this step (porter C4, wave 6 of #58's C3 programme), item 2: "two results of one
  context of the grammar at one typed per-star arrow have SameJointHitting, and so are
  PairingContextEquiv. No HMGU, and no atom of sort 1 or of a product sort"; "for typed per-star
  arrows with F ≈ F′ and G ≈ G′, where ≈ is PairingContextEquiv, every selected composite of F
  then G is ≈ to every selected composite of F′ then G′. Under HMGU, through a mixed composite
  and #541's typed transitivity"; "the same for the selected pairing of two arrows out of one
  atom"; and "a context with several holes that share one scope, such as ⟨□, □⟩, is another
  matter and is not treated. No quotient type and no category."
- The statements it stands beside: `pairingContextWitnessIndependence` and
  `pairingContextEquivTyped` (`CaseTyped.PairingContextReading`, ll. 629 and 669);
  `pairingContextSoundness` and `pairingContextGreatest` (`CaseTyped.PairingContexts`, ll. 774
  and 817), whose first clause is that each former keeps `PairingContextEquiv` in its one hole.
- The definitions it builds on: `PairingContexts.Context`, `PairingContexts.Context.Sends`,
  `PairingContextEquiv` and `SameJointHitting` (`CaseTyped.PairingContexts`, ll. 698, 731, 760
  and 285); `SelectedCompositeExecution` (`CaseTyped.CutDischarge`); `SelectedPairingExecution`
  (`CaseTyped.ProductPairing`). None is changed.
- For the second part: the review of #541, item 9, quoted above; the brief of this step, item
  3: "A proof, or a fixture of two per-star arrows with SameJointHitting neither of which covers
  the other. #533's witness against necessity for SameHitting does not serve: it lacks
  SameJointHitting", and "state, statement first, what it is for a relation to be kept also by
  copairing with a fixed arrow on either side, with the sorts it needs as hypotheses; then
  whether SameJointHitting is the greatest such relation inside ≃_c. #541's
  copairSameJointHitting_holds gives 'kept'; 'greatest' follows from #541's (R4) if the extended
  class is contained in the old one. Say exactly which." The definitions: `PointCover`
  (`CaseTyped.ContextualCongruenceProofs`, l. 817); `CopairOf`, `copairing` and `injArrow`
  (`CaseTyped.Coproducts`, ll. 287, 295 and 259); `PairingContexts.RespectedByFormers` and
  `PairingContexts.PerStarSameJointHitting` (`CaseTyped.PairingContexts`, ll. 323 and 305);
  #537's (J7), `jointHittingOfPointCover` (l. 617), and #541's (R4),
  `jointHittingGreatestClauseClosedEndpoints` (`CaseTyped.PairingContextReading`, l. 472).

**What is not claimed.**
- Any proof here: every statement is a `Prop`.
- A context with several holes, as said above; a quotient type, a `Setoid` instance or a
  category; an identity type, or anything about univalence.
- That `PairingContextEquiv` is an equivalence relation on raw constellations: the laws are on
  the per-star arrows between generated types.
- That the two laws of the binary formers hold with no `HMGU`: they are stated under it, and
  whether it can be dropped is not addressed.
- A grammar of contexts with copairing, as data: the second part states what a relation is
  asked, former by former, and defines no datatype of contexts with a copairing former and no
  equivalence "in every such context". It is no full-abstraction theorem at every assignment:
  its greatest clause is full abstraction where the assignment has the sorts that the reading
  context uses, and no product type and no sum type is formed.
- A coproduct, or anything about the nonexistence of one.
- Anything about the case-defined arrows, or at N. Both arrows of the fixtures are ill-split.
- A new pole or observation. `P_sh`, `≃_c`, the execution predicates, `SameJointHitting`,
  `PairingContextEquiv`, `PointCover` and every existing statement are unchanged.

**Choices made here.**
- *`witnessJointHitting` states both conclusions*, the invariant and the equivalence in every
  context: the second follows from the first by #537's soundness, and is the form in which
  witness independence is used on the classes.
- *The two laws ask all four arrows to be typed per-star arrows*, as the brief words them; the
  mixed result is of `F'` and `G`.
- *`HMGU` is the first hypothesis of the two laws*, as of #541's `pairingContextTotality`.
- *The pairing lands at one atom `d`* of sort `B × C` for both sides, in one assignment, as in
  `CaseTyped.PairingContexts`.
- *The fixtures of the second part are written out by hand*, as two tables, with no execution:
  the second is the first split by tags, row by row, and is no copairing of selected
  composites. So the fixtures take no `HMGU`, and nothing in them holds by vacuity.
- *"Neither covers the other"* is obtained from "one does not cover the other" by copairing the
  two arrows in the two orders (`copairing`, the copairing written out): a cover of a copairing
  is a cover of each operand.
- *The copairing clauses* read one assignment `κ`: the hole's arrows at `(a, b)`, the fixed
  arrow at `(c, b)`, and the copairing at `(e, b)`, with `e` an atom of the sum sort, as #537's
  pairing clauses read an atom of the product sort.
- *The common target of a copairing clause is not asked a sort*, as the common source of #537's
  pairing clauses is not; the relations of interest record it.
- *`copairRestrictionsCover` writes its condition out*, with no definition of its own.

**Choice.** `PairingContexts.Context.Sends`, `PairingContextEquiv` and the execution predicates
depend on `Classical.choice` in the library, so the statements that mention one of them do: the
three of the first part, `copairRestrictionsCover`, the two fixtures,
`pointCoverNotNecessary`, `RespectedBySixFormers` and `jointHittingGreatestWithCopairing`.
`fullDiag`, `fullDiagSplit` and `RespectedByCopairing` depend on `propext` and `Quot.sound` at
most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, each stated here and
proved in `CaseTyped.PairingContextLawProofs`, none a target row, since in the base scope
target rows stand only in `CaseTyped.Targets`: `witnessJointHitting` (G1.comp, given S0.*,
S1.syntax and S1.wire); `compositionRespectsBoth` and `pairingRespectsBoth` (G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU). The second part: support, `RespectedByCopairing` and
`RespectedBySixFormers` (S0.interface; lean targets, as a statement module's definitions are);
generated, proved in `CaseTyped.PairingContextLawProofs`, `copairRestrictionsCover` (G1.comp,
given S0.*, S1.syntax and S1.wire) and `jointHittingGreatestWithCopairing` (G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU); calibration, proved in
`CaseTyped.CoproductJointContextCalibration`, the data `fullDiag` and `fullDiagSplit` (G1.comp),
`fixturePointCoverNotNecessary` (G1.comp, given S0.*), and `fixtureNeitherCovers` and
`pointCoverNotNecessary` (G1.comp, given S0.* and S1.syntax).

**Imports.** `CaseTyped.PairingContexts`, for the grammar, `PairingContextEquiv` and the
invariant; through it `CaseTyped.CutDischarge` (`SelectedCompositeExecution`, `rowTable`),
`CaseTyped.ProductPairing` (`SelectedPairingExecution`) and
`CaseTyped.ContextualCongruenceProofs` (`PointCover`). `CaseTyped.Coproducts`, for the second
part's `CopairOf`, `copairing` and `injArrow`. No calibration module, and no proof module of
this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace PairingContextLaws

/-! ## Stronger witness independence -/

/-- **Stronger witness independence: two results of one context at one per-star arrow have the
same capped hitting function on joint patterns** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `witnessJointHitting_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #541, item 3: "any two results of a single typed context
have SameJointHitting by the existing induction at F against itself, hence PairingContextEquiv by
soundness, without HMGU or special atoms. Export this as the stronger witness-independence
theorem before constructing a quotient"): for a per-star arrow `F : A → B` between generated
types, at the atoms `a` and `b`, with or without a star, and a context `C` of the grammar from
`(a, b)` to `(a', b')`, any two constellations that `C` sends `F` to
- have the same capped hitting function on joint patterns (`SameJointHitting`), at `(a', b')`;
- and are equivalent in every one-hole context with pairing (`PairingContextEquiv`), there.

#541's `pairingContextWitnessIndependence` gives `≃_c` between the two results, which is the
second conclusion at the hole alone. So the choices of executions inside a context are observed
neither by the pole nor by any context of the grammar around them. **No `HMGU`, no atom of sort
`1` and no atom of a product sort**: #537's induction on the context, at `F` against itself, and
its soundness. The relations proved are `SameJointHitting` and `PairingContextEquiv`, between
raw per-star arrows; no quotient is taken. -/
def witnessJointHitting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b') (E E' : RawConstellation signature),
      C.Sends F E → C.Sends F E' →
        SameJointHitting κ a' b' E E' ∧ PairingContextEquiv κ a' b' E E'

/-! ## Two equivalent factors at once, at a binary former -/

/-- **Two factors at once, at composition** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `compositionRespectsBoth_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #541, item 3: "For simultaneous substitution of two
equivalent factors at a binary former, use HMGU to choose a mixed intermediate result, apply the
two one-factor preservation laws and typed transitivity"; the brief of this step, item 2): with
principal unifiers (`HMGU`), for per-star arrows `F, F' : A → B`, at the atoms `a` and `b`, and
`G, G' : B → C`, at `b` and `c`, between generated types, with or without stars: if `F` and `F'`
are equivalent in every one-hole context with pairing (`PairingContextEquiv`), and `G` and `G'`
are, then every selected composite of `F` then `G` is equivalent, in every one-hole context with
pairing, to every selected composite of `F'` then `G'`, at `(a, c)`.

By hand, the review's: a selected composite `M` of `F'` then `G` exists, under `HMGU`; a
composite of `F` then `G` is equivalent to `M`, the former keeping the equivalence in its first
argument, and `M` to a composite of `F'` then `G'`, in its second (#537's
`pairingContextGreatest`, clause 1); and the equivalence is transitive through `M`, a per-star
arrow, under `HMGU` (#541's `pairingContextEquivTyped`, clause 3). **`HMGU`** is the hypothesis
of the mixed composite's existence and of that transitivity. No atom of sort `1` and no atom of
a product sort.

A law of the former at two pairs of factors. It is not a statement about a context with several
holes; no quotient type and no category is claimed. -/
def compositionRespectsBoth : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ F F' G G', PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ b c G →
      PerStarArrow κ b c G' → PairingContextEquiv κ a b F F' → PairingContextEquiv κ b c G G' →
      ∀ E E', SelectedCompositeExecution b F G E → SelectedCompositeExecution b F' G' E' →
        PairingContextEquiv κ a c E E'

/-- **Two factors at once, at pairing** (generated, proved in
`CaseTyped.PairingContextLawProofs`: `pairingRespectsBoth_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the review of #541, item 3; the brief of this step, item 2: "the
same for the selected pairing of two arrows out of one atom"): with principal unifiers
(`HMGU`), for per-star arrows `F, F' : A → B`, at the atoms `a` and `b`, and `G, G' : A → C`, at
`a` and `c`, between generated types, with or without stars, and an atom `d` of sort `B × C`: if
`F` and `F'` are equivalent in every one-hole context with pairing, and `G` and `G'` are, then
every selected pairing `⟨F, G⟩` is equivalent, in every one-hole context with pairing, to every
selected pairing `⟨F', G'⟩`, at `(a, d)`.

By hand: through a selected pairing `⟨F', G⟩`, which exists under `HMGU`
(`selectedPairingsExist`) and is a per-star arrow; the pairing keeps the equivalence with the
hole on the left and with the hole on the right (#537's `pairingContextGreatest`, clause 1); and
the equivalence is transitive through the mixed pairing (#541's `pairingContextEquivTyped`,
clause 3). **`HMGU`**, for the mixed pairing's existence and for that transitivity. The atom `d`
is where the pairing lands; no other atom of a product sort and no atom of sort `1` is asked.

A law of the former at two pairs of factors, each argument replaced once. **It is not a
statement about a context with several holes**: the grammar keeps its one hole, and a context
whose holes share one scope, such as `⟨□, □⟩`, is not treated. Where `G` is `F` and `G'` is
`F'`, this is about the selected pairings of an arrow with itself as two factors, and it defines
no context with two holes. No quotient type and no category is claimed. -/
def pairingRespectsBoth : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some (.prod B C) →
    ∀ F F' G G', PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ a c G →
      PerStarArrow κ a c G' → PairingContextEquiv κ a b F F' → PairingContextEquiv κ a c G G' →
      ∀ P P', SelectedPairingExecution a F G P → SelectedPairingExecution a F' G' P' →
        PairingContextEquiv κ a d P P'

/-! ## The second part: is mutual point cover necessary for the invariant?

Added after the statements above were proved, and stated before its own proofs; the code above
is unchanged, but for the import of `CaseTyped.Coproducts`. #537's (J7) proves that two arrows
that cover each other have the same capped hitting function on joint patterns
(`jointHittingOfPointCover`). The statements below are for the converse. -/

/-- **A copairing of the two restrictions of an arrow covers it; the arrow covers the copairing
iff two pairs that one star relates under the two tags are always related by two distinct
stars** (generated, proved in `CaseTyped.PairingContextLawProofs`:
`copairRestrictionsCover_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; beyond the
brief's list, for its item 3: "Is mutual point cover necessary for SameJointHitting?"): in the
setting of the η criterion
(`CoproductEta.etaKeySplitting`), for a per-star arrow `h : B + C → A` between generated types,
at the atoms `a` and `b`, selected composites `E₁` of `ι₁` then `h` and `E₂` of `ι₂` then `h`,
its two restrictions, and a copairing `F` of them,
- `F` covers `h` (`PointCover κ a b h F`): every pair that a star of `h` relates is related by a
  star of `F`, and two pairs of two distinct stars of `h` by two distinct stars of `F`;
- `h` covers `F` (`PointCover κ a b F h`) iff, whenever one star of `h` relates a pair
  `(inl u₁, z₁)` and a pair `(inr u₂, z₂)`, two distinct stars of `h` relate them, the first
  pair and the second.

By hand: the stars of `F` are the stars of `h` split by tags, by a keyed correspondence ((H1) of
`CaseTyped.CoproductEta`). A star of `h` and the tag of an input give a star of `F`, and two
stars of `h` give two: the first clause. Two distinct stars of `F` come from two stars of `h`,
or from one star of `h` under the two tags: the second.

The relation is `PointCover`, which compares the stars' relations pair by pair. The condition of
the second clause is the η criterion's ((H3) of `CaseTyped.CoproductEta`) with any two pairs for
the pairs inside the window of one joint pattern; `fixturePointCoverNotNecessary` is an arrow
that has the criterion and not this condition. For every selected execution and every copairing,
with no `HMGU`; that the restrictions exist under `HMGU` is `CoproductEta.etaCopairingsExist`.
A statement about the supplied injections and copairing. -/
def copairRestrictionsCover : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some (.sum B C) → κ b = some A →
    ∀ h E₁ E₂ F, PerStarArrow κ a b h → SelectedCompositeExecution a (injArrow false) h E₁ →
      SelectedCompositeExecution a (injArrow true) h E₂ → CopairOf (rootSite 0) E₁ E₂ F →
      PointCover κ a b h F ∧
        (PointCover κ a b F h ↔
          ∀ (k : Nat) (u₁ z₁ u₂ z₂ : Term signature),
            StarRelates κ a b h k (injTerm false u₁) z₁ →
            StarRelates κ a b h k (injTerm true u₂) z₂ →
            ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b h k₁ (injTerm false u₁) z₁ ∧
              StarRelates κ a b h k₂ (injTerm true u₂) z₂)

/-- **The two stars `x ↦ y` and `x ↦ x`** (calibration; ledger G1.comp): the table of the rows
`(x, y)` and `(x, x)`. Read at `2 → 2`, its star at `0` relates every value of `2` to every
value of `2`, and its star at `1` each value of `2` to itself. It is the arrow of
`CoproductEta.fixtureEtaCriterionHolds`, named here. A constellation, with no unifier and no
choice. -/
def fullDiag : RawConstellation signature := rowTable [(X, .var 1), (X, X)]

/-- **The two stars `x ↦ y` and `x ↦ x`, split by tags** (calibration; ledger G1.comp): the
table of the four rows `(inl ⋆, y)`, `(inl ⋆, inl ⋆)`, `(inr ⋆, y)` and `(inr ⋆, inr ⋆)`. Read
at `2 → 2`, it has each star of `fullDiag` at the inputs under `inl` and again at the inputs
under `inr`, the values of `2` being `inl ⋆` and `inr ⋆`. It is written out by hand: no
execution and no copairing is taken, and no choice. -/
def fullDiagSplit : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, X), (inlTerm unitTerm, inlTerm unitTerm),
    (inrTerm unitTerm, X), (inrTerm unitTerm, inrTerm unitTerm)]

/-- **Fixture: the invariant with a cover on one side only** (calibration, proved in
`CaseTyped.CoproductJointContextCalibration`: `fixturePointCoverNotNecessary_holds`; ledger
G1.comp, given S0.*; the brief of this step, item 3: "A proof, or a fixture of two per-star
arrows with SameJointHitting neither of which covers the other. #533's witness against necessity
for SameHitting does not serve"):
at a typing with atoms `a` and `b` of sort `2`,
- the two stars `x ↦ y` and `x ↦ x` (`fullDiag`) and their four stars split by tags
  (`fullDiagSplit`) are per-star arrows `2 → 2`;
- they have the same capped hitting function on joint patterns (`SameJointHitting`), and so are
  equivalent in every one-hole context with pairing (`PairingContextEquiv`);
- the second covers the first (`PointCover κ a b fullDiag fullDiagSplit`);
- **the first does not cover the second**.

By hand. In the split arrow the star `inl ⋆ ↦ y` relates `inl ⋆` to `inr ⋆` and the star
`inr ⋆ ↦ y` relates `inr ⋆` to `inl ⋆`, two distinct stars; in the first arrow only the star
`x ↦ y` relates either pair. For the invariant, the two pairs are the anti-diagonal of `2 × 2`,
which is the window of no typed pattern: a typed pattern that holds both holds every pair, and
then the star `x ↦ x` hits it too. So no joint pattern counts what the cover counts.

Both arrows are ill-split, and no member; nothing is said of the case-defined arrows. No `HMGU`
and no execution: the two arrows are tables. The second is the first's stars split by tags, as a
copairing of its two restrictions would be (`copairRestrictionsCover`), with no copairing
taken. -/
def fixturePointCoverNotNecessary : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat),
    κ a = some Fixtures.two → κ b = some Fixtures.two →
      PerStarArrow κ a b fullDiag ∧ PerStarArrow κ a b fullDiagSplit ∧
      SameJointHitting κ a b fullDiag fullDiagSplit ∧
      PairingContextEquiv κ a b fullDiag fullDiagSplit ∧
      PointCover κ a b fullDiag fullDiagSplit ∧ ¬ PointCover κ a b fullDiagSplit fullDiag

/-- **Fixture: the invariant with no cover on either side** (calibration, proved in
`CaseTyped.CoproductJointContextCalibration`: `fixtureNeitherCovers_holds`; ledger G1.comp,
given S0.* and S1.syntax; the brief of this step, item 3: "a fixture of two per-star arrows with
SameJointHitting neither of which covers the other"): at a typing with an atom `e` of sort
`2 + 2` and an atom `b` of sort `2`, for every copairing `G` of `fullDiag` and `fullDiagSplit`
and every copairing `G'` of `fullDiagSplit` and `fullDiag`, the two in the other order,
- `G` and `G'` are per-star arrows `2 + 2 → 2`;
- they have the same capped hitting function on joint patterns (`SameJointHitting`), and so are
  equivalent in every one-hole context with pairing (`PairingContextEquiv`);
- **`G'` does not cover `G`, and `G` does not cover `G'`**.

By hand. The copairing respects and reflects the invariant (#541's (a′)), and the two operands
have it (`fixturePointCoverNotNecessary`). A cover of a copairing by a copairing is a cover of
each operand by the operand on its side, a star of a copairing relating inputs under its one
tag; and `fullDiag` does not cover `fullDiagSplit`, which stands on the right of `G` and on the
left of `G'`.

One copairing of each pair is written out, with no unifier and no choice (#529's `copairing`,
`copairOf_copairing`), so the fixture is not empty. No `HMGU`, the copairing being no execution.
The two arrows are ill-split, and no member. -/
def fixtureNeitherCovers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (e b : Nat),
    κ e = some (.sum Fixtures.two Fixtures.two) → κ b = some Fixtures.two →
    ∀ G G', CopairOf (rootSite 0) fullDiag fullDiagSplit G →
      CopairOf (rootSite 0) fullDiagSplit fullDiag G' →
      PerStarArrow κ e b G ∧ PerStarArrow κ e b G' ∧ SameJointHitting κ e b G G' ∧
        PairingContextEquiv κ e b G G' ∧ ¬ PointCover κ e b G G' ∧ ¬ PointCover κ e b G' G

/-- **Mutual point cover is not necessary for the invariant** (calibration, proved in
`CaseTyped.CoproductJointContextCalibration`: `pointCoverNotNecessary_holds`; ledger G1.comp,
given S0.* and S1.syntax; the review of #541, item 9: "Investigate whether mutual PointCover is
necessary for SameJointHitting"): there are an assignment, two atoms of generated types and two
per-star arrows between them that have the same capped hitting function on joint patterns
(`SameJointHitting`), that are equivalent in every one-hole context with pairing
(`PairingContextEquiv`), and neither of which covers the other (`PointCover`).

So #537's (J7), that two arrows covering each other have the invariant, has no converse, and
mutual point cover is strictly finer than the invariant on the per-star arrows: it counts stars
at any two pairs, and the invariant at the pairs inside the window of a joint pattern. The
witnesses are those of `fixtureNeitherCovers`, at the fixed typing of the arrows `2 + 2 → 2`.
An existence statement, with no `HMGU`. Nothing is said of the case-defined arrows: the
witnesses are ill-split. -/
def pointCoverNotNecessary : Prop :=
  ∃ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
    κ a = some A ∧ κ b = some B ∧ PerStarArrow κ a b F ∧ PerStarArrow κ a b F' ∧
      SameJointHitting κ a b F F' ∧ PairingContextEquiv κ a b F F' ∧
      ¬ PointCover κ a b F F' ∧ ¬ PointCover κ a b F' F

/-! ## The second part: the formers, with copairing -/

/-- **A relation that the copairing with a fixed per-star arrow keeps, the hole on either side**
(support; ledger S0.interface; the brief of this step, item 3: "what it is for a relation to be
kept also by copairing with a fixed arrow on either side, with the sorts it needs as
hypotheses"): a relation `R` between constellations, at each pair of atoms, such that
- the copairing with a fixed per-star arrow `g : C → A` keeps it, the hole on the left: if `R`
  relates `f` and `f'` at `(a, b)`, `a` an atom of sort `B`, it relates every copairing `[f, g]`
  and every copairing `[f', g]` at `(e, b)`, `e` an atom of sort `B + C`;
- and the hole on the right: it relates every `[g, f]` and every `[g, f']`, at an atom of sort
  `C + B`.

**The sorts.** The fixed arrow is at the atoms `c` and `b`, `c` of sort `C`; the atom `e` where
the copairing stands has the sum sort, and where `κ` has no atom of that sort the clause asks
nothing. The common target `b` is not asked a sort, as the common source of #537's pairing
clauses is not. The copairing is #529's `CopairOf`, a relation: each clause is for every
copairing of each side, however its stars are indexed. It is no execution, so no `HMGU` is in
question. Nothing is asked of the related constellations, and `R` need not be an equivalence
relation. Each former has one hole. -/
def RespectedByCopairing (κ : Nat → Option (CaseSort genSignature.Base))
    (R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop) : Prop :=
  (∀ (a b c e : Nat) (B C : CaseSort genSignature.Base)
      (g f f' F F' : RawConstellation signature),
      κ a = some B → κ c = some C → κ e = some (.sum B C) → PerStarArrow κ c b g → R a b f f' →
      CopairOf (rootSite 0) f g F → CopairOf (rootSite 0) f' g F' → R e b F F') ∧
    ∀ (a b c e : Nat) (B C : CaseSort genSignature.Base)
      (g f f' F F' : RawConstellation signature),
      κ a = some B → κ c = some C → κ e = some (.sum C B) → PerStarArrow κ c b g → R a b f f' →
      CopairOf (rootSite 0) g f F → CopairOf (rootSite 0) g f' F' → R e b F F'

/-- **A relation inside `≃_c` that the six one-hole formers keep** (support; ledger
S0.interface; the review of #541, item 9: "an explicitly extended grammar including
copairing"): a relation that #537's four formers keep, inside `≃_c`
(`PairingContexts.RespectedByFormers`: the selected composite with a per-star arrow on the left
and on the right, and the selected pairing with one, the hole on either side), and that the
copairing with a fixed per-star arrow keeps, the hole on either side (`RespectedByCopairing`).
The grammar is extended as a list of formers that a relation is asked to respect: no datatype of
contexts with a copairing former is defined. -/
def RespectedBySixFormers (κ : Nat → Option (CaseSort genSignature.Base))
    (R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop) : Prop :=
  PairingContexts.RespectedByFormers κ R ∧ RespectedByCopairing κ R

/-- **The invariant is the greatest relation that the six formers keep, where the assignment has
the reading context's sorts** (generated, proved in `CaseTyped.PairingContextLawProofs`:
`jointHittingGreatestWithCopairing_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU;
the review of #541, item 9: "whether the joint-pattern congruence is greatest for an explicitly
extended grammar including copairing (state availability hypotheses for intermediate sorts)";
the brief of this step, item 3: "'greatest' follows from #541's (R4) if the extended class is
contained in the old one. Say exactly which"): for one assignment `κ` of generated types to
atoms, three clauses, each with the hypotheses it takes and no other.
1. *The extended class is contained in the old one*: a relation that the six formers keep,
   inside `≃_c`, is one that the four keep. The six ask more of a relation, so they have fewer
   relations. No hypothesis.
2. *The six formers keep the invariant*: restricted to the per-star arrows between generated
   types (`PairingContexts.PerStarSameJointHitting`), `SameJointHitting` is one of those
   relations. No `HMGU`: the four formers' clauses are #537's, and the copairing's are from
   #541's (a′), the copairing of two per-star arrows being one.
3. *Greatest*: every relation of that kind relates two per-star arrows `A → B` between
   generated types, at the atoms `a` and `b`, only if they have the same capped hitting function
   on joint patterns. **`HMGU`, and an atom of sort `B × A` or of sort `A × B`.** No atom of
   sort `1`, and no atom of a sum sort.

By hand: clause 3 is #541's (R4), `jointHittingGreatestClauseClosedEndpoints`, at a relation of
the old class, which clause 1 gives; the separating context is (R4)'s, of the four formers, and
no copairing is taken in it. So adding the copairing to the formers changes neither clause 2's
answer nor clause 3's: under `HMGU` and where `κ` has an atom of one of the two product sorts,
`SameJointHitting` is the greatest relation inside `≃_c` that the six formers keep, on the
per-star arrows `A → B`, as it is for the four. **This is full abstraction where the assignment
has the sorts that the reading context uses, not a characterisation at every `κ`**; no product
type and no sum type is formed. A sum atom is a hypothesis of each instance of a copairing
clause, and of no clause here. The relation is between raw constellations: no quotient is
taken, no category is claimed, each former has one hole, and no datatype of contexts with a
copairing former is defined. -/
def jointHittingGreatestWithCopairing : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)),
    (∀ R, RespectedBySixFormers κ R → PairingContexts.RespectedByFormers κ R) ∧
    RespectedBySixFormers κ (PairingContexts.PerStarSameJointHitting κ) ∧
    (HMGU → ∀ R, RespectedBySixFormers κ R →
      ∀ (a b d : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
        κ a = some A → κ b = some B → (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
        PerStarArrow κ a b F → PerStarArrow κ a b F' → R a b F F' →
          SameJointHitting κ a b F F')

end PairingContextLaws

end TranscendentalSyntax.MLL.CaseTyped
