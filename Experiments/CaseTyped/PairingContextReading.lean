import Experiments.CaseTyped.PairingContexts

/-!
# R_c⁺: the reading context with closed endpoints, and the typed contexts, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues `CaseTyped.PairingContexts` (#537, the
contexts built by selected composition and by the selected pairing with a fixed arrow), after the
review of #537 (review 6169025961), in its items 7 and 9 and in its item 6. It is a
statement-first specification, as that module is: the definitions, and every target as a
`def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.PairingContextReadingProofs`; each docstring names its proof. Every statement here is
proved; none was found false, and the code of this module has not changed since the commit
that stated it. No statement of `CaseTyped.PairingContexts` is changed: the statements here
stand beside them, under new names.

**The two questions.**
- *The atom of sort `1`.* #537 reads the capped hitting function on joint patterns with a context
  that starts and ends at `1` (`jointWindowRead`), so (J5), (J6)'s greatest clause and the
  grammar's completeness take an atom of sort `1` besides an atom of the product sort `B × A`.
  For the contexts by composition alone #537 removed that atom
  (`contextEquivIffSameHittingClosedEndpoints`), with closed endpoints at the two arrows' own
  sorts. The review asks for the same here: "pair with identity at B×A, use a generic point with
  closed input c:A (one or two copies), then guard pair(Q,P) with closed output c':B. The
  resulting A→B pointed arrows can reuse pointed_arrow_cases and the two equivalence tests."
- *The typed domain.* `PairingContextEquiv` compares every result with every result, in every
  context, and is a relation on raw constellations. The review: "all-pairs observation of
  nondeterministic results is not automatically reflexive on arbitrary raw inputs … Export
  Context.Sends existence and closure for every typed context under HMGU by induction, then
  bundle typed equivalence and witness independence independently of the reading atoms."

**What it defines,** in the namespace `PairingContextReading`.
- `closedPoint n c`: the point with the closed input `c`, taken `n` times, `{[+i(c), −o(x)]}`
  with one star for each copy. With one copy it is the one-star arrow `[+i(c), −o(x)]`.
- `ReadsLeft a d n c c' P Q F E`: `E` is a result, at `F`, of the reading context whose pairing
  has the hole on the left: a selected pairing `⟨F, id⟩`, at an atom `d` of sort `B × A`; a
  selected composite of `closedPoint n c` then it; and a selected composite of that then the
  one-star arrow `[+i(pair(Q, P)), −o(c')]`. `ReadsRight`: the same with the hole on the right,
  `⟨id, F⟩`, at an atom of sort `A × B`, and the guard `pair(P, Q)`.
- `ReadsJointWindow`: what a result `E` of either context says of `F` at the joint pattern
  `pair(P, Q)`: it is a per-star arrow `A → B` each of whose stars relates `c` to `c'` and
  nothing else; it has a star iff some star of `F` hits the pattern; with one copy it has two
  distinct stars iff two distinct stars of `F` hit it; with two copies or more it has two
  distinct stars as soon as one star of `F` hits it; and the verdicts that follow.
- `PerStarPairingContextEquiv`: `PairingContextEquiv` restricted to the per-star arrows between
  generated types, written into the relation, as #537's `PairingContexts.PerStarSameJointHitting`
  is for `SameJointHitting`.

**The setting** is `CaseTyped.PairingContexts`'s: the per-star arrows between generated types
over the atoms of one assignment `κ`; composition is the selected execution and pairing the
selected pairing; the observation is the pole alone, `EquivC` at the result's location; every
statement about composites or pairings holds for every selected execution of each side, and
existence is stated apart, under `HMGU`.

**What it states.** None is proved here; all are proved in
`CaseTyped.PairingContextReadingProofs`.
- (R1) `jointWindowReadClosedEndpoints`: the reading. For a per-star `F : A → B`, an atom of
  sort `B × A`, closed values `c` of `A` and `c'` of `B`, and a joint pattern given by its two
  components under one sort context, every result of the context with the hole on the left
  reads the pattern (`ReadsJointWindow`). Existence apart, under `HMGU`.
- (R2) `jointHittingSeparationClosedEndpoints`: the separation. Results of two arrows that are
  `≃_c` come from arrows with "two distinct stars hit" alike, with one copy, and with "some star
  hits" alike, with two copies; so two per-star arrows without `SameJointHitting` are separated
  by one of the two contexts: for every execution the two results are not `≃_c`, and under
  `HMGU` they exist. The atoms asked are `a : A`, `b : B` and `d : B × A`.
- (R3) `jointWindowReadClosedEndpointsRight` and `jointHittingSeparationClosedEndpointsRight`:
  the same with the pairing in the other order, `⟨id, F⟩`, at an atom of sort `A × B`, and the
  guard `pair(P, Q)`.
- (R4) `jointHittingGreatestClauseClosedEndpoints`: every relation inside `≃_c` that the four
  formers keep (`PairingContexts.RespectedByFormers`) lies inside `SameJointHitting` on per-star
  arrows `a → b`, under `HMGU` and with an atom of sort `B × A`, or one of sort `A × B`.
  `jointHittingGreatestClosedEndpoints`: #537's seven clauses with that clause as the sixth.
- (R5) `pairingContextCompletenessClosedEndpoints`: `PairingContextEquiv` gives
  `SameJointHitting` on per-star arrows, under `HMGU` and with such an atom;
  `pairingContextIffSameJointHittingClosedEndpoints`: the fourth clause of
  `pairingContextGreatest`, with no atom of sort `1`; `pairingContextReadingInGrammar`: each of
  the two reading contexts is a context of #537's grammar, whose results are those of
  `ReadsLeft` and of `ReadsRight`.
- *The typed contexts* (the review's item 6): `pairingContextClosure`, a context of the grammar
  sends a per-star arrow between generated types to per-star arrows between generated types, at
  the context's result atoms, with no `HMGU`; `pairingContextTotality`, under `HMGU` every
  context has a result at every such arrow; `pairingContextWitnessIndependence`, two results of
  one context at one such arrow are `≃_c`, with no `HMGU`.
- *The typed bundle* `pairingContextEquivTyped`: on the per-star arrows between generated types,
  `PairingContextEquiv` is reflexive and symmetric with no hypothesis, and transitive through a
  per-star arrow under `HMGU`; restricted to those arrows it is kept by the four formers, with
  no hypothesis; so, under `HMGU`, it is an equivalence relation on the per-star arrows at each
  pair of sorted atoms. No atom of sort `1` and no atom of a product sort is asked.

**Where `HMGU` and the atoms enter the statements.**
- `HMGU` is a hypothesis of existence: of the existence clauses of (R1), (R2) and (R3); of (R4),
  (R5)'s completeness and its iff, which need the separating context's results to exist; of
  `pairingContextTotality`; and of the transitivity clause of the typed bundle, which is by
  totality: the middle arrow's results must exist. No clause about supplied executions takes it.
- An atom of a product sort, `B × A` or `A × B`, is a hypothesis of (R1) to (R5): the reading
  context's pairing lands there. No atom of sort `1` is asked anywhere.
- The typed contexts and the typed bundle ask no atom beyond the two that the arrows stand at.

**Source contract.**
- The review of #537 (review 6169025961), item 7: "Strongly recommend applying the same
  amplifier to J5 now: pair with identity at B×A, use a generic point with closed input c:A (one
  or two copies), then guard pair(Q,P) with closed output c':B. The resulting A→B pointed arrows
  can reuse pointed_arrow_cases and the two equivalence tests. This should remove the unit-atom
  premise of J5/J6/grammar completeness while retaining a suitable product atom, but is not
  proved here. Also support the opposite-order product atom A×B."
- The same review, item 6: "Distinguish greatest *relation* on raw constellations from a
  setoid/congruence on the typed domain: all-pairs observation of nondeterministic results is
  not automatically reflexive on arbitrary raw inputs. Typed reflexivity follows from J2/J3/J4
  and soundness, symmetry from EquivC, transitivity under sufficient existence (or the
  characterization). Export Context.Sends existence and closure for every typed context under
  HMGU by induction, then bundle typed equivalence and witness independence independently of the
  reading atoms."
- The same review, item 5: "It does not establish that B×A specifically is necessary in every
  typing missing it; an A×B atom supports the opposite-order pairing and other reachable product
  atoms may suffice. The theorem should be described as full abstraction under sufficient
  available sorts, not a characterization for every restricted κ. No product type formation
  follows." And item 9: "Remove the remaining unit-atom premise as above, prove typed context
  totality and the contextual equivalence bundle".
- The brief of this step (porter C3, wave 6 of #58's C3 programme), item 1, for the context
  ("pair F with the identity, at d; put in front the arrow a → a with one star, or two copies of
  it, whose guard is c and whose output is a variable; put behind the one-star arrow d → b with
  guard pair(Q, P) and output c′") and the targets (R1) to (R5); item 2, for closure, totality,
  witness independence and the typed bundle ("reflexive and symmetric with no hypothesis, and
  transitive through a per-star arrow under HMGU, by totality. No atom of sort 1 and no atom of
  a product sort").
- The statements it stands beside, in `CaseTyped.PairingContexts`: `jointWindowRead` (l. 475),
  `jointHittingSeparation` (l. 519), `jointHittingGreatest` (l. 587),
  `pairingContextCompleteness` (l. 788), `pairingContextGreatest` (l. 817), and, for the
  amplifier on contexts by composition, `hittingSeparationClosedEndpoints` (l. 860).
- The definitions it builds on: `SameJointHitting`, `JointWindowHit`, `JointWindowHitTwice`,
  `PairingContexts.RespectedByFormers`, `PairingContexts.PerStarSameJointHitting`,
  `PairingContexts.Context`, `PairingContexts.Context.Sends` and `PairingContextEquiv`
  (`CaseTyped.PairingContexts`); `oneStarArrow`, `StarRelates` and `SameHitting`
  (`CaseTyped.ContextualCongruence`); `groundSplit` (`CaseTyped.Realisation`);
  `SelectedCompositeExecution` (`CaseTyped.CutDischarge`); `SelectedPairingExecution`
  (`CaseTyped.ProductPairing`). None is changed.

**What is not claimed.**
- Any proof here: every statement is a `Prop`, proved in
  `CaseTyped.PairingContextReadingProofs`.
- That (R4) and (R5) hold at every assignment `κ`. They are full abstraction where the assignment
  has the sorts that the reading context uses: an atom of sort `B × A`, or one of sort `A × B`.
  They are not a characterisation at every `κ`, and no product type is formed. Some atom of a
  product sort is needed (`calNoProductAtom_greatest`, in `CaseTyped.PairingContextCalibration`);
  that it must be one of these two is not shown, and other product atoms may suffice.
- Anything about the case-defined arrows, on which pairing respects `≃_c` (#519); the
  distinction from `CaseHom` stays.
- That `PairingContextEquiv` is an equivalence relation on raw constellations. It is the
  greatest relation on raw constellations that the formers keep (#537), and need not be
  reflexive there; the typed bundle is about the per-star arrows between generated types only.
- A category, a quotient type or an identity type, or anything about univalence. The typed
  bundle states three laws of a relation and names no `Setoid` instance and no quotient.
- A context with more than one hole: simultaneous substitution in several factors is not
  stated.
- Anything at other sort signatures, at N, or about coproducts.
- That mutual point cover is, or is not, necessary for `SameJointHitting`: that is not settled.
- Anything about a cap other than two. The cap at two is the pole's threshold; whether a higher
  cap could be treated is not addressed.
- That the pole tells the empty constellation from an R_c-shaped arrow with a star at general
  types: the two contexts are arranged not to need it, as #537's closed endpoints are.
- A new pole or observation. `P_sh`, `≃_c`, Gate 0, the execution predicates, `ContextEquiv`,
  `SameHitting`, `SameJointHitting`, `PairingContextEquiv` and every existing statement are
  unchanged.

**Choices made here,** where the brief leaves something open.
- *The point's copies* are a number `n`, and the point is `closedPoint n c`. (R1) is stated for
  every `n ≥ 1`, with its clause for one copy at `n = 1` and its clause for two copies at every
  `n ≥ 2`; (R2) uses `n = 1` and `n = 2` only.
- *The closed values `c` and `c'`* are any closed values of `A` and of `B`. (R2)'s separating
  context is given for every such pair: its pattern and its number of copies do not depend on
  them. Generated types have closed values (`isValue_genValue`), so nothing holds by vacuity.
- *The result of a reading context is named by a relation* (`ReadsLeft`, `ReadsRight`), which
  hides the two intermediate executions; "for every execution" is "for every `E` that the
  relation holds of".
- *(R1) states the count on the stars of the result* (`Occurs`), as #537's `jointWindowRead`
  does, with each star's relation; its verdicts are "the empty constellation", "R_c-shaped with
  a star" and "fails every test". That the second is a member is not claimed: `c` need not be
  the only value of `A`.
- *(R3) is two statements of its own*, word for word (R1) and (R2) with `ReadsRight` and an atom
  of sort `A × B`.
- *(R4) and (R5) take either atom*, as a disjunction on one atom `d`.
- *The typed bundle* states transitivity through a per-star arrow, as #533's
  `contextEquiv_greatestCongruence` does: only the middle arrow is asked to be one. Its last
  clause states the three laws once more on the subtype of the per-star arrows at one pair of
  atoms, as Lean's `Equivalence`: a proposition about a relation.
- *`PerStarPairingContextEquiv` is one of the relations that the formers keep*, with no
  hypothesis: the results of a former at per-star arrows are per-star arrows.

**Choice.** `SelectedCompositeExecution` and `SelectedPairingExecution` depend on
`Classical.choice` in the library, so every definition and statement here that mentions a selected
composite or pairing does, sixteen of the eighteen declarations: all but
`PairingContextReading.closedPoint` and `PairingContextReading.ReadsJointWindow`, which depend
on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: `closedPoint`
(S0.sequent); `ReadsLeft`, `ReadsRight`, `ReadsJointWindow` and `PerStarPairingContextEquiv`
(S0.interface). Generated here, each stated here and proved in
`CaseTyped.PairingContextReadingProofs`, none a target row, since in the base scope target rows
stand only in `CaseTyped.Targets`: `jointWindowReadClosedEndpoints`,
`jointHittingSeparationClosedEndpoints`, `jointWindowReadClosedEndpointsRight`,
`jointHittingSeparationClosedEndpointsRight`, `jointHittingGreatestClauseClosedEndpoints`,
`jointHittingGreatestClosedEndpoints`, `pairingContextCompletenessClosedEndpoints`,
`pairingContextIffSameJointHittingClosedEndpoints`, `pairingContextTotality` and
`pairingContextEquivTyped` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`pairingContextReadingInGrammar`, `pairingContextClosure` and
`pairingContextWitnessIndependence` (G1.comp, given S0.*, S1.syntax and S1.wire).

**Imports.** `CaseTyped.PairingContexts`, for the invariant, the grammar and the relations of
the bundle; through it `CaseTyped.ContextualCongruence` (`oneStarArrow`, `StarRelates`),
`CaseTyped.CutDischarge` (`SelectedCompositeExecution`), `CaseTyped.ProductPairing`
(`SelectedPairingExecution`), `CaseTyped.Realisation` (`groundSplit`) and
`CaseTyped.Constellations` (`RcShaped`). No calibration module, and no proof module of this
step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The two reading contexts -/

namespace PairingContextReading

/-- **The point with a closed input, taken `n` times** (support; ledger S0.sequent; the review of
#537, item 7: "a generic point with closed input c:A (one or two copies)"): the constellation
`{[+i(c), −o(x)]}` with one star for each of `n` copies of the guard `c`, a ground split
(`groundSplit`) whose `n` guards are equal. For a closed value `c` of `A` it is a per-star arrow
`A → A`, each of whose stars relates `c` to every value of `A`. With one copy it is the one-star
arrow `oneStarArrow c X`, by definition; with two, the pole sees "two stars at one input" as soon
as one star of what follows is reached. -/
def closedPoint (n : Nat) (c : Term signature) : RawConstellation signature :=
  groundSplit (List.replicate n c) fun _ => X

/-- **`E` is a result, at `F`, of the reading context with the hole on the left** (support; ledger
S0.interface; the brief of this step, item 1: "pair F with the identity, at d; put in front the
arrow a → a with one star, or two copies of it, whose guard is c and whose output is a variable;
put behind the one-star arrow d → b with guard pair(Q, P) and output c′"): there are
- a selected pairing `P₁` of `F` with the identity `[+i(x), −o(x)]`, the hole on the left,
  `⟨F, id⟩ : A → B × A`;
- a selected composite `Q₁` of the closed point `closedPoint n c` then `P₁`;
- and `E` is a selected composite of `Q₁` then the one-star arrow `[+i(pair(Q, P)), −o(c')]`.

Here `a` is the atom of the arrows' input and `d` the atom at which the pairing lands, meant of
sort `B × A`: the pairing lists `(output, input)`, so the joint pattern `pair(P, Q)` of `A × B`
is read by the guard `pair(Q, P)`. A relation: the three executions are not functions. It names
no assignment: the execution predicates read none. -/
def ReadsLeft (a d n : Nat) (c c' P Q : Term signature) (F E : RawConstellation signature) :
    Prop :=
  ∃ P₁ Q₁, SelectedPairingExecution a F (oneStarArrow X X) P₁ ∧
    SelectedCompositeExecution a (closedPoint n c) P₁ Q₁ ∧
    SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm Q P) c') E

/-- **`E` is a result, at `F`, of the reading context with the hole on the right** (support;
ledger S0.interface; the review of #537, item 7: "Also support the opposite-order product atom
A×B"): as `ReadsLeft`, with the selected pairing `⟨id, F⟩ : A → A × B`, the hole on the right,
landing at an atom `d` meant of sort `A × B`, and the guard `pair(P, Q)`, in the pattern's own
order. -/
def ReadsRight (a d n : Nat) (c c' P Q : Term signature) (F E : RawConstellation signature) :
    Prop :=
  ∃ P₁ Q₁, SelectedPairingExecution a (oneStarArrow X X) F P₁ ∧
    SelectedCompositeExecution a (closedPoint n c) P₁ Q₁ ∧
    SelectedCompositeExecution d Q₁ (oneStarArrow (pairTerm P Q) c') E

/-- **`E` reads the capped count of `F` at the joint pattern `pair(P, Q)`, at the pair
`(c, c')`, with `n` copies of the point** (support; ledger S0.interface; the brief of this step,
(R1): "the result is a per-star arrow a → b whose stars relate c to c′ only. With one copy it
hits that point as F hits pair(P, Q), once and twice; with two copies it hits it twice as soon as
F hits"): eight clauses on a constellation `E`, at the atoms `a` and `b` of `F`.
1. `E` is a per-star arrow `A → B`, at `(a, b)`.
2. Each star of `E` relates `c` to `c'`, and nothing else.
3. `E` has a star iff some star of `F` hits `pair(P, Q)` (`JointWindowHit`).
4. With one copy, `E` has two distinct stars iff two distinct stars of `F` hit it
   (`JointWindowHitTwice`).
5. With two copies or more, `E` has two distinct stars as soon as some star of `F` hits it.
6. If no star of `F` hits it, `E` is the empty constellation.
7. With one copy, if a star of `F` hits it and no two distinct stars do, `E` is R_c-shaped with a
   star. It is not claimed to be a member: `c` need not be the only value of `A`.
8. If `E` has two distinct stars, it fails every test: both relate the input `c`, so its splits
   are ill-shaped.

The count is of the stars of `E`, by their indices (`Occurs`); nothing is said of shadow
classes. By 2, a star of `E` is a star that hits the point `(c, c')`. The cap at two is the
pole's threshold: clauses 6 to 8 are what the pole sees of none, one and several. -/
def ReadsJointWindow (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F : RawConstellation signature) (Γ : SortCtx genSignature) (P Q c c' : Term signature)
    (n : Nat) (E : RawConstellation signature) : Prop :=
  PerStarArrow κ a b E ∧
    (∀ o, Occurs E o → ∀ x₀ z, StarRelates κ a b E o x₀ z ↔ x₀ = c ∧ z = c') ∧
    ((∃ o, Occurs E o) ↔ JointWindowHit κ a b F Γ (pairTerm P Q)) ∧
    (n = 1 → ((∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ↔
      JointWindowHitTwice κ a b F Γ (pairTerm P Q))) ∧
    (2 ≤ n → JointWindowHit κ a b F Γ (pairTerm P Q) →
      ∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') ∧
    (¬ JointWindowHit κ a b F Γ (pairTerm P Q) → E = emptyConstellation signature) ∧
    (n = 1 → JointWindowHit κ a b F Γ (pairTerm P Q) →
      ¬ JointWindowHitTwice κ a b F Γ (pairTerm P Q) →
        RcShaped κ (arrowPlacement a b) E ∧ ∃ k, Occurs E k) ∧
    ((∃ o o', o ≠ o' ∧ Occurs E o ∧ Occurs E o') → ∀ T, ¬ PSh (arrowLocation κ a b) E T)

/-- **Equivalence in every one-hole context with pairing, on the per-star arrows between
generated types** (support; ledger S0.interface; the review of #537, item 6: "a
setoid/congruence on the typed domain"): `F` and `F'` are per-star arrows from `a` to `b`, atoms
that `κ` sorts, and are equivalent in every context of the grammar (`PairingContextEquiv`). The
restriction is written into the relation so that it can be one of the relations of
`PairingContexts.RespectedByFormers`, as #537's `PairingContexts.PerStarSameJointHitting` is. A
relation between raw constellations: no quotient is taken. -/
def PerStarPairingContextEquiv (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature) : Prop :=
  (∃ A, κ a = some A) ∧ (∃ B, κ b = some B) ∧ PerStarArrow κ a b F ∧ PerStarArrow κ a b F' ∧
    PairingContextEquiv κ a b F F'

end PairingContextReading

open PairingContextReading

/-! ## (R1) and (R2): the reading and the separation, at an atom of sort `B × A` -/

/-- **(R1) The reading context with closed endpoints reads the capped count at a joint pattern**
(generated, proved in `CaseTyped.PairingContextReadingProofs`:
`jointWindowReadClosedEndpoints_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #537, item 7; the brief of this step, (R1): "for every execution, the
result is a per-star arrow a → b whose stars relate c to c′ only. With one copy it hits that
point as F hits pair(P, Q), once and twice; with two copies it hits it twice as soon as F hits.
Existence apart, under HMGU"): for a per-star arrow `F : A → B` between generated types, at the
atoms `a` and `b`, with or without a star, an atom `d` of sort `B × A`, typed patterns `P` of
`T_A` and `Q` of `T_B` under one sort context `Γ`, so that `pair(P, Q)` is a joint pattern of
`A × B`, and closed values `c` of `A` and `c'` of `B`:
- the identity `[+i(x), −o(x)] : A → A`, the closed point with any number of copies, at
  `(a, a)`, and the guard `[+i(pair(Q, P)), −o(c')] : B × A → B`, at `(d, b)`, are per-star
  arrows;
- *every execution*: for every number `n ≥ 1` of copies, every result `E` of the context with the
  hole on the left (`PairingContextReading.ReadsLeft`) reads the capped count of `F` at
  `pair(P, Q)` (`PairingContextReading.ReadsJointWindow`): a per-star arrow `A → B` whose stars
  relate `c` to `c'` only, with a star iff a star of `F` hits the pattern, with two distinct
  stars iff two distinct stars of `F` hit it when `n = 1`, and with two distinct stars as soon as
  one star of `F` hits it when `n ≥ 2`;
- *existence, apart*: under `HMGU`, a result exists for every `n`.

No atom of sort `1` is asked: the context starts at `a` and ends at `b`. #537's `jointWindowRead`
is the reading between the generic point from `1` and a guard into `1`; here the endpoints are
closed values of the arrow's own sorts, and the point is taken once or twice. The equality proved
of a result's stars is a count by indices. -/
def jointWindowReadClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    κ d = some (.prod B A) →
    ∀ F, PerStarArrow κ a b F →
    ∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
      PerStarArrow κ a a (oneStarArrow X X) ∧ (∀ n, PerStarArrow κ a a (closedPoint n c)) ∧
      PerStarArrow κ d b (oneStarArrow (pairTerm Q P) c') ∧
      (∀ n E, 0 < n → ReadsLeft a d n c c' P Q F E → ReadsJointWindow κ a b F Γ P Q c c' n E) ∧
      (HMGU → ∀ n, ∃ E, ReadsLeft a d n c c' P Q F E)

/-- **(R2) Arrows that differ at a joint pattern are separated, with closed endpoints**
(generated, proved in `CaseTyped.PairingContextReadingProofs`:
`jointHittingSeparationClosedEndpoints_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the brief of this step, (R2): "if two per-star arrows lack SameJointHitting, one of the
two contexts separates them: for every execution the two results are not ≃_c, and under HMGU they
exist. The hypotheses on atoms are a : A, b : B and d : B × A only"): for per-star arrows `F` and
`F'` from `A` to `B`, generated types, at the atoms `a` and `b`, and an atom `d` of sort `B × A`,
- *the two thresholds are told apart*: for typed patterns `P` of `T_A` and `Q` of `T_B` under one
  context, closed values `c` of `A` and `c'` of `B`, and results `E` of `F` and `E'` of `F'` in
  the context with the hole on the left that are `≃_c` at `⊢ A^⊥, B`,
  - with one copy of the point, two distinct stars of `F` hit `pair(P, Q)` iff two distinct stars
    of `F'` do;
  - with two copies, some star of `F` hits it iff some star of `F'` does;
- *separation*: if `F` and `F'` do not have the same capped hitting function on joint patterns,
  there are such `P` and `Q` and a number of copies, one or two, such that for all closed values
  `c` of `A` and `c'` of `B` no result of `F` is `≃_c` to a result of `F'`; and, under `HMGU`,
  results of both exist.

With one copy the pole reads "two or more" against "none or one", an ill-split arrow against the
empty constellation or an R_c-shaped arrow with a star; with two copies it reads "one or more"
against "none", an ill-split arrow against the empty constellation. It is not asked to tell the
empty constellation from an R_c-shaped arrow with a star. The relation between the results is
`≃_c`; `HMGU` is a hypothesis of the existence clause only. -/
def jointHittingSeparationClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    κ d = some (.prod B A) →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' →
      (∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
        InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
        (∀ E E', ReadsLeft a d 1 c c' P Q F E → ReadsLeft a d 1 c c' P Q F' E' →
          EquivC (arrowLocation κ a b) E E' →
            (JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
              JointWindowHitTwice κ a b F' Γ (pairTerm P Q))) ∧
        ∀ E E', ReadsLeft a d 2 c c' P Q F E → ReadsLeft a d 2 c c' P Q F' E' →
          EquivC (arrowLocation κ a b) E E' →
            (JointWindowHit κ a b F Γ (pairTerm P Q) ↔
              JointWindowHit κ a b F' Γ (pairTerm P Q))) ∧
      (¬ SameJointHitting κ a b F F' →
        ∃ (Γ : SortCtx genSignature) (P Q : Term signature) (n : Nat), InT genSignature Γ A P ∧
          InT genSignature Γ B Q ∧ (n = 1 ∨ n = 2) ∧
          ∀ c c', IsValue genSignature A c → IsValue genSignature B c' →
            (∀ E E', ReadsLeft a d n c c' P Q F E → ReadsLeft a d n c c' P Q F' E' →
              ¬ EquivC (arrowLocation κ a b) E E') ∧
            (HMGU → ∃ E E', ReadsLeft a d n c c' P Q F E ∧ ReadsLeft a d n c c' P Q F' E'))

/-! ## (R3): the pairing in the other order, at an atom of sort `A × B` -/

/-- **(R3) The reading, with the pairing in the other order** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `jointWindowReadClosedEndpointsRight_holds`; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #537, item 7: "Also support the
opposite-order product atom A×B"; the brief of this step, (R3): "the same with the pairing
⟨id, F⟩ at an atom of sort A × B and the guard pair(P, Q)"): (R1) with an atom `d` of sort
`A × B`, the guard `[+i(pair(P, Q)), −o(c')] : A × B → B`, and the context with the hole on the
right (`PairingContextReading.ReadsRight`). The pairing `⟨id, F⟩` lists `(input, output)`, so the
guard reads the joint pattern in its own order. Existence apart, under `HMGU`; no atom of sort
`1`. -/
def jointWindowReadClosedEndpointsRight : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    κ d = some (.prod A B) →
    ∀ F, PerStarArrow κ a b F →
    ∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
      InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
      PerStarArrow κ a a (oneStarArrow X X) ∧ (∀ n, PerStarArrow κ a a (closedPoint n c)) ∧
      PerStarArrow κ d b (oneStarArrow (pairTerm P Q) c') ∧
      (∀ n E, 0 < n → ReadsRight a d n c c' P Q F E → ReadsJointWindow κ a b F Γ P Q c c' n E) ∧
      (HMGU → ∀ n, ∃ E, ReadsRight a d n c c' P Q F E)

/-- **(R3) The separation, with the pairing in the other order** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `jointHittingSeparationClosedEndpointsRight_holds`;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, (R3)): (R2)
with an atom `d` of sort `A × B` and the context with the hole on the right
(`PairingContextReading.ReadsRight`). The atoms asked are `a : A`, `b : B` and `d : A × B`. The
relation between the results is `≃_c`; `HMGU` is a hypothesis of the existence clause only. -/
def jointHittingSeparationClosedEndpointsRight : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    κ d = some (.prod A B) →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' →
      (∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature), InT genSignature Γ A P →
        InT genSignature Γ B Q → IsValue genSignature A c → IsValue genSignature B c' →
        (∀ E E', ReadsRight a d 1 c c' P Q F E → ReadsRight a d 1 c c' P Q F' E' →
          EquivC (arrowLocation κ a b) E E' →
            (JointWindowHitTwice κ a b F Γ (pairTerm P Q) ↔
              JointWindowHitTwice κ a b F' Γ (pairTerm P Q))) ∧
        ∀ E E', ReadsRight a d 2 c c' P Q F E → ReadsRight a d 2 c c' P Q F' E' →
          EquivC (arrowLocation κ a b) E E' →
            (JointWindowHit κ a b F Γ (pairTerm P Q) ↔
              JointWindowHit κ a b F' Γ (pairTerm P Q))) ∧
      (¬ SameJointHitting κ a b F F' →
        ∃ (Γ : SortCtx genSignature) (P Q : Term signature) (n : Nat), InT genSignature Γ A P ∧
          InT genSignature Γ B Q ∧ (n = 1 ∨ n = 2) ∧
          ∀ c c', IsValue genSignature A c → IsValue genSignature B c' →
            (∀ E E', ReadsRight a d n c c' P Q F E → ReadsRight a d n c c' P Q F' E' →
              ¬ EquivC (arrowLocation κ a b) E E') ∧
            (HMGU → ∃ E E', ReadsRight a d n c c' P Q F E ∧ ReadsRight a d n c c' P Q F' E'))

/-! ## (R4): the greatest clause, and the bundle, with no atom of sort `1` -/

/-- **(R4) The greatest clause with no atom of sort `1`** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `jointHittingGreatestClauseClosedEndpoints_holds`;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, (R4): "every
relation that the four formers keep, inside ≃_c, lies inside SameJointHitting on per-star arrows
a → b, under HMGU and an atom of sort B × A, or one of sort A × B"): for one assignment `κ`, with
principal unifiers, every relation inside `≃_c` that the four one-hole formers keep
(`PairingContexts.RespectedByFormers`) relates two per-star arrows `A → B` between generated
types, at the atoms `a` and `b`, only if they have the same capped hitting function on joint
patterns, provided some atom `d` has the sort `B × A` or the sort `A × B`.

#537's sixth clause of `jointHittingGreatest` takes an atom of sort `1` besides an atom of sort
`B × A`. Here no atom of sort `1` is asked, and the product atom may be of either order. `HMGU`
makes the separating context's results exist. **This is full abstraction where the assignment
has the sorts that the reading context uses, not a characterisation at every `κ`**: with no atom
of a product sort the clause fails (`calNoProductAtom_greatest`); that the atom must be of one of
these two sorts is not shown, and other product atoms may suffice. No product type is formed. -/
def jointHittingGreatestClauseClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)), HMGU →
    ∀ R, PairingContexts.RespectedByFormers κ R →
      ∀ (a b d : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
        κ a = some A → κ b = some B → (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
        PerStarArrow κ a b F → PerStarArrow κ a b F' → R a b F F' →
          SameJointHitting κ a b F F'

/-- **(R4) The bundle, with no atom of sort `1`** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `jointHittingGreatestClosedEndpoints_holds`; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, (R4): "Then the bundle
of #537's seven clauses with that clause in place of the sixth, as a statement of its own"): for
one assignment `κ` of generated types to atoms, the seven clauses of #537's
`jointHittingGreatest`, each with the hypotheses it takes and no other, the sixth replaced.
1. *Inside `≃_c`*: per-star arrows between generated types with the same capped hitting function
   on joint patterns are `≃_c`. No hypothesis.
2. *Reflexive.* No hypothesis.
3. *Symmetric.* No hypothesis.
4. *Transitive.* No hypothesis.
5. *The four formers keep it*: restricted to the per-star arrows between generated types
   (`PairingContexts.PerStarSameJointHitting`), it is one of the relations of clause 6
   (`PairingContexts.RespectedByFormers`). No `HMGU`.
6. *Greatest*: every relation of that kind, on per-star arrows `A → B` between generated types,
   is inside it. **`HMGU`, and an atom of sort `B × A` or of sort `A × B`.** No atom of sort `1`.
7. *It refines the rectangle invariant* `SameHitting`. No hypothesis.

So, under `HMGU` and where `κ` has an atom of one of those two product sorts, `SameJointHitting`
is the greatest relation of clause 6's kind on the per-star arrows `A → B`: full abstraction
where the assignment has the sorts that the reading context uses, not a characterisation at
every `κ`. The relation is between raw constellations: no quotient is taken, no category is
claimed, each former has one hole, and nothing is said of the case-defined arrows. -/
def jointHittingGreatestClosedEndpoints : Prop :=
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
      ∀ (a b d : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
        κ a = some A → κ b = some B → (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
        PerStarArrow κ a b F → PerStarArrow κ a b F' → R a b F F' →
          SameJointHitting κ a b F F') ∧
    ∀ (a b : Nat) (F F' : RawConstellation signature), SameJointHitting κ a b F F' →
      SameHitting κ a b F F'

/-! ## (R5): the grammar, with no atom of sort `1` -/

/-- **(R5) Completeness of the grammar, with no atom of sort `1`** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `pairingContextCompletenessClosedEndpoints_holds`;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, (R5)): with
principal unifiers and an atom `d` of sort `B × A` or of sort `A × B`, two per-star arrows
`A → B` between generated types that are equivalent in every context of the grammar
(`PairingContextEquiv`) have the same capped hitting function on joint patterns. #537's
`pairingContextCompleteness` without its atom of sort `1`, and with either order of the product
atom. By hand: the two reading contexts are contexts of the grammar
(`pairingContextReadingInGrammar`). `HMGU` makes their results exist. Full abstraction where the
assignment has such an atom, not a characterisation at every `κ`. -/
def pairingContextCompletenessClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
    ∀ F F', PerStarArrow κ a b F → PerStarArrow κ a b F' → HMGU →
      PairingContextEquiv κ a b F F' → SameJointHitting κ a b F F'

/-- **(R5) On per-star arrows, equivalence in every one-hole context with pairing is the capped
hitting function on joint patterns, with no atom of sort `1`** (generated, proved in
`CaseTyped.PairingContextReadingProofs`:
`pairingContextIffSameJointHittingClosedEndpoints_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; the brief of this step, (R5): "the fourth clause of pairingContextGreatest
with no atom of sort 1"): for one assignment `κ`, with principal unifiers and an atom `d` of sort
`B × A` or of sort `A × B`, two per-star arrows `A → B` between generated types are equivalent in
every context of the grammar iff they have the same capped hitting function on joint patterns.
`HMGU` and the product atom are hypotheses of the direction from the contexts to the invariant;
the other direction is #537's `pairingContextSoundness`, which takes none. The first three
clauses of `pairingContextGreatest` take no hypothesis and are not restated. -/
def pairingContextIffSameJointHittingClosedEndpoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)), HMGU →
    ∀ (a b d : Nat) (A B : CaseSort genSignature.Base) (F F' : RawConstellation signature),
      κ a = some A → κ b = some B → (κ d = some (.prod B A) ∨ κ d = some (.prod A B)) →
      PerStarArrow κ a b F → PerStarArrow κ a b F' →
        (PairingContextEquiv κ a b F F' ↔ SameJointHitting κ a b F F')

/-- **(R5) The two reading contexts are contexts of the grammar** (generated, proved in
`CaseTyped.PairingContextReadingProofs`: `pairingContextReadingInGrammar_holds`; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; the brief of this step, (R5): "Each of the two reading
contexts is a context of the grammar"): at atoms `a : A` and `b : B`, for typed patterns `P` of
`T_A` and `Q` of `T_B` under one context, closed values `c` of `A` and `c'` of `B`, and any
number `n` of copies,
- with an atom `d` of sort `B × A`, some context of `PairingContexts.Context`, from `(a, b)` to
  `(a, b)`, sends each constellation `F` to exactly the results of the reading context with the
  hole on the left (`PairingContextReading.ReadsLeft`);
- with an atom `d` of sort `A × B`, some context sends each `F` to exactly the results of the one
  with the hole on the right (`PairingContextReading.ReadsRight`).

By hand: a composition behind, around a composition in front, around a pairing, around the hole,
a context of depth three with one hole. No `HMGU`: nothing is said to exist but the context,
which is data. -/
def pairingContextReadingInGrammar : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b d : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ (Γ : SortCtx genSignature) (P Q c c' : Term signature) (n : Nat),
      InT genSignature Γ A P → InT genSignature Γ B Q → IsValue genSignature A c →
      IsValue genSignature B c' →
      (κ d = some (.prod B A) → ∃ C : PairingContexts.Context κ a b a b,
        ∀ F E, C.Sends F E ↔ ReadsLeft a d n c c' P Q F E) ∧
      (κ d = some (.prod A B) → ∃ C : PairingContexts.Context κ a b a b,
        ∀ F E, C.Sends F E ↔ ReadsRight a d n c c' P Q F E)

/-! ## The typed contexts: closure, totality and witness independence -/

/-- **Closure: a context sends a per-star arrow between generated types to per-star arrows
between generated types** (generated, proved in `CaseTyped.PairingContextReadingProofs`:
`pairingContextClosure_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of
#537, item 6: "Export Context.Sends existence and closure for every typed context"; the brief of
this step, item 2: "a context of the grammar sends a per-star arrow between generated types to
per-star arrows between generated types, at the context's result atoms. No HMGU"): for a per-star
arrow `F : A → B` between generated types, at the atoms `a` and `b`, with or without a star, and
a context `C` of the grammar from `(a, b)` to `(a', b')`, the atoms `a'` and `b'` are sorted by
`κ`, and every constellation that `C` sends `F` to is a per-star arrow at `(a', b')`. For every
selected execution at each former, at any depth; no `HMGU`. -/
def pairingContextClosure : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b') (E : RawConstellation signature),
      C.Sends F E → ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E

/-- **Totality: under `HMGU`, every context has a result at every per-star arrow between
generated types** (generated, proved in `CaseTyped.PairingContextReadingProofs`:
`pairingContextTotality_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #537, item 6: "Export Context.Sends existence … for every typed context under HMGU by
induction"; the brief of this step, item 2): with principal unifiers, for a per-star arrow
`F : A → B` between generated types, with or without a star, every context `C` of the grammar
from `(a, b)` sends `F` to some constellation. So `PairingContextEquiv` does not hold by vacuity
at any context, under `HMGU`. `HMGU` is the hypothesis of existence of each former's selected
execution; by hand, by induction on the context, with closure for the inner result. -/
def pairingContextTotality : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b'), ∃ E, C.Sends F E

/-- **Witness independence: two results of one context at one per-star arrow are `≃_c`**
(generated, proved in `CaseTyped.PairingContextReadingProofs`:
`pairingContextWitnessIndependence_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the
review of #537, item 6: "bundle typed equivalence and witness independence"; the brief of this
step, item 2: "two results of one context at one such arrow are ≃_c. No HMGU. This is reflexivity
of PairingContextEquiv there"): for a per-star arrow `F : A → B` between generated types, with or
without a star, and a context `C` of the grammar from `(a, b)` to `(a', b')`, any two
constellations that `C` sends `F` to are `≃_c` at `⊢ A'^⊥, B'`. So the choices of executions
inside a context are not observed by the pole. The relation proved is `≃_c`, not an equality of
constellations; no `HMGU`. -/
def pairingContextWitnessIndependence : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : PairingContexts.Context κ a b a' b') (E E' : RawConstellation signature),
      C.Sends F E → C.Sends F E' → EquivC (arrowLocation κ a' b') E E'

/-! ## The typed bundle -/

/-- **The typed bundle: on the per-star arrows between generated types, equivalence in every
one-hole context with pairing is reflexive, symmetric and, under `HMGU`, transitive, and the four
formers keep it** (generated, proved in `CaseTyped.PairingContextReadingProofs`:
`pairingContextEquivTyped_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #537, item 6: "Typed reflexivity follows from J2/J3/J4 and soundness, symmetry from
EquivC, transitivity under sufficient existence … bundle typed equivalence and witness independence
independently of the reading atoms"; the brief of this step, item 2: "PairingContextEquiv is
reflexive and symmetric with no hypothesis, and transitive through a per-star arrow under HMGU, by
totality. No atom of sort 1 and no atom of a product sort"): for one assignment `κ`, five clauses,
each with the hypotheses it takes and no other.
1. *Reflexive* on the per-star arrows between generated types: witness independence. No `HMGU`.
2. *Symmetric*, as `≃_c` is. No hypothesis: nothing is asked of the two constellations.
3. *Transitive* through a per-star arrow between generated types. **`HMGU`**: the middle arrow
   must have a result in each context (`pairingContextTotality`). Nothing is asked of the two
   outer constellations.
4. *The four formers keep it, on the typed domain*: restricted to the per-star arrows between
   generated types (`PairingContextReading.PerStarPairingContextEquiv`), it is one of the
   relations of `PairingContexts.RespectedByFormers`: inside `≃_c`, and kept by every selected
   composite with a per-star arrow on the left and on the right and by every selected pairing
   with a fixed per-star arrow, the hole on either side, the results being per-star arrows
   between generated types again. No `HMGU`.
5. *So, under `HMGU`, it is an equivalence relation on the per-star arrows at each pair of sorted
   atoms*: the three laws, on the subtype of the per-star arrows at `(a, b)`, as Lean's
   `Equivalence`. **`HMGU`**, for transitivity.

No atom of sort `1` and no atom of a product sort is asked: none of this reads a joint pattern.
**What is not claimed:** that `PairingContextEquiv` is reflexive, or an equivalence relation, on
arbitrary raw constellations, where it compares every result with every result; a quotient type,
a `Setoid` instance or a category; or that the relation is `SameJointHitting`, which is (R5)'s,
with its atom. Every clause about composites or pairings is for every selected execution of each
side. -/
def pairingContextEquivTyped : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)),
    (∀ (a b : Nat) (A B : CaseSort genSignature.Base) (F : RawConstellation signature),
      κ a = some A → κ b = some B → PerStarArrow κ a b F → PairingContextEquiv κ a b F F) ∧
    (∀ (a b : Nat) (F F' : RawConstellation signature), PairingContextEquiv κ a b F F' →
      PairingContextEquiv κ a b F' F) ∧
    (HMGU → ∀ (a b : Nat) (A B : CaseSort genSignature.Base)
      (F F' F'' : RawConstellation signature), κ a = some A → κ b = some B →
      PerStarArrow κ a b F' → PairingContextEquiv κ a b F F' → PairingContextEquiv κ a b F' F'' →
        PairingContextEquiv κ a b F F'') ∧
    PairingContexts.RespectedByFormers κ (PerStarPairingContextEquiv κ) ∧
    (HMGU → ∀ (a b : Nat) (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
      Equivalence fun (F F' : { F : RawConstellation signature // PerStarArrow κ a b F }) =>
        PairingContextEquiv κ a b F.1 F'.1)

end TranscendentalSyntax.MLL.CaseTyped
