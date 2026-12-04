import Experiments.CaseTyped.ArrowQuotientDistributive

/-!
# R_c⁺: a direct two-star representative of the distribution, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the first of
the two focused experiments that the reviews of #559 and #558 set: the review of #559 (6178183346,
item 6): "A direct two-star representative of distribution can serve as a focused HMGU-free
experiment; showing its relation equals the canonical class is not by itself a proof of HMGU-free
execution of the canonical construction". The owner is `CaseTyped.ArrowQuotient`'s, with #559's
distributivity (`CaseTyped.ArrowQuotientDistributive`): the `≃_c`-classes of the case-defined
arrows at the fixed typing over a sort signature `S`. Statement first: this module holds the
definitions and every target as a `def … : Prop`, **with no proof but those a definition needs**.
The statements were committed before any proof (4dfae488); the three targets are now proved, each
in full, in `CaseTyped.DirectWitnessesProofs`. Every name is in the namespace `DirectWitnesses`.

**What it defines**, over a sort signature `S`.
- *The direct arrow, written out* (`distStar`, `distArrow`): two stars,
  `[+(0)(inl(pair(x, y))), −(1)(pair(x, inl y))]` and
  `[+(0)(inr(pair(x, y))), −(1)(pair(x, inr y))]`, that is `inl(pair(x, y)) ↦ pair(x, inl y)` and
  `inr(pair(x, z)) ↦ pair(x, inr z)`: the mirror of #559's written-out inverse `undistArrow`, a case
  split on the summand.
- *That it is a representative at every three sorts* (`DistAt`), and its class (`directDist`).

**What it states.** Each is a target, proved as `X_holds` in `CaseTyped.DirectWitnessesProofs`.
- `directArrow`: typing and membership, determinacy stated apart, so a representative; its
  relation is #559's `distRel`, an equality of relations.
- `directClass`: it is `≃_c` to every actual construction of #559's canonical arrow, and its class
  is #559's canonical class `dist`, at every proof of the statements that `dist` reads. Both through
  the relations, by D1-b.
- `directInverseLaws`: every execution of its wired cut against #559's `undistArrow`, either way
  round, is `≃_c` to the identity star. The executions are supplied. That they exist with no
  `HMGU` is `CaseTyped.Naturals.DirectWitnesses.directCuts`: #558's actual cuts, by #538's unifier
  and #536's constructor, are in the naturals' scope, which a base module may not import.

**What `directClass` is, and is not.** Only an equality of `≃_c`-classes, and `≃_c` with each actual
construction, which D1-b gives through the relations. In the review's words: "showing its relation
equals the canonical class is not by itself a proof of HMGU-free execution of the canonical
construction". The canonical construction's own existence still takes `HMGU` (#559's
`canonicalArrow`, clause 1), and the class `dist` reads the owner's `arrowQuotientExecutionsAt S`,
which `HMGU` gives.

**Which existence each statement is about, and `HMGU`.** None takes `HMGU`, and none states an
existence: `directArrow` is about one given constellation; `directClass` about every supplied actual
construction and every proof of `dist`'s statements; `directInverseLaws` about every supplied
execution.

**Which category and which equality.** `≃_c` of representatives at the location of `⊢ A^⊥, B`
(`EquivC`); equalities of classes in the owner's hom-types (`ArrowQuotientHom`); equalities of
relations between closed terms (`arrowQuotientRel`). No category is bundled here.

**Source contract.**
- The review of #559 (6178183346), item 6, quoted above.
- #559's statements (`CaseTyped.ArrowQuotientDistributive`): `distRel` (l. 151), `dist` (l. 187),
  `undistStar` (l. 208), `undistArrow` (l. 217), `UndistAt` (l. 224), `inverseArrow` (l. 298),
  `inverseLaws` (l. 332); and its proofs (`CaseTyped.ArrowQuotientDistributiveProofs`):
  `arrowRel_undistArrow` (l. 334), `caseArrow_undistArrow` (l. 406),
  `distributionExecution_caseArrow` (l. 581), `rel_dist` (l. 664), `undist_comp_of_rel` (l. 754),
  `comp_undist_of_rel` (l. 780).
- The owner (`CaseTyped.ArrowQuotient`): `arrowQuotientExecutionsAt` (l. 289),
  `arrowQuotientLemmaAAt` (l. 297), `arrowQuotientSeparationAt` (l. 341), `ArrowQuotientHom.rel`
  (l. 400); `CompositeExecution` (`CaseTyped.Targets`, l. 869); `EquivC` (`CaseTyped.Behaviours`,
  l. 105).

**What is not claimed.**
- *An execution of the canonical construction with no `HMGU`*, as quoted above, or that the owner's
  composition `ArrowQuotientHom.comp` exists with no `HMGU`.
- *The owner's `arrowQuotientExecutionsAt` with no `HMGU`*, at any signature, or a general
  first-order unifier.
- *A category beyond the owner's*: no new bundle, and #560's category on the classes at N is not
  used.
- *Anything about dependent or higher types*, identity types or univalence; and no closure of C3
  or B1.5.
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution`, the owner's
  hypotheses, #558's or #559's statements, or the statement of an existing theorem: every
  declaration here is new.

**Reading choices.**
- *The direct arrow is two `listStar` stars*, as #559's inverse is, indexed by the side `c`: the
  guard `inj_c(pair(x, y))` and the output `pair(x, inj_c y)`, the variables `x` and `y` of each
  star its own. It is not built with `cellSplit`, which is in the naturals' scope.
- *Its class is compared with `dist` through the relations*, which D1-b makes injective, so the
  equation holds at every proof of the statements that `dist` reads, the chosen pairing being a
  pairing of some representatives only.
- *The inverse laws quantify over every execution*, as #559's do, so that they hold whichever
  execution a composition chose.

**Choice.** No `Classical.choice` in `distStar`, `distArrow`, `DistAt`, `directDist` and the target
`directArrow`. `directClass` mentions #559's `DistributionExecution` and `dist`, and
`directInverseLaws` mentions `CompositeExecution`, which use it, as the owner's statements do.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`distStar` and `distArrow` (G1.comp, given S0.*); `DistAt` and `directDist` (G1.comp). Targets
(generated, lean proved, each by its `X_holds`): `directArrow` (G1.comp, given S0.*);
`directClass` (G1.comp, given S0.*, S1.syntax and S1.wire: the canonical arrow's pairings,
copairing and cuts enter); `directInverseLaws` (G1.comp, given S0.* and S1.wire: a cut enters).
No `L.hMGU`: no statement takes it.

**Imports.** `CaseTyped.ArrowQuotientDistributive`, for #559's statements (`distRel`, `dist`,
`undistArrow`, `DistributionExecution`), and through it the owner and #555's operations. No module
of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)

namespace DirectWitnesses

/-! ## The direct arrow, written out -/

/-- **The `c`-th star of the direct arrow** (support; ledger G1.comp, given S0.*): for `c = false`,
`[+(0)(inl(pair(x, y))), −(1)(pair(x, inl y))]`, the case `inl (a, b) ↦ (a, inl b)`; for `c = true`,
`[+(0)(inr(pair(x, y))), −(1)(pair(x, inr y))]`, the case `inr (a, c) ↦ (a, inr c)`. The mirror of
#559's `undistStar c`. The input at `(0, [])`, the output at `(1, [])`, at the arrows' placement,
with no pad. No choice. -/
def distStar (c : Bool) : RawStar signature :=
  listStar [LocalisedStellar.siteRay true (rootSite 0) (injTerm c (pairTerm X (.var 1))),
    LocalisedStellar.siteRay false (rootSite 1) (pairTerm X (injTerm c (.var 1)))]

/-- **The direct arrow `(A × B) + (A × C) → A × (B + C)`, written out** (support; ledger G1.comp,
given S0.*; the review of #559, 6178183346, item 6: "A direct two-star representative of
distribution"): the two stars of `distStar`,
`[inl(pair(x, y)) ↦ pair(x, inl y) | inr(pair(x, z)) ↦ pair(x, inr z)]`, a case split on the
summand. Its variables take their sorts star by star. Not built from the universal properties, and
no construction of #559's canonical arrow. No choice. -/
def distArrow : RawConstellation signature :=
  RawConstellation.ofList [distStar false, distStar true]

/-- **The direct arrow is a representative at every three sorts of `S`** (support, a statement's
shape; ledger G1.comp): `distArrow` is a case-defined arrow `(A × B) + (A × C) → A × (B + C)` at
the fixed typing. It holds over a signature with a closed value of each sort (`directArrow`). No
choice. -/
def DistAt (S : SortSignature) : Prop :=
  ∀ A B C : CaseSort S.Base,
    CaseArrow (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1
      distArrow

/-- **The direct arrow's class** (support; ledger G1.comp): that of `distArrow`, given that it is a
representative. No choice. -/
def directDist {S : SortSignature} (hu : DistAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientHom (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) :=
  ArrowQuotientHom.ofRep ⟨distArrow, hu A B C⟩

/-! ## The targets -/

/-- **The statement: the direct arrow, its parts apart** (target, proved in
`CaseTyped.DirectWitnessesProofs`: `DirectWitnesses.directArrow_holds`; ledger G1.comp, given S0.*;
the review of #559, 6178183346, item 6, "A direct two-star representative of distribution"), over
every sort signature with a closed value of each sort, at every three sorts `A`, `B` and `C`:
1. *typing and membership*: `distArrow` is R_c-shaped at `⊢ ((A × B) + (A × C))^⊥, A × (B + C)` and
   a member of it;
2. *determinacy*, apart: it is literally determinate;
3. *so it is a representative* (`DistAt S`): the class `directDist` exists;
4. *its relation* is #559's `distRel`: it relates `inl(pair(u, v))` to `pair(u, inl v)` and
   `inr(pair(u, w))` to `pair(u, inr w)`, for closed values, and nothing else; an equality of
   relations.

No sort oracle and no `HMGU`: no composite enters. -/
def directArrow : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (∀ A B C : CaseSort S.Base,
      RcShaped (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
          (arrowPlacement 0 1) distArrow ∧
        arrowSequent (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))) 0 1
          distArrow) ∧
    (∀ A B C : CaseSort S.Base,
      Determinate (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
        (.prod A (.sum B C))) 0 1) (arrowPlacement 0 1) distArrow) ∧
    DistAt S ∧
    ∀ (A B C : CaseSort S.Base) (x y : Term signature),
      arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) distArrow x y ↔
        ArrowQuotientDistributive.distRel S A B C x y

/-- **The statement: the direct arrow is in the canonical class** (target, proved in
`CaseTyped.DirectWitnessesProofs`: `DirectWitnesses.directClass_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #559, 6178183346, item 6), over every sort signature with a
sort oracle, a code of its sorts and a closed value of each sort:
1. *on representatives*: every actual construction `F` of #559's canonical arrow
   (`DistributionExecution`) is `≃_c` to `distArrow`, at every three sorts;
2. *on the classes*: at every proof of the statements that #559's `dist` reads, and every proof
   that `distArrow` is a representative, `dist = directDist`, an equality of classes.

Both only through the relations, by D1-b: the two relations are `distRel`. In the review's words,
"showing its relation equals the canonical class is not by itself a proof of HMGU-free execution
of the canonical construction": an actual construction exists with `HMGU` (#559's
`canonicalArrow`), and `dist` reads the owner's `arrowQuotientExecutionsAt S`, which `HMGU` gives.
No `HMGU` here: the constructions are supplied, and the statements `dist` reads are hypotheses. -/
def directClass : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    (∀ (A B C : CaseSort S.Base) (F : RawConstellation signature),
      ArrowQuotientDistributive.DistributionExecution F →
        EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
          (.prod A (.sum B C))) 0 1) F distArrow) ∧
    ∀ (hu : DistAt S) (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
      (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base),
      ArrowQuotientDistributive.dist hj hk hkc hπ hpc hpk hex hA hc A B C = directDist hu A B C

/-- **The statement: the inverse laws of the direct arrow, through every actual cut** (target,
proved in `CaseTyped.DirectWitnessesProofs`: `DirectWitnesses.directInverseLaws_holds`; ledger
G1.comp, given S0.* and S1.wire; the review of #559, 6178183346, item 6, "a focused HMGU-free
experiment"), over every sort signature with a sort oracle, a code of its sorts and a closed value
of each sort, at every three sorts:
1. every execution `E` of the wired cut of `distArrow` against #559's `undistArrow` is `≃_c` to
   the identity star at `⊢ ((A × B) + (A × C))^⊥, (A × B) + (A × C)`;
2. every execution of the cut of `undistArrow` against `distArrow` is `≃_c` to it at
   `⊢ (A × (B + C))^⊥, A × (B + C)`.

No `HMGU`: the executions are supplied, and Lemma A at the fixed typing, which takes no `HMGU`,
gives their relations. That they exist, with no `HMGU`, is
`CaseTyped.Naturals.DirectWitnesses.directCuts`. -/
def directInverseLaws : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) → ∀ (A B C : CaseSort S.Base) (E : RawConstellation signature),
    (CompositeExecution 1 distArrow ArrowQuotientDistributive.undistArrow E →
        EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
          (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow) ∧
      (CompositeExecution 1 ArrowQuotientDistributive.undistArrow distArrow E →
        EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C)) (.prod A (.sum B C))) 0 1)
          E Fixtures.idArrow)

end DirectWitnesses

end TranscendentalSyntax.MLL.CaseTyped
