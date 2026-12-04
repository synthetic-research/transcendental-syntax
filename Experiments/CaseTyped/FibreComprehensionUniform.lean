import Experiments.CaseTyped.FibreComprehension

/-!
# R_c⁺: TS's family with its pullbacks along every arrow of `M_c^gen`, and stable comprehension

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, what #562's
porter left (its "Not in this PR"): TS's Theorem 3 uniformly in `σ`, the pullback of TS's family
`p = [const_a, const_b] : (1 + 1) + 1 → 1 + 1` along every arrow `σ : Δ → 1 + 1` of `M_c^gen`,
with one rule for the apex, the legs and the decoder; and TS's Theorem 4, stable comprehension, as
far as its statements need. #562 (`CaseTyped.FibreComprehension`) gave the four arrows, the
criterion `pullbackByDecoder_of_values` and the pieces; here the apex and the decoder are uniform,
and #562's four pullbacks are instances. Statement first: this module holds the definitions and
every target as a `def … : Prop`, **with no proof but those a definition needs**. Theorem 3's six
statements were committed before any proof, and Theorem 4's two after Theorem 3's proofs and
before their own; the eight targets are now proved, each in full, in
`CaseTyped.FibreComprehensionUniformProofs`.

**Where.** `M_c^gen`: the owner's category (`CaseTyped.ArrowQuotient`) at `genSignature`, whose
sorts are the generated types `1`, `+` and `×` and whose arrows are the `≃_c`-classes of the
case-defined arrows at the fixed typing; at every proof of its hypotheses
(`arrowQuotientCategoryOf hι hex hA hc hl`), or `caseArrowCategory hMGU`, where `HMGU` gives the
existence of composites and of pairings, and nothing else. Every generated type has finitely many
closed values, listed by `genValues`, and that is what the uniform rule reads.

**What it defines.**
- *Sums of lists of sorts* (`sumSorts`, `injAt`): `A₀ + (A₁ + (… + Aₙ))`, right-nested, the last
  summand alone, and the injection of a term into the summand at a position.
- *TS's fibres* (`fibreSort`, `basePoint`, `fibreInj`): over `a = inl ⋆` the fibre `A(a) = 1 + 1`,
  over `b = inr ⋆` the fibre `A(b) = 1`, a point read as a boolean, and the fibre's injection into
  `E = A(a) + A(b)`.
- *A presentation of `σ`* (`Presents`): `c : Term → Bool` with `σ δ = a` when `c δ` and `σ δ = b`
  otherwise, at every closed value `δ` of `Δ`; equivalently (`presentations`), `σ` is the class of
  its full ground split `[δ ↦ basePoint (c δ)]`, TS's supplied normal form (VTs §2, item 7).
- *TS's rule on the full ground split* (`pieceSorts`, `uniformApex`, `PieceInstance`, `fstRel`,
  `sndRel`, `decoderRel`): the joint split of `σ`'s full ground split and `p`'s two stars has one
  solvable star per closed value `δ` of `Δ`, its piece `pair(δ, inl y)` with `y : 1 + 1` when
  `σ δ = a`, and `pair(δ, inr y)` with `y : 1` when `σ δ = b`. The apex is the sum over the pieces,
  in `genValues Δ`'s order, of their variables' sorts: `P_σ = Σ_δ A(σ δ)`, built by `+`. The legs
  are read off the pieces: the `k`-th summand's `y` goes to `ι_{σ δ}(y)` in `E` and to `δ` in `Δ`;
  the decoder sends `pair(δ, ι_{σ δ}(y))` back to the `k`-th summand's `y`, and every other closed
  value to the closed value `genValue P_σ`.
- *The comparison map of an admitted family along `τ`* (`reindexMap`), in any category given as
  data: for `σ ∘ τ = σ'`, the mediator `P_{σ'} → P_σ` of the cone `(fst σ', τ ∘ snd σ')` through
  the chosen pullback along `σ`, a natural model's `q(τ, σ)`.

**What it states.** Each is a target, proved as `X_holds`.
- `presentations`: every class `σ : Δ → 1 + 1` has a presentation; for every `c` the full ground
  split is a case-defined arrow, and `c` presents `σ` exactly when `σ` has its relation; two
  presentations of `σ` give the same apex and the same three relations. So the rule depends on
  `σ` only.
- `uniformPullback` (TS's Theorem 3, uniformly in `σ`): for every generated type `Δ`, every class
  `σ : Δ → 1 + 1` and every presentation `c` of it, classes with the relations `fstRel`, `sndRel`
  and `decoderRel` exist; they satisfy TS's key lemma on values (#562's `ApexValues`), are a
  pullback by the decoder (#562's `PullbackByDecoder`), and are a pullback cone in the owner's
  category, relative to every object.
- `uniformPieces`: the apex's closed values, through the legs, are the instances of the pieces of
  the executed cut `D ∘ (σ × p)`: for every representative of the joint split (one exists), every
  execution of its cut against #562's recogniser `D` relates `pair(δ, e)` to `⋆` exactly when some
  closed value of the apex goes to `e` and to `δ`; with `HMGU`, an execution exists.
- `uniformAdmitted`, `uniformAdmittedHMGU`: so `p` is admitted in #562's sense (`Admitted`), with
  the uniform apexes as its chosen ones, and carrable, in the owner's category at every proof of
  its hypotheses and in `caseArrowCategory hMGU`. This is pullbacks of one family along every arrow
  into its base, not all pullbacks of the category: in the same category `ι₁ : 1 → 1 + 1` is not
  carrable (#562's `d1Test`).
- `instancesAgree`: #562's four pullbacks are instances. Along the identity of `1 + 1` and along
  the points `a` and `b`, the uniform apex is #562's, literally (`E`, `1 + 1` and `1`), and the
  uniform legs have #562's legs' relations, so by D1-b they are #562's classes. Along `p` itself
  the uniform apex is `(1 + 1) + ((1 + 1) + 1)`, not #562's `(1 + 1) × (1 + 1) + 1 × 1`: an
  isomorphism of the apexes commutes with the legs.
- `stableComprehension` (TS's Theorem 4, "Representability is natural in Δ. Stability holds by
  pasting"), in any category given as data, for every admitted family: the comparison maps make
  both squares commute; stability by pasting, `(q, snd σ')` is a pullback of the display map
  `snd σ` along `τ`, so reindexing along `σ ∘ τ` is reindexing along `σ` and then along `τ`; and
  naturality, `q` along the identity is the identity and `q` along `τ ∘ τ'` is the composite.
- `naturalModel` (TS's Theorem 4, the rest): in the owner's category at `genSignature`, with the
  types over `Δ` the classes `Δ → 1 + 1` and the terms the classes `Δ → E`, `1` is terminal; the
  closed types are `a` and `b`, with apexes `1 + 1` and `1`; reindexing is strict on
  `≃_c`-classes, for types and terms; `p` is admitted with the uniform apexes; and reindexing is
  on the nose on presentations: `c ∘ t` presents `σ ∘ τ`, whose chosen apex is its uniform one.

**Which category and which equality.** The owner's category at `genSignature`, at every proof of
its hypotheses, or `caseArrowCategory hMGU`; `LocalisedStellar.CategoryData`'s `Cone`,
`IsPullback`, `Carrable` and `IsIso`, relative to every object, whose equations are of classes;
equalities of classes (`ArrowQuotientHom`); equalities of relations between closed terms
(`ArrowQuotientHom.rel`, `arrowQuotientRel`, and the rule's relations, as predicates); and
equalities of sorts (the apexes, `CaseSort genSignature.Base`).

**Which hypothesis each statement takes.** The statements that the operations read, at every
proof: Result S (`hs`), the identity's membership (`hι`), the existence of composites (`hex`),
Lemma A (`hA`), congruence (`hc`), the classes' laws (`hl`), the existence of pairings on the
classes (`hpc`, `hpk`), and, for #562's legs, its injections, copairings and projections. At
`genSignature` every one holds outright except `hex` and `hpc`, which `HMGU` gives. `HMGU` is a
hypothesis of `uniformAdmittedHMGU` and of `uniformPieces`' existence clause only. #558's
class-level existence is not substituted for `hex` or `hpc`.

**Source contract.**
- #562's porter, its report's "What is left" (the brief's notes, d1t-report-left.md): "Uniformity
  in σ (Theorem 3 for every σ) … The criterion and `pieces` are already uniform; what is missing
  is a uniform apex and decoder. Two routes in M_c^gen: ground splits for lifted generated sorts, or
  TS's pieces under the full ground split".
- TS's record (7229504670), §1, Theorem 3: "For exhaustive σ and q, the pieces are the guards of
  the executed cut D∘(σ×q)"; "P is the sum, over the pieces, of the products of each piece's
  variable sorts. The legs are read off the pieces as case-defined arrows"; "The mediator is the
  executed r°∘⟨τ, u⟩"; "The key lemma … σ̄(d) = q̄(x) iff pair(d, x) is an instance of a piece";
  "Along a full split, P is literally Σ over Δ's constants of A(σ(d)), built by +"; "Along id_B, P
  is E itself, with legs p and η_E"; and Theorem 4: "A natural model on M_c^gen, with 1 terminal.
  The closed types are a and b, with 1.A[a] = 1+1 and 1.A[b] = 1. Representability is natural in
  Δ. Stability holds by pasting. Reindexing is strict on ≃_c-classes, and on the nose on canonical
  presentations".
- VTs's record (7230621504), §1, Theorem 4: "Representability natural in Δ, stability, and strict
  reindexing, with every naturality square checked. On canonical presentations this is a split
  comprehension structure"; §2, item 6, on TS's check of strict reindexing.
- VTs's record (7230621504), §1, Theorem 3, and §2, item 7: "P_σ is one deterministic rule on
  presentations. Only the pieces come from execution. The order, the region types, the nesting,
  the legs and r° come from a written-down rule"; "The canonical order is load-bearing"; "P_σ
  depends on σ's presentation. const a gives (1+1)×(1+1) from one rule, and (1+1)+(1+1) from its
  full split. So Theorem 4 uses the full ground split as a supplied normal form"; item 9, the
  supplied list: "D = [pair(z, z) ↦ ⋆], the joint split σ×q, the wiring K, and determinacy".
- The review of #559 (6178183346), items 4 and 6, as #562 reads them, and its wording "constant
  families already give a possible restricted regime"; the review of #555 (6176968952): "not an
  indiscriminate proliferation of categorical wrappers".
- #562's definitions, reused as they stand (Experiments/CaseTyped/FibreComprehension.lean):
  `Admitted` (l. 196), `twoSort`, `totalSort` and `kernelSort` (ll. 229–241), `DisplayAt` and
  `display` (ll. 260–266), `ApexValues` (l. 283), `PullbackByDecoder` (l. 302), `kernelLeft` and
  `kernelRight` (ll. 359–378), `recogniser` (l. 415), `JointRel` (l. 420); the generated types'
  values (Experiments/CaseTyped/PointBiorthogonals.lean, `genValues`, l. 172; CoPoints.lean,
  `genValue`, l. 182) and #495's ground split (Realisation.lean, `groundSplit`, l. 164).
- Dybjer, *Internal Type Theory*, §2.1, and Cockett–Lack (2001), as the review of #559 cites them:
  calibration and extension targets, not imported theorems.

**What is not claimed.**
- *No category with families, natural model or dependent type theory* in general: the pullbacks
  of one family, `p`, along every arrow into its base, in one category, `M_c^gen`, and the
  comparison maps of one admitted family's chosen pullbacks. The natural model is TS's, for the
  types `Δ → 1 + 1` and the terms `Δ → E` of `M_c^gen`, as far as Theorem 4 states it: no
  presheaf, functor or universe is added, and no type former. Not all pullbacks: the category has
  no pullback of `ι₁` along `ι₂` (#562's `d1Test`).
- *The empty-fibre obstruction stays.* `p`'s fibres are inhabited (#562's `displayFibres`), and
  nothing here covers a family with an empty fibre, which #562's `admittedFibres` excludes:
  constant families already give a possible restricted regime, and `p` is a nonconstant one.
- *Nothing over an infinite base sort such as N*: the rule reads `genValues`, the finite list of a
  generated type's closed values. Over N it would need pieces on infinite sorts, which is open.
- *That the apex comes from an execution*: the pieces' instances do (`uniformPieces`); the apex's
  order, nesting and summands, the legs and the decoder are TS's written-down rule applied to the
  full ground split, a supplied normal form (VTs §2, item 7). Not that the occurrences of an
  execution are the summands, which needs the joint split written out as syntax.
- *That composites or pairings exist with no `HMGU`*; nothing about HoTT, identity types or
  univalence; no closure of C3 or B1.5; no new regime.

**Reading choices.**
- *Route*: TS's pieces under `σ`'s full ground split, with `p`'s two stars kept, so that the apex
  is TS's `Σ_δ A(σ δ)`; the legs and the decoder are realised by ground splits, the fullness of
  `M_c^gen` (`exists_caseArrow_of_valueFunction`), and specified by their relations, which
  determine their classes by D1-b. The other route, ground splits for the generated sorts lifted
  to a signature, is not taken.
- *A presentation is a boolean map on terms*: `σ`'s full ground split, read through its outputs,
  which are `a` or `b`. The library's terms have no decidable equality, so the rule takes the
  presentation rather than computing it from `σ`; `presentations` shows that it exists and that the
  rule does not depend on it.
- *The canonical order* is `genValues Δ`'s, and the sum is right-nested with the last summand
  alone, so that a one-value `Δ` gives the fibre itself (`1 + 1` along `a`, `1` along `b`).
- *The decoder is total*: off the pullback set it goes to `genValue P_σ`, a closed value of the
  apex, which no mediator reaches. On cones it is TS's `r°`.
- *Agreement with #562*: literal where the apexes are equal sorts, stated as equalities of the
  legs' relations (so of classes, by D1-b, once the sorts are identified); by an isomorphism over
  the legs at the kernel pair, whose apexes differ.
- *Theorem 4's comparison maps* are indexed by a triangle `σ ∘ τ = σ'`, not by `σ` and `τ` alone,
  so that the identity and composition laws are equations of arrows with no transport along
  `σ ∘ 1 = σ`. They are any chosen mediators: in the owner's category every mediator is TS's
  `r°∘⟨τ, u⟩` (#562's `PullbackByDecoder`), mediators being unique.
- *Natural model*: TS's types over `Δ` are the classes `Δ → 1 + 1` and its terms the classes
  `Δ → E`, with reindexing by composition, as in Awodey's natural models; "representability natural
  in Δ" is read as the comparison maps' naturality, "on the nose on canonical presentations" as the
  chosen apex of `σ ∘ τ` being the uniform apex of the composed presentation `c ∘ t`.

**Choice.** By the axiom probe, no `Classical.choice` in `sumSorts`, `injAt`, `fibreSort`,
`basePoint`, `fibreInj`, `pieceSorts`, `uniformApex`, `PieceInstance`, `fstRel`, `sndRel`,
`decoderRel`, `Presents` and the target `presentations`; the other five targets mention the
owner's composition, #555's pairing, `Admitted` over the owner's category or `CompositeExecution`,
which choose by `Classical.choose`. `reindexMap` chooses its mediator by `Classical.choose`, and
`stableComprehension` and `naturalModel` mention it or the owner's composition.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`sumSorts`, `injAt`, `fibreSort`, `basePoint`, `fibreInj`, `pieceSorts`, `uniformApex`,
`PieceInstance`, `fstRel`, `sndRel`, `decoderRel`, `Presents` and `reindexMap` (G1.comp). Targets
(generated, lean target until their proofs): `presentations` (G1.cmor, given S0.* and S1.syntax);
`uniformPullback`, `instancesAgree` and `naturalModel` (G1.comp, given S0.*, S1.syntax and
S1.wire); `uniformPieces` and `uniformAdmittedHMGU` (G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU); `uniformAdmitted` (G1.comp, given S0.*, S1.syntax and S1.wire); `stableComprehension`
(G1.comp).

**Imports.** `CaseTyped.FibreComprehension`, #562's specification, for `Admitted`, TS's sorts, the
display map, `ApexValues`, `PullbackByDecoder`, the kernel pair's legs, the recogniser and
`JointRel`; through it the owner (`CaseTyped.ArrowQuotient`, `CaseTyped.ArrowQuotientProofs`),
#555's operations (`CaseTyped.ArrowQuotientUniversal`), the generated types' category and values
(`CaseTyped.ArrowCategory`: `caseArrowCategory`; `CaseTyped.PointBiorthogonals`: `genValues`;
`CaseTyped.CoPoints`: `genValue`) and #495's ground split (`CaseTyped.Realisation`). No module of
an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (ToUnitAt InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)
open FibreComprehension

namespace FibreComprehensionUniform

/-! ## Sums of lists of sorts -/

/-- **The sum of a list of sorts, right-nested** (support; ledger G1.comp): `[A₀, A₁, …, Aₙ]` goes
to `A₀ + (A₁ + (… + Aₙ))`, the last summand alone, so `[A]` goes to `A`; the empty list, which no
apex here has, to `1`. Over any sort signature. No choice. -/
def sumSorts {S : SortSignature} : List (CaseSort S.Base) → CaseSort S.Base
  | [] => .one
  | [A] => A
  | A :: B :: L => .sum A (sumSorts (B :: L))

/-- **The injection into the summand at position `k` of `sumSorts L`** (support; ledger G1.comp):
`inl` at the first of two or more summands, `inr` past it, and nothing at the last. It reads `L`'s
length only. No choice. -/
def injAt {S : SortSignature} : List (CaseSort S.Base) → Nat → Term signature → Term signature
  | [], _, y => y
  | [_], _, y => y
  | _ :: _ :: _, 0, y => inlTerm y
  | _ :: B :: L, k + 1, y => inrTerm (injAt (B :: L) k y)

/-! ## TS's fibres, points and presentations -/

/-- **TS's fibre over a point of `1 + 1`, the point read as a boolean** (support; ledger G1.comp;
TS record 7229504670, §1, "A(a) = 1+1 and A(b) = 1"): `1 + 1` over `a`, `true`, and `1` over `b`,
`false`. No choice. -/
def fibreSort (S : SortSignature) (isA : Bool) : CaseSort S.Base :=
  cond isA (twoSort S) .one

/-- **The point of `1 + 1` read off a boolean** (support; ledger G1.comp): `a = inl ⋆` for `true`,
`b = inr ⋆` for `false`. No choice. -/
def basePoint (isA : Bool) : Term signature :=
  cond isA (inlTerm unitTerm) (inrTerm unitTerm)

/-- **The fibre's injection into `E = A(a) + A(b)`** (support; ledger G1.comp; TS record
7229504670, §1, "E = A(a) + A(b) = (1+1)+1, built by +"): `inl` over `a`, `inr` over `b`. No
choice. -/
def fibreInj (isA : Bool) (y : Term signature) : Term signature :=
  cond isA (inlTerm y) (inrTerm y)

/-- **`c` presents the class `σ : Δ → 1 + 1`** (support; ledger G1.comp; VTs record 7230621504,
§2, item 7, "Theorem 4 uses the full ground split as a supplied normal form"): at every closed
value `δ` of `Δ`, `σ` relates `δ` to the point `basePoint (c δ)`. So `σ` is the class of its full
ground split `[δ ↦ basePoint (c δ)]` (`presentations`). Where Result S holds. No choice. -/
def Presents (hs : arrowQuotientSeparationAt genSignature) {Δ : CaseSort genSignature.Base}
    (σ : ArrowQuotientHom Δ (twoSort genSignature)) (c : Term signature → Bool) : Prop :=
  ∀ δ, IsValue genSignature Δ δ → ArrowQuotientHom.rel hs σ δ (basePoint (c δ))

/-! ## TS's rule on the full ground split: the apex, the legs and the decoder -/

section Rule

variable (Δ : CaseSort genSignature.Base) (c : Term signature → Bool)

/-- **The pieces' sorts, in the canonical order** (support; ledger G1.comp; TS record 7229504670,
§1, "P is the sum, over the pieces, of the products of each piece's variable sorts"; VTs record
7230621504, §2, item 7, "The canonical order is load-bearing"): one piece for each closed value
`δ` of `Δ`, in `genValues Δ`'s order, with one variable, of the sort `A(σ δ)`. No choice. -/
def pieceSorts : List (CaseSort genSignature.Base) :=
  (genValues Δ).map fun δ => fibreSort genSignature (c δ)

/-- **TS's apex `P_σ = Σ_δ A(σ δ)`, built by `+`** (support; ledger G1.comp; TS record 7229504670,
§1, "Along a full split, P is literally Σ over Δ's constants of A(σ(d)), built by +"): the sum of
the pieces' sorts. A generated type. No choice. -/
def uniformApex : CaseSort genSignature.Base :=
  sumSorts (pieceSorts Δ c)

/-- **An instance of the `k`-th piece** (support; ledger G1.comp; TS record 7229504670, §1, "an
instance of a piece"): `δ` is the `k`-th closed value of `Δ`, and `y` a closed value of its fibre
`A(c δ)`. The instance is `pair(δ, inl y)` or `pair(δ, inr y)`, and the apex's value `injAt k y`.
No choice. -/
def PieceInstance (k : Nat) (δ y : Term signature) : Prop :=
  (genValues Δ)[k]? = some δ ∧ IsValue genSignature (fibreSort genSignature (c δ)) y

/-- **The relation of the leg `P_σ → E`, read off the pieces** (support; ledger G1.comp; TS record
7229504670, §1, "The legs are read off the pieces as case-defined arrows"): the `k`-th summand's
`y` goes to `ι_{σ δ}(y)`, the second component of the piece's instance. No choice. -/
def fstRel (x e : Term signature) : Prop :=
  ∃ k δ y, PieceInstance Δ c k δ y ∧ x = injAt (pieceSorts Δ c) k y ∧ e = fibreInj (c δ) y

/-- **The relation of the leg `P_σ → Δ`, read off the pieces** (support; ledger G1.comp): the
`k`-th summand's `y` goes to `δ`, the first component of the piece's instance: the display map of
the reindexed family. No choice. -/
def sndRel (x δ' : Term signature) : Prop :=
  ∃ k δ y, PieceInstance Δ c k δ y ∧ x = injAt (pieceSorts Δ c) k y ∧ δ' = δ

/-- **The relation of the decoder `Δ × E → P_σ`, TS's `r°` made total** (support; ledger G1.comp;
TS record 7229504670, §1, "The mediator is the executed r°∘⟨τ, u⟩"): the instance
`pair(δ, ι_{σ δ}(y))` of the `k`-th piece goes to the `k`-th summand's `y`, and every other closed
value of `Δ × E`, off the pullback set, to `genValue P_σ`. No choice. -/
def decoderRel (z x : Term signature) : Prop :=
  (∃ k δ y, PieceInstance Δ c k δ y ∧ z = pairTerm δ (fibreInj (c δ) y) ∧
      x = injAt (pieceSorts Δ c) k y) ∨
    (IsValue genSignature (.prod Δ (totalSort genSignature)) z ∧
      (∀ k δ y, PieceInstance Δ c k δ y → z ≠ pairTerm δ (fibreInj (c δ) y)) ∧
      x = genValue (uniformApex Δ c))

end Rule

/-! ## The targets: TS's Theorem 3, uniformly in `σ` -/

/-- **The statement: presentations exist, are full ground splits, and the rule depends on `σ`
only** (target, proved in `CaseTyped.FibreComprehensionUniformProofs`: `presentations_holds`;
ledger G1.cmor, given S0.* and S1.syntax; VTs record 7230621504, §2, item 7), in `M_c^gen`, where
Result S holds, for every generated type `Δ` and every class `σ : Δ → 1 + 1`:
1. *existence*: some `c` presents `σ`;
2. *the full ground split*: for every `c`, `[δ ↦ basePoint (c δ)]` over `genValues Δ` is a
   case-defined arrow `Δ → 1 + 1`, and `c` presents `σ` exactly when `σ` has its relation, so is
   its class (D1-b);
3. *independence*: two presentations of `σ` give the same apex, an equality of sorts, and the same
   relations of the legs and of the decoder, equalities of predicates.
No `HMGU`. -/
def presentations : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (Δ : CaseSort genSignature.Base)
    (σ : ArrowQuotientHom Δ (twoSort genSignature)),
    (∃ c, Presents hs σ c) ∧
    (∀ c : Term signature → Bool,
      CaseArrow (arrowQuotientTyping Δ (twoSort genSignature)) 0 1
          (groundSplit (genValues Δ) fun δ => basePoint (c δ)) ∧
        (Presents hs σ c ↔ ∀ x y, ArrowQuotientHom.rel hs σ x y ↔
          arrowQuotientRel Δ (twoSort genSignature)
            (groundSplit (genValues Δ) fun δ => basePoint (c δ)) x y)) ∧
    ∀ c c', Presents hs σ c → Presents hs σ c' →
      uniformApex Δ c = uniformApex Δ c' ∧ fstRel Δ c = fstRel Δ c' ∧
        sndRel Δ c = sndRel Δ c' ∧ decoderRel Δ c = decoderRel Δ c'

/-- **The statement: TS's Theorem 3, uniformly in `σ`** (target, proved in
`CaseTyped.FibreComprehensionUniformProofs`: `uniformPullback_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; TS record 7229504670, §1, Theorem 3, "Generated pullbacks, uniformly in σ";
VTs record 7230621504, §1, Theorem 3), in `M_c^gen`, at every proof of the statements that the
operations read: for every generated type `Δ`, every class `σ : Δ → 1 + 1` and every presentation
`c` of it, classes `f₁ : P_σ → E`, `f₂ : P_σ → Δ` and `r : Δ × E → P_σ` exist, with `P_σ` the
uniform apex, such that
1. *their relations are the rule's*: `fstRel`, `sndRel` and `decoderRel`, which determine the
   classes (D1-b);
2. *TS's key lemma on values* holds (#562's `ApexValues`);
3. *they are a pullback by the decoder* (#562's `PullbackByDecoder`): the square commutes, the
   mediator of a cone `(u, v)` is `r ∘ ⟨v, u⟩`, and mediators are unique;
4. *they are a pullback cone* in the owner's category, relative to every object.
Equalities of relations, and of classes. No `HMGU`: the existence of composites and of pairings on
the classes are hypotheses. -/
def uniformPullback : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hpc : PairingClassesAt genSignature) (hpk : PairingClosureAt genSignature)
    (hp : DisplayAt genSignature) (Δ : CaseSort genSignature.Base)
    (σ : ArrowQuotientHom Δ (twoSort genSignature)) (c : Term signature → Bool),
    Presents hs σ c →
    ∃ (f₁ : ArrowQuotientHom (uniformApex Δ c) (totalSort genSignature))
      (f₂ : ArrowQuotientHom (uniformApex Δ c) Δ)
      (r : ArrowQuotientHom (.prod Δ (totalSort genSignature)) (uniformApex Δ c)),
      (∀ x e, ArrowQuotientHom.rel hs f₁ x e ↔ fstRel Δ c x e) ∧
      (∀ x δ, ArrowQuotientHom.rel hs f₂ x δ ↔ sndRel Δ c x δ) ∧
      (∀ z x, ArrowQuotientHom.rel hs r z x ↔ decoderRel Δ c z x) ∧
      ApexValues hs (display hp) σ f₁ f₂ ∧
      PullbackByDecoder hex hA hc hpc hpk (display hp) σ f₁ f₂ r ∧
      ∃ cn : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) σ (uniformApex Δ c),
        cn.fst = f₁ ∧ cn.snd = f₂ ∧
          (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) cn

/-- **The statement: the apex's points are the instances of the pieces of `D ∘ (σ × p)`** (target,
proved in `CaseTyped.FibreComprehensionUniformProofs`: `uniformPieces_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; TS record 7229504670, §1, "the pieces
are the guards of the executed cut D∘(σ×q)"; VTs record 7230621504, §2, item 7, "Only the pieces
come from execution"), in `M_c^gen`, where Result S holds, for every class `σ : Δ → 1 + 1` and
every presentation `c` of it:
1. *a joint split exists*: some representative `Δ × E → (1 + 1) × (1 + 1)` has the relation
   `JointRel` of `σ × p`;
2. for every representative `J` with that relation,
   - *existence*, with principal unifiers: the cut of `J` against #562's recogniser `D` has an
     execution;
   - *every execution* relates `pair(δ, e)` to `⋆` exactly when some closed value of the apex goes
     through the legs to `e` and to `δ`: the instances of the pieces are the apex's points.
Equalities of relations between closed terms. `HMGU` is a hypothesis of existence only. -/
def uniformPieces : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (hp : DisplayAt genSignature)
    (Δ : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
    (c : Term signature → Bool), Presents hs σ c →
    (∃ J : ArrowQuotientRep (.prod Δ (totalSort genSignature))
        (.prod (twoSort genSignature) (twoSort genSignature)),
      ∀ y z, arrowQuotientRel (.prod Δ (totalSort genSignature))
          (.prod (twoSort genSignature) (twoSort genSignature)) J.1 y z ↔
        FibreComprehension.JointRel hs σ (display hp) y z) ∧
    ∀ J : ArrowQuotientRep (.prod Δ (totalSort genSignature))
        (.prod (twoSort genSignature) (twoSort genSignature)),
      (∀ y z, arrowQuotientRel (.prod Δ (totalSort genSignature))
          (.prod (twoSort genSignature) (twoSort genSignature)) J.1 y z ↔
        FibreComprehension.JointRel hs σ (display hp) y z) →
      (HMGU → ∃ E, CompositeExecution 1 J.1 recogniser E) ∧
      ∀ E, CompositeExecution 1 J.1 recogniser E → ∀ δ e,
        (∃ x, fstRel Δ c x e ∧ sndRel Δ c x δ) ↔
          arrowQuotientRel (.prod Δ (totalSort genSignature)) .one E (pairTerm δ e) unitTerm

/-- **The statement: `p` is admitted, with the uniform apexes, and carrable; `ι₁` is not
carrable** (target, proved in `CaseTyped.FibreComprehensionUniformProofs`:
`uniformAdmitted_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the brief's item 1,
"So `p` is admitted in #562's sense. It is not all pullbacks of the category"), in the owner's
category at `genSignature`, at every proof of its hypotheses:
1. *an admitted family structure on `p`* (#562's `Admitted`: a chosen pullback along every arrow
   into `1 + 1`, with its universal property relative to every object), whose apex along each `σ`
   is the uniform apex of each presentation of `σ`;
2. *so `p` is carrable*;
3. *not all pullbacks*: `ι₁ : 1 → 1 + 1` is not carrable in the same category (#562's `d1Test`).
Equalities of sorts. No `HMGU`. -/
def uniformAdmitted : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (_ : PairingClassesAt genSignature) (_ : PairingClosureAt genSignature)
    (hj : InjectionsAt genSignature) (hp : DisplayAt genSignature),
    (∃ h : Admitted (arrowQuotientCategoryOf hι hex hA hc hl) (display hp),
      ∀ (Δ : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
        (c : Term signature → Bool), Presents hs σ c → h.apex σ = uniformApex Δ c) ∧
    (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) (display hp) ∧
    ¬ (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True)
      (ArrowQuotientUniversal.inl hj .one .one)

/-- **The statement: the same in `caseArrowCategory hMGU`** (target, proved in
`CaseTyped.FibreComprehensionUniformProofs`: `uniformAdmittedHMGU_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU), `M_c^gen` with principal unifiers: an admitted family
structure on `p` with the uniform apexes, `p` carrable, and `ι₁ : 1 → 1 + 1` not carrable. `HMGU`
gives the existence of composites and of pairings, and nothing else. -/
def uniformAdmittedHMGU : Prop :=
  ∀ (hMGU : HMGU) (hs : arrowQuotientSeparationAt genSignature) (hj : InjectionsAt genSignature)
    (hp : DisplayAt genSignature),
    (∃ h : Admitted (caseArrowCategory hMGU) (display hp),
      ∀ (Δ : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
        (c : Term signature → Bool), Presents hs σ c → h.apex σ = uniformApex Δ c) ∧
    (caseArrowCategory hMGU).Carrable (fun _ => True) (display hp) ∧
    ¬ (caseArrowCategory hMGU).Carrable (fun _ => True) (ArrowQuotientUniversal.inl hj .one .one)

/-- **The statement: #562's four pullbacks are instances of the uniform rule** (target, proved in
`CaseTyped.FibreComprehensionUniformProofs`: `instancesAgree_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the brief's item 1, "Check that they agree with the
uniform ones, by an isomorphism of apexes over the legs if not literally"; TS record 7229504670,
§1, "Along id_B, P is E itself, with legs p and η_E"), in `M_c^gen`, at every proof of the
statements that the operations read, for every `c`:
1. *along the identity of `1 + 1`*, if `c` presents it: the uniform apex is `E`, an equality of
   sorts, and the legs' relations are those of `1_E` and of `p`, #562's legs;
2. *along the point `a`*, if `c` presents it: the apex is `1 + 1`, and the legs' relations are
   those of `ι₁` and of `1 + 1 → 1`;
3. *along the point `b`*, if `c` presents it: the apex is `1`, and the legs' relations are those of
   `ι₂` and of `1 → 1`;
4. *along `p` itself*, if `c` presents it: for classes with the rule's relations, an isomorphism
   `φ` from #562's apex `(1 + 1) × (1 + 1) + 1 × 1` to the uniform apex commutes with the legs,
   `f₁ ∘ φ = kernelRight` and `f₂ ∘ φ = kernelLeft`, equalities of classes.
No `HMGU`. -/
def instancesAgree : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hT : ToUnitAt genSignature) (hj : InjectionsAt genSignature)
    (hk : CopairingsAt genSignature) (hkc : CopairCongrAt genSignature)
    (hπ : ProjectionsAt genSignature) (_ : PairingClassesAt genSignature)
    (_ : PairingClosureAt genSignature) (hp : DisplayAt genSignature)
    (ha : ConstAt genSignature .one (twoSort genSignature) (inlTerm unitTerm))
    (hb : ConstAt genSignature .one (twoSort genSignature) (inrTerm unitTerm))
    (c : Term signature → Bool),
    (Presents hs (ArrowQuotientHom.id hι (twoSort genSignature)) c →
      uniformApex (twoSort genSignature) c = totalSort genSignature ∧
      (∀ x e, fstRel (twoSort genSignature) c x e ↔
        ArrowQuotientHom.rel hs (ArrowQuotientHom.id hι (totalSort genSignature)) x e) ∧
      ∀ x δ, sndRel (twoSort genSignature) c x δ ↔ ArrowQuotientHom.rel hs (display hp) x δ) ∧
    (Presents hs (const ha) c →
      uniformApex .one c = twoSort genSignature ∧
      (∀ x e, fstRel .one c x e ↔
        ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inl hj (twoSort genSignature) .one) x e) ∧
      ∀ x δ, sndRel .one c x δ ↔
        ArrowQuotientHom.rel hs (ArrowQuotientUniversal.toUnit hT (twoSort genSignature)) x δ) ∧
    (Presents hs (const hb) c →
      uniformApex .one c = .one ∧
      (∀ x e, fstRel .one c x e ↔
        ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inr hj (twoSort genSignature) .one) x e) ∧
      ∀ x δ, sndRel .one c x δ ↔
        ArrowQuotientHom.rel hs (ArrowQuotientUniversal.toUnit hT .one) x δ) ∧
    (Presents hs (display hp) c →
      ∀ (f₁ : ArrowQuotientHom (uniformApex (totalSort genSignature) c) (totalSort genSignature))
        (f₂ : ArrowQuotientHom (uniformApex (totalSort genSignature) c) (totalSort genSignature)),
        (∀ x e, ArrowQuotientHom.rel hs f₁ x e ↔ fstRel (totalSort genSignature) c x e) →
        (∀ x δ, ArrowQuotientHom.rel hs f₂ x δ ↔ sndRel (totalSort genSignature) c x δ) →
        ∃ φ : ArrowQuotientHom (kernelSort genSignature) (uniformApex (totalSort genSignature) c),
          (arrowQuotientCategoryOf hι hex hA hc hl).IsIso φ ∧
          ArrowQuotientHom.comp hex hA hc φ f₁ = kernelRight hj hk hkc hπ hex hA hc ∧
          ArrowQuotientHom.comp hex hA hc φ f₂ = kernelLeft hj hk hkc hπ hex hA hc)

/-! ## TS's Theorem 4: stable comprehension -/

/-- **The comparison map of an admitted family along `τ`, in a category given as data** (support;
ledger G1.comp; TS record 7229504670, §1, Theorem 4, "Representability is natural in Δ"): for the
chosen pullbacks along `σ : Δ → Γ` and along `σ' : Δ' → Γ`, with `σ ∘ τ = σ'`, the mediator of the
cone `(fst σ', τ ∘ snd σ')` through the chosen pullback along `σ`, chosen by `Classical.choose`:
the map `P_{σ'} → P_σ` over `τ`, a natural model's `q(τ, σ)`. The cone commutes by `σ'`'s square
and associativity, the one proof that the definition needs. -/
noncomputable def reindexMap {𝒞 : LocalisedStellar.CategoryData} {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (h : Admitted 𝒞 p) {Δ Δ' : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ) (τ : 𝒞.Hom Δ' Δ) {σ' : 𝒞.Hom Δ' Γ}
    (hτ : 𝒞.comp σ τ = σ') : 𝒞.Hom (h.apex σ') (h.apex σ) :=
  Classical.choose (h.isPullback σ (h.apex σ') trivial
    ⟨(h.cone σ').fst, 𝒞.comp τ (h.cone σ').snd, by
      subst hτ
      rw [(h.cone (𝒞.comp σ τ)).comm, 𝒞.assoc]⟩)

/-- **The statement: an admitted family's comprehension is stable, and its comparison maps are
natural** (target, proved in `CaseTyped.FibreComprehensionUniformProofs`:
`stableComprehension_holds`; ledger G1.comp; TS record 7229504670, §1, Theorem 4,
"Representability is natural in Δ. Stability holds by pasting"; VTs record 7230621504, §1,
"Representability natural in Δ, stability, and strict reindexing, with every naturality square
checked"), in any category given as data, for every admitted family `p` and its comparison maps
`q` along `τ`, `σ ∘ τ = σ'`:
1. *the squares*: `fst σ ∘ q = fst σ'` and `snd σ ∘ q = τ ∘ snd σ'`;
2. *stability, by pasting*: `(q, snd σ')` is a pullback of the display map `snd σ` along `τ`,
   relative to every object: reindexing along `σ ∘ τ` is reindexing along `σ`, then along `τ`;
3. *naturality*: `q` along the identity is the identity, and `q` along `τ ∘ τ'` is `q` along `τ`
   after `q` along `τ'`, with `σ ∘ τ = σ'` and `σ' ∘ τ' = σ''`.
Equalities of arrows, which in the owner's category are equalities of `≃_c`-classes. A statement
about one family's chosen pullbacks, not a category with families. -/
def stableComprehension : Prop :=
  ∀ (𝒞 : LocalisedStellar.CategoryData) {E Γ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (h : Admitted 𝒞 p),
    (∀ {Δ Δ' : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ) (τ : 𝒞.Hom Δ' Δ) (σ' : 𝒞.Hom Δ' Γ)
      (hτ : 𝒞.comp σ τ = σ'),
      (𝒞.comp (h.cone σ).fst (reindexMap h σ τ hτ) = (h.cone σ').fst ∧
        𝒞.comp (h.cone σ).snd (reindexMap h σ τ hτ) = 𝒞.comp τ (h.cone σ').snd) ∧
      ∃ cn : 𝒞.Cone (h.cone σ).snd τ (h.apex σ'),
        cn.fst = reindexMap h σ τ hτ ∧ cn.snd = (h.cone σ').snd ∧
          𝒞.IsPullback (fun _ => True) cn) ∧
    (∀ {Δ : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ),
      reindexMap h σ (𝒞.id Δ) (𝒞.comp_id σ) = 𝒞.id (h.apex σ)) ∧
    ∀ {Δ Δ' Δ'' : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ) (τ : 𝒞.Hom Δ' Δ) (τ' : 𝒞.Hom Δ'' Δ')
      (σ' : 𝒞.Hom Δ' Γ) (σ'' : 𝒞.Hom Δ'' Γ) (hτ : 𝒞.comp σ τ = σ') (hτ' : 𝒞.comp σ' τ' = σ'')
      (h₃ : 𝒞.comp σ (𝒞.comp τ τ') = σ''),
      reindexMap h σ (𝒞.comp τ τ') h₃ = 𝒞.comp (reindexMap h σ τ hτ) (reindexMap h σ' τ' hτ')

/-- **The statement: TS's natural model on `M_c^gen`, as far as Theorem 4 states it** (target,
proved in `CaseTyped.FibreComprehensionUniformProofs`: `naturalModel_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, Theorem 4, "A natural
model on M_c^gen, with 1 terminal. The closed types are a and b, with 1.A[a] = 1+1 and 1.A[b] = 1
… Reindexing is strict on ≃_c-classes, and on the nose on canonical presentations"), in the owner's
category at `genSignature`, at every proof of its hypotheses, the types over `Δ` being the classes
`Δ → 1 + 1` and the terms the classes `Δ → E`:
1. *`1` is terminal*: any two classes into `1` are equal;
2. *the closed types are `a` and `b`*: every class `1 → 1 + 1` is the constant class at `a` or at
   `b`, which differ, and their uniform apexes are `1 + 1` and `1`;
3. *reindexing is strict on `≃_c`-classes*: `σ[1] = σ` and `σ[τ][τ'] = σ[τ ∘ τ']` for types, and a
   term `u` of `σ` reindexes to a term `u ∘ τ` of `σ ∘ τ`;
4. *representability*: an admitted family structure on `p` whose apexes are the uniform ones
   (`uniformAdmitted`), and *on the nose on presentations*: if `c` presents `σ` and `t` gives the
   values of `τ`, then `c ∘ t` presents `σ ∘ τ`, and the chosen apex along `σ ∘ τ` is the uniform
   apex of `c ∘ t`.
With `stableComprehension`, its comparison maps are stable and natural. Equalities of classes, of
sorts and of relations. No `HMGU`. -/
def naturalModel : Prop :=
  ∀ (hs : arrowQuotientSeparationAt genSignature) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (_ : PairingClassesAt genSignature) (_ : PairingClosureAt genSignature)
    (hp : DisplayAt genSignature)
    (ha : ConstAt genSignature .one (twoSort genSignature) (inlTerm unitTerm))
    (hb : ConstAt genSignature .one (twoSort genSignature) (inrTerm unitTerm)),
    (∀ (D : CaseSort genSignature.Base) (f g : ArrowQuotientHom D .one), f = g) ∧
    (∀ σ : ArrowQuotientHom .one (twoSort genSignature), σ = const ha ∨ σ = const hb) ∧
    const ha ≠ const hb ∧
    (∀ c, Presents hs (const ha) c → uniformApex .one c = twoSort genSignature) ∧
    (∀ c, Presents hs (const hb) c → uniformApex .one c = .one) ∧
    (∀ (Δ Δ' Δ'' : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
      (τ : ArrowQuotientHom Δ' Δ) (τ' : ArrowQuotientHom Δ'' Δ'),
      ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.id hι Δ) σ = σ ∧
      ArrowQuotientHom.comp hex hA hc τ' (ArrowQuotientHom.comp hex hA hc τ σ) =
        ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.comp hex hA hc τ' τ) σ) ∧
    (∀ (Δ Δ' : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
      (τ : ArrowQuotientHom Δ' Δ) (u : ArrowQuotientHom Δ (totalSort genSignature)),
      ArrowQuotientHom.comp hex hA hc u (display hp) = σ →
        ArrowQuotientHom.comp hex hA hc (ArrowQuotientHom.comp hex hA hc τ u) (display hp) =
          ArrowQuotientHom.comp hex hA hc τ σ) ∧
    ∃ h : Admitted (arrowQuotientCategoryOf hι hex hA hc hl) (display hp),
      (∀ (Δ : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
        (c : Term signature → Bool), Presents hs σ c → h.apex σ = uniformApex Δ c) ∧
      ∀ (Δ Δ' : CaseSort genSignature.Base) (σ : ArrowQuotientHom Δ (twoSort genSignature))
        (τ : ArrowQuotientHom Δ' Δ) (c : Term signature → Bool)
        (t : Term signature → Term signature), Presents hs σ c →
        (∀ δ', IsValue genSignature Δ' δ' → ArrowQuotientHom.rel hs τ δ' (t δ')) →
          Presents hs (ArrowQuotientHom.comp hex hA hc τ σ) (fun δ' => c (t δ')) ∧
            h.apex (ArrowQuotientHom.comp hex hA hc τ σ) = uniformApex Δ' fun δ' => c (t δ')

end FibreComprehensionUniform

end TranscendentalSyntax.MLL.CaseTyped
