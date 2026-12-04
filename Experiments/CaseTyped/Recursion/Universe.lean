import Experiments.CaseTyped.Recursion.Class
import Experiments.CaseTyped.InputEquality

/-!
# E-rec: the universe with two waivers, the pole, convention (b), the observed relation and `≃_in`

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module carries the
rest of E-rec's supplied items that the slice reads (the R_c⁺ Lean plan, issuecomment-7284732686,
the row E-rec, l. 136: "RJ's three relaxations of H3_c …; Convention (b) with ≃_in"), statement
first, as agent FS's specification lays it out (#58 record 7411227784; FS's spec §9.4 and the
decisions D2–D5, `evidence/recursion-FS/spec.md` on the evidence branch at 63c0243b). Definitions
only.

**What it defines.**
- *H3_c with two waivers, both at internal sites* (`H3cRec`, FS's D2): B10 on each side, the
  even-profile clause waived for a split at an internal site (`RecSplitsWellShaped`, the first
  waiver); B11(ii), AtMostOnePartner on the skeleton, waived for a `+` ray or a `+` bundle at an
  internal site (`PlusAtInternal`, the second waiver); B11(iii) unchanged. Everything else is the
  base's `H3c`. RJ's third relaxation, the interface consumer facing two `−` bundles, is not used.
- *E-rec's universe and pole* (`RecPairUniverse`, `PShRec`): the member in `B_rec`, the test an
  interface test at `{i : A, o : B}` (tests never use internal sites), `H3cRec`, finitely many
  trace-shadow classes; and the pole, exactly one class, the base's `ShadowClassCount` read at
  `recLocation` (reading (i), trace shadows).
- *Convention (b)* (FS's D3): its tests, the closed points at the input beside the output's tests
  (`closedArrowTests`, `(Bas_A ⊙ B^⊥)`), and its members, `B_rec` constellations that pass them
  all under E-rec's pole (`RecArrowMember`).
- *The observed relation* (`RecRel`, FS's D4): the closed graph probes `[−i(x)] ⊎ [+o(y)]` that a
  member passes, `x` and `y` closed values.
- *`≃_in`* (FS's D5, settled by #577's review): `EquivInRec` is P2's `EquivInBy`, the shared input
  equality, at E-rec's pole read at a location (`recPole`), each member at its own location, so
  members whose internal sites differ are compared through the interface sites alone. A relation
  only: no quotient is taken (#577's review: "a later P4 quotient must fix the pole and interface
  and enforce those conditions in its carrier").

**What it proves.** Nothing: the statements about these are `CaseTyped.Recursion.Targets`'.

**Source contract.**
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761): l. 6, tests "located at
  {i, o} (the interface convention)"; l. 7, "Judgment (b), per the relay: ⟦⊢A^⊥, B⟧ := (Bas_A ⊙
  B^⊥)^⊥. Test verdicts are P_sh's, with nothing grounded"; l. 11, "≃_in: ET's S5, verdicts against
  [−i(c)] ⊎ T for closed c and T at {o}"; ll. 87–98, the universe `𝒰_c^rec` and the three
  relaxations: "the even-split clause becomes (S2); internal sites leave the skeleton. Is-even's +k
  bundle has two partners; the member's −o bundles are merged" (the third, which "an entry-star or
  exit-star normal form makes vacuous"). RE's code (`rec_pole.py`, l. 49): a test ray off `{i, o}`
  fails the universe.
- RJ's report (`evidence/judgment-P1/RJ/final-report.md`), l. 155: "Definition (supplied): ⟦⊢A^⊥,
  B⟧ := (Bas_A ⊙ B^⊥)^⊥. P_sh and the types are unchanged. Equality is either (b1) ≃_c or (b2)
  ≃_in"; ll. 23–26, is-even's three relaxations.
- ET's report (`evidence/judgment-P1/ET/final-report.md`), l. 161, R5: "f ≃_in g iff f and g get the
  same verdict against [−p(c)] ⊎ T for every closed c ∈ V_A and every typed interface test T at
  {q}, blank stars and pads included".
- The review 7242246783: "Retain (b)+≃_in provisionally, cut-union, (ii) research"; the plan,
  l. 136, and Q3, l. 812 ("the closed-point form now").
- FS's spec: §1.3, §1.5, §1.8 items 4–5 (the plan's relaxation (2) read as "a + ray or + bundle at
  an internal site"; `≃_in`'s pole), §2.4 (the two waivers), §3.1 (the tests of (b)), §6.1 and
  §9.4, with D2 ("two waivers at internal sites (H3cRec): the smallest change to B10 and B11"), D3
  ("(b) … basisPoints at the input ⊙ the base's testsC at the output"), D4 ("the probes (RecRel,
  through graphProbe) as primary") and D5.
- #577's review (`InputEquality`'s `EquivInBy`: "Different private locations are legitimate. Its
  current raw definition does not enforce that both locations actually carry the indicated
  interface or that the arguments are members").

**What is not claimed.** That the universe, the pole, convention (b) or `≃_in` is generated: all are
supplied (S4.int, S4.convB, with S2.in shared). That the two waivers are the least change to H3_c
that admits recursive members: they are a candidate (FS's D2, as the review of #585 accepts it).
That the members are the run class's, that `RecRel` is a function's graph, or that `≃_in` is output
equality: the targets `runClassMember`, `runClassRel` and `equivInRecIffOutputs`. That `recPole`
observes no more than a member's own pole: the target `recPoleAtRecLocation`. No quotient by
`≃_in`, no congruence, no category M^rec, no closure principle, in closed-point or block form, and
no reading (ii).

**Choices made here, where the sources leave them open.**
- *The universe is FS's two waivers* (D2), not RE's `𝒰_c^rec`, in which the member is one skeleton
  vertex: they agree on every closed sequent test of the members and of FS's 22 composites, and on
  RE's pole on 1,040 pairs (FS's spec §2.3, §3.4), and the two waivers are smaller in general: H's
  is-even and VR's D3 fail it (FS's spec §2.3). As the review of #585 accepts D2, the two waivers
  are a candidate supplied universe, not a derived law or a minimality theorem: that agreement and
  those exclusions are evidence for the choice, not a proof that no smaller change would do.
- *A failure of the universe is a rejection, not an observation*: a pair outside H3_c with its
  waivers, or with infinitely many classes, is outside the pole's domain, and no target reads it as
  a negative result of execution (the review of #585, item 2; `parityMemberGenericRejected`).
- *The second waiver is read on a ray* (`PlusAtInternal`): B11(ii) is waived at a skeleton key whose
  ray is a `+` site ray at an internal site, a lone ray or a ray of a `+` bundle, as FS's §1.8,
  item 4, rewords the plan's "+ bundle"; a test has no ray at an internal site.
- *Tests are interface tests at `{i : A, o : B}`* (`TestUniverse (arrowLocation κ a b)`): typed
  there, with finite support and no internal link.
- *Convention (b)'s tests* mirror the base's sequent tests, `placedTestsC` on the arrows'
  placement, with the input's tests replaced by the basis `Bas_A`, the closed points
  (`basisPoints`): the points at `(0, [])` beside `placedTestsC κ [(.negAtom b, (1, []))]`, the
  output's co-points at `(1, [])`, the points of the sort that `κ` gives `a`.
- *A member under (b)* is a `B_rec` constellation passing every test of (b): RE's arrows are
  `B_rec` constellations (RE report l. 265), and `B_rec` replaces the base's members' universe.
- *The graph probe is an input observer*: `inputObserver (rootSite 0) x (consumers (rootSite 1)
  [y])`, which is the base's `graphProbe (rootSite 0) (rootSite 1) x y` by definition (`graphProbe`
  is `(point i c).disjointUnion (consumers o [d])`, in `CaseTyped.ArrowRelations`, a proofs
  module, which this specification does not import). So `RecRel` reads the observations `≃_in`
  reads (ET's R5 (a)).
- *E-rec's pole at a location* (`recPole`) is `PShRec` at some list of internal sites presenting
  the location, so that `EquivInBy`, whose pole is indexed by locations, can compare members at
  `recLocation κ a b K` and `recLocation κ a b K'`. `PShRec` reads its list through its sites and
  `recLocation` only. That the existential does not broaden the observed pole, `recPole` at
  `recLocation κ a b K` being `PShRec` at `K` for internal sites off the interface and declared
  once, and that `recPole` is invariant under a relocation of the internal sites that fixes the
  interface, are targets (`recPoleAtRecLocation`, `recPoleRelocate`, in
  `CaseTyped.Recursion.Contracts`; the review of #585, item 3), not facts assumed here.
- *Sorts are read from the typing `κ`*, as the base's sequents read them and as FS's signatures
  have it (`closedArrowTests κ a b`, `RecRel κ a b K M x y`): the closed values of the sort that `κ`
  gives `a` or `b` (`IsValueAt`). `EquivInRec` passes `EquivInBy` the sorts `A` and `B` with
  `κ a = some A` and `κ b = some B`, for each such pair, so it relates every pair when `κ` gives an
  atom no sort, as `EquivIn` does at an uninhabited input.

**Choice.** No `Classical.choice` (the axiom probe): every definition here is choice-free.

**Ledger** (plan §4). Scope: recursion. Supplied here: S4.int, `H3cRec`, `RecPairUniverse` and
`PShRec` (RE report ll. 87–98; RJ report ll. 23–26; the plan, l. 136; FS's spec §2.4, D2); S4.convB,
`closedArrowTests`, `RecArrowMember`, `RecRel` and `EquivInRec` (RJ report l. 155; RE report ll. 7,
11; ET report l. 161; the review 7242246783; FS's spec D3–D5). Support: `PlusAtInternal` (S4.int)
and `recPole` (S4.convB). Generated here: nothing.

**Imports.** `CaseTyped.Recursion.Class`, for `BRec` and `RecSplitsWellShaped`, and through it the
internal sites, the base's skeleton (`SkelOf`, `PartnerC`, `pairUnion`), `SplitsWellShaped`,
`TestUniverse`, `ShadowClassCount`, `basisPoints`, `consumers` and `placedTestsC`;
`CaseTyped.InputEquality`, the shared scope's `EquivInBy` and `inputObserver`. No calibration
module, and no proofs module of the base.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar

variable {S : SortSignature}

/-! ## The universe: H3_c with two waivers, both at internal sites (D2) -/

/-- **The ray at `(k, p)` of `X` is a `+` ray at an internal site** (support; ledger S4.int; FS's
spec §1.8, item 4, and §2.4): where the second waiver applies. No choice. -/
def PlusAtInternal (K : InternalSites S) (X : RawConstellation signature) (k p : Nat) : Prop :=
  ∃ ℓ t, IsInternal K ℓ ∧ X.rayRef k p = some (LocalisedStellar.siteRay true ℓ t)

/-- **H3_c with two waivers, both at internal sites** (S4.int; supplied; ledger S4.int; FS's spec
§2.4 and D2: "two waivers at internal sites (H3cRec): the smallest change to B10 and B11"; RE report
ll. 93–98, the first two of the three relaxations; the plan, l. 136, the second reworded, FS's spec
§1.8, item 4): the base's `H3c` on the pair, except that (1) the member's splits at internal sites
need not have even profiles (`RecSplitsWellShaped`), and (2) AtMostOnePartner on the skeleton is not
asked of a key whose rays are `+` rays at an internal site, a lone ray or a bundle (FS's
`h3c_two_waivers`: "B11(ii) for a + ray or + bundle at an internal site"). RJ's third relaxation is
not used. The second waiver rests on `D_c` (`DualC`), which links at a case-typed site whatever the
payloads: the heads at `k` face the entry's tail and the steps' tails there, two skeleton keys,
however their payloads clash. A candidate supplied universe (FS's D2, as the review of #585 accepts
it), not a derived law. No choice. -/
structure H3cRec (L : Location S) (K : InternalSites S) (M T : RawConstellation signature) :
    Prop where
  /-- (i) The member's splits are well-shaped, even profiles off the internal sites. -/
  splitsMember : RecSplitsWellShaped L K M
  /-- (i) The test's splits are well-shaped. -/
  splitsTest : SplitsWellShaped L T
  /-- (ii) AtMostOnePartner on the skeleton, waived at a `+` key at an internal site. -/
  skeleton : ∀ k p k' p' j q j' q' key key₁ key₂, SkelOf L M T k p key → SkelOf L M T k' p' key →
    ¬ PlusAtInternal K (pairUnion M T) k p →
    PartnerC L (pairUnion M T) k p j q → PartnerC L (pairUnion M T) k' p' j' q' →
    SkelOf L M T j q key₁ → SkelOf L M T j' q' key₂ → key₁ = key₂
  /-- (iii) No two partners of one ray in one star. -/
  oneRayPerStar : ∀ k p j q q', PartnerC L (pairUnion M T) k p j q →
    PartnerC L (pairUnion M T) k p j q' → q = q'

/-- **The pair `(M, T)` in E-rec's universe at `{i : A, o : B; K}`** (S4.int; supplied; ledger
S4.int; RE report ll. 87–91, with FS's two waivers for RE's one-vertex skeleton, D2; FS's spec
§9.4): the member in `B_rec`; the test an interface test at `{i : A, o : B}`, typed there with
finite support and no internal link, so it never uses an internal site (RE report l. 6; RE's
`rec_pole.py`, l. 49); H3_c with the two waivers at `recLocation`; and finitely many trace-shadow
classes. No choice. -/
structure RecPairUniverse (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M T : RawConstellation signature) : Prop where
  /-- The member, in `B_rec`. -/
  member : BRec κ a b K M
  /-- The test, at the interface. -/
  test : TestUniverse (arrowLocation κ a b) T
  /-- H3_c with the two waivers. -/
  h3c : H3cRec (recLocation κ a b K) K M T
  /-- Finitely many classes. -/
  finite : ∃ n, ShadowClassCount (recLocation κ a b K) M T n

/-- **E-rec's pole** (S4.int; supplied; ledger S4.int; RE report l. 7, "Test verdicts are P_sh's";
FS's spec §9.4, "trace shadows at the extended location"): the pair is in E-rec's universe, and the
correct saturated diagrams of `M ⊎ T` under the typed duality at `recLocation` form exactly one
trace-shadow class (the base's `ShadowClassCount`; reading (i)). No choice. -/
def PShRec (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M T : RawConstellation signature) : Prop :=
  RecPairUniverse κ a b K M T ∧ ShadowClassCount (recLocation κ a b K) M T 1

/-! ## Convention (b): its tests and its members (D3) -/

/-- **Convention (b)'s tests, `Bas_A ⊙ B^⊥`** (S4.convB; supplied; ledger S4.convB; RJ report
l. 155; RE report l. 7; FS's spec §3.1 and D3, "basisPoints at the input ⊙ the base's testsC at the
output"): a closed point `[−i(c)]` of the sort `A` at `(0, [])` beside a test of the output's
placement, `B`'s co-points at `(1, [])` (`placedTestsC κ [(.negAtom b, (1, []))]`), `A` and `B`
the sorts that `κ` gives `a` and `b`, as the base's
sequent tests (`placedTestsC κ (arrowPlacement a b)`) with the input's tests replaced by the
basis. No choice. -/
def closedArrowTests (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) : PreBehaviour signature :=
  fun T => ∃ A, κ a = some A ∧
    (basisPoints S A (rootSite 0)).pretensor (placedTestsC κ [(.negAtom b, (1, []))]) T

/-- **A member of `⊢ A^⊥, B` under convention (b), with E-rec's pole** (S4.convB; supplied; ledger
S4.convB; RJ report l. 155, "⟦⊢A^⊥, B⟧ := (Bas_A ⊙ B^⊥)^⊥"; RE report l. 7 and l. 265, "Arrows
A → B: … members of B_rec(i : A, o : B; K)"; the review 7242246783; FS's spec §9.4, D3): a
`B_rec` constellation at `{i : A, o : B; K}` that passes every test of (b) under E-rec's pole. No
choice. -/
def RecArrowMember (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M : RawConstellation signature) : Prop :=
  BRec κ a b K M ∧ ∀ T, closedArrowTests κ a b T → PShRec κ a b K M T

/-! ## The observed relation (D4) and `≃_in` (D5) -/

/-- **The observed relation** (S4.convB; supplied; ledger S4.convB; FS's spec §9.4 and D4, "the
probes (RecRel, through graphProbe) as primary"; ET report R5 (a), the graph probes as the
observations `≃_in` reads; DT's probes, the base's D-1): `x` and `y` are closed values of the sorts
that `κ` gives `a` and `b`, and `M` passes the closed graph probe `[−i(x)] ⊎ [+o(y)]` under E-rec's
pole. The probe is the input observer of the consumer `[+o(y)]`, which is the base's
`graphProbe (rootSite 0) (rootSite 1) x y` by definition. Not `ArrowRel`, which is empty on a
recursive member (FS's spec §7.2). No choice. -/
def RecRel (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M : RawConstellation signature) (x y : Term signature) : Prop :=
  IsValueAt κ a x ∧ IsValueAt κ b y ∧
    PShRec κ a b K M (inputObserver (rootSite 0) x (consumers (rootSite 1) [y]))

/-- **E-rec's pole at a location** (support; ledger S4.convB; FS's spec §1.8, item 5: "the universe
is part of the pole, so ≃_in for E-rec members is relative to E-rec's universe"): `PShRec` at some
list of internal sites whose `recLocation` is the location, the form that `EquivInBy`'s pole,
indexed by locations, takes. That the existential does not broaden the pole at a member's own
location, and that a relocation of the internal sites does not change it, are the targets
`recPoleAtRecLocation` and `recPoleRelocate` (the review of #585, item 3). No choice. -/
def recPole (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (L : Location S)
    (M T : RawConstellation signature) : Prop :=
  ∃ K : InternalSites S, L = recLocation κ a b K ∧ PShRec κ a b K M T

/-- **`≃_in` between E-rec's members** (S4.convB, with S2.in shared; supplied; ledger S4.convB; ET
report l. 161, R5; RE report l. 11; FS's spec §6.1 and D5, settled by #577's review: "≃_in is
#577's EquivInBy … parametric in the pole and the locations. EquivInRec is its instance, not a new
relation"): the shared `EquivInBy` at E-rec's pole (`recPole`), `M` at `{i : A, o : B; K}` and `M'`
at `{i : A, o : B; K'}`, `A` and `B` the sorts that `κ` gives `a` and `b`: the same verdict
against `[−i(c)] ⊎ T` for every closed value `c` of `A` and every interface test `T` at `{o : B}`,
blank stars and pads included. A relation only; no quotient is taken (#577's review). No choice.
-/
def EquivInRec (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K K' : InternalSites S)
    (M M' : RawConstellation signature) : Prop :=
  ∀ A B, κ a = some A → κ b = some B →
    EquivInBy (recPole κ a b) (recLocation κ a b K) (recLocation κ a b K') (rootSite 0) A
      (rootSite 1) B M M'

end TranscendentalSyntax.MLL.CaseTyped.Recursion
