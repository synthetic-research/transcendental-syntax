import Experiments.CaseTyped.Behaviours

/-!
# R_c⁺: the negative-guard calibration, statement first (H8-14, H8-15a)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the H8
track's negative-guard calibration (#58): H8-14's negative-guard lemma (record 7341973333) and its
immediate consequences, with H8-15a's rigidity at right combs and their products (record
7342327667), specified as Gate 0 (#474), D-5 (#493) and P3 (#506) were. It calibrates how the pole
`P_sh` counts shadow classes against one consumer beside one blank star, and what a finite family
of such tests carves out of a generated type. It is not a step toward dependent or higher types,
and nothing here claims one. Every result and every fixture is a `def … : Prop`, stated here for
review before any proof, and since **proved in `CaseTyped.NegativeGuardProofs`**, each by its
`_holds` theorem. None is added to `CaseTyped.Targets`, and no Gate 0 definition, base target, base
module or checker changes.

**What it defines.**
- *The negative-guard test* `N_g = familyConsumers o [(Γg, g)] ⊎ blanks 1` (`guardTest`; H8-14a,
  l. 7).
- *Cylinders* (`Cylinder`; H8-14a, l. 19): a binary tree of products, the fixed bracketing, whose
  leaves are coordinates, each fixed to a closed value or left free. Its guard (`Cylinder.guard`)
  puts a fresh variable of the leaf's sort at each free leaf, numbered from `0`, left to right;
  `Cylinder.Mem` is the cylinder as a set of values.
- *Right combs with a reserved last leaf* (H8-15a, l. 7): `combSort n`, with `n + 1` unit leaves,
  and `combReserved n`, its last leaf. *Their products, in a fixed bracketing* (`CombProduct`), with
  the values that have a reserved leaf in some coordinate (`CombProduct.HasReservedLeaf`) and the
  reserve cylinders, one for each coordinate (`CombProduct.reserveCylinders`; H8-14b, ll. 24–25).
  `CoversReserves P G`: every value with a reserved leaf is an instance of a guard of `G`.
- *The guarded behaviour* `membersOf (coPoints ∪ {N_g | g ∈ G})` at `{o : τ}` (`guardedTests`,
  `guardedBehaviour`; H8-14a, ll. 16–18; H8-15a, ll. 7–9), each guard tested on its own, and its
  admitted values, the closed values that no guard covers (`GuardAdmitted`).

**What it states,** in the brief's order.
1. `negativeGuard_pSh_iff` (H8-14a, ll. 7–15): `N_g` is an interface test, and a typed point passes
   it iff no closed value is an instance of both the point and the guard. No `HMGU`.
2. `cylinder_instanceSet` (H8-14a, l. 19; H8-15a, l. 9): a well-formed cylinder's guard is a typed,
   linear term of the cylinder's sort, and its instance set is exactly the cylinder.
3. `reservedRigidity` (H8-14b, l. 28; H8-15a, l. 11): at a product of right combs, every typed term
   with two distinct instances has an instance with a reserved leaf, shared variables and variables
   at product nodes included; and the reserve cylinders are cylinders over the product whose
   instances are exactly the values with a reserved leaf.
4. `guardedPoints_members_iff` (H8-14a, ll. 16–17; H8-15a, l. 9): a typed point is a member of the
   guarded behaviour iff no instance of it is an instance of a guard. `guardedPoints_closed`
   (H8-14b, l. 28; H8-15a, l. 11): when the guards cover the reserved values, a point member has
   exactly one instance, an admitted value.
5. `guardedBehaviour_members_iff` (H8-14a, l. 18; H8-15a, l. 9): the raw members are the
   constellations of the universe that erase (`~E`) to a typed point whose instances are all
   admitted; the behaviour is the biorthogonal of the admitted closed points; and it has a member
   iff some value is admitted. `guardedBehaviour_classification` (H8-14b, l. 28; H8-15a, l. 11):
   when the guards cover the reserved values, the members up to `≃_c` are the closed points of the
   admitted values, one class each.

**The fixtures** (H8-14b), in `Fixtures`: `fixtureC2Guards`, the C2 encoding, `D = 1 + (1 + 1)`
with the reserved leaf `j`, `T = D × (D × D)` and the four guards `(j,x,y)`, `(x,j,y)`, `(x,y,j)`
and `(1,1,x)`, with exactly six admitted values, the behaviour the biorthogonal of those six ground
points, and six classes up to `≃_c` (ll. 23–28); `fixtureC2Fibres`, the fibres over a fixed
`(e, a)`: two admitted values, and none at `(1, 1)`, where the behaviour has no member although `D`
is inhabited (l. 26); and `fixtureC2Optimal`, the four guards' optimality among the cylinders over
`T`, the co-points kept (l. 30). After the review of #513 (point 4), `fixtureC2Guards` also states
that the six points are pairwise not `≃_c`, and `fixtureC2Fibres` that the reserve-only fibre has
exactly the two classes of `0` and `1`. Two more fixtures come from the review's point 1:
`fixtureIllSortedGuard`, at `τ = 1` the guard `inl ⋆`, for which the corollary fails; and
`fixtureOverlappingGuards`, two guards that overlap, each tested on its own.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-14 (7341973333): §a, ll. 5–19: the lemma, H8-14a's `forbiddenGuard_pSh_iff` (ll. 7–10), its
  proof from the library's lemmas (ll. 11–15), the corollary for a finite guard family with the
  co-points and the raw members by erasure (ll. 16–18), cylinders (l. 19); §b, ll. 21–30: the C2
  encoding and its fibres (ll. 23–26), rigidity and the classification (l. 28), optimality (l. 30);
  §d, l. 38: its list of Lean targets, of which this module states (1)–(3).
- H8-15 (7342327667): §a, ll. 5–13: the uniform compiler's separate tests and reserve cylinders
  (l. 7), the behaviour and its raw members (l. 9), rigidity at right combs and their products, and
  the classification with its empty case (l. 11).
- The correction (7343109274): H8-15d's computations had no substantiated run when posted (l. 3);
  H8-15a–c stand as hand arguments only, resting on H8-14's lemma, which was not proved in Lean
  then (l. 13) and is `negativeGuard_pSh_iff_holds` now; the earlier H7–H8 posts' computations are
  to be audited (l. 19).
- The blind reproduction (7343331874, ll. 13 and 17; its README on `research/h8-evidence` at
  c7134e56, l. 56): among 552 sorted patterns with shared variables, over right combs with 2–4
  leaves and three products of them, no nonsingleton instance set misses a reserved leaf
  [computed]; bounded, so evidence, not a proof. The audit of the earlier posts is still to do
  (l. 21).
- H8-13 (7341828593) is background only: it is where the C2 constraint `e·a = 0` comes from (H8-14b,
  l. 23).

**What is not claimed.**
- Any proof in this module: the statements and the fixtures are stated here, and proved in
  `CaseTyped.NegativeGuardProofs`.
- Anything about dependent or higher types, central extensions, weak names or H8-13's parameter
  category. The fixtures pin the guard calculus on `T`, not its reading as lift labels.
- That six raw constellations make up the C2 behaviour: raw members are classified up to erasure to
  a typed point, and observationally by the six values (H8-14b, l. 28: "not claiming six raw
  constellations").
- Minimality among arbitrary stellar tests, correlated term patterns or multi-consumer tests
  (H8-14b, l. 30): optimality is stated among the cylinders over `T` only.
- H8-14's enumeration counts (l. 42: 814 patterns, guard sizes `[9, 9, 9, 3]`, 40 safe cylinders
  and their covers): H8-14 is one of the earlier posts whose computations the correction's audit
  has still to settle, so none is stated, and none is cited as evidence.

**Choices made here,** where the sources leave something open.
- *Generated types only*: every statement is at `genSignature`, the scope of
  `unifiable_iff_exists_instanceSet` and `sortInhabited_gen`, as H8-14a states the lemma ("For
  generated sort T", l. 7).
- *`N_g` is an interface test*: item 1 states it too (`TestUniverse`), H8-14a's step 1 (l. 12,
  `hT`).
- *Well-sorted guard families*: H8-14a's "any finite guard family G" (l. 16) is read with every
  guard in `T_τ`, as l. 7 types `g` (`WellSortedFamily`). Without it the corollary fails: at
  `τ = 1`, the guard `inl ⋆` has no instance in common with `⋆`, but its consumer is not typed at
  `{o : 1}`, so the pair is outside the universe and `[−o(⋆)]` fails its `N_g`
  (`Fixtures.fixtureIllSortedGuard`).
- *Cylinders*: a fixed coordinate holds a closed value of its leaf's sort; the free leaves get the
  variables `0, 1, …`, left to right, each sorted at its leaf's sort, and the guard's context sorts
  nothing else. A leaf may stand at any node of the bracketing, so a cylinder may fix or free a
  whole sub-product at once; its set of values is the same as with the sub-product's coordinates
  fixed or freed one by one.
- *Right combs*: `combSort n` has `n + 1` unit leaves, the last reserved, `n = 0` allowed (`D = 1`,
  its one value reserved), as H8-15a says (l. 7); the coordinates of a product are the leaves of
  its `CombProduct`, its fixed bracketing.
- *A nonsingleton instance set* is one with two distinct instances; instance sets of typed terms are
  never empty at the generated types.
- *"With reserve guards"* is read by what the guards reject, `CoversReserves P G`: every value with
  a reserved leaf is an instance of a guard of `G`. H8-15a's reserve cylinders do this
  (`reservedRigidity`, its last clause), and so does any family that contains them or covers the
  same values more coarsely.
- *Admitted* values are the closed values of the sort that no guard covers (`GuardAdmitted`);
  H8-14b's admitted triples (l. 23) are the C2 case.
- *The classification* is stated in three clauses, which together make the admitted values and the
  members' `≃_c`-classes correspond one to one: the closed point of every admitted value is a
  member; every member is `≃_c` to the closed point of an admitted value; and two admitted values'
  closed points are `≃_c` iff the values are equal. The raw members are stated apart, by `~E` to
  typed points (`guardedBehaviour_members_iff`), as H8-14a keeps instance equality (`EquivC`) apart
  from raw erasure (l. 18).
- *The biorthogonal of the admitted ground points* is `membersOf (testsOf (pointsOf o X))`, with `X`
  the admitted values in any context, as `membersOf_testsOf_closedPoints_iff` reads closed points.
- *Optimality* (l. 30) is among the well-formed cylinders over `T`, the axis-aligned cylinders, and
  "the same behaviour" is equality of the guarded behaviours at one site, the co-points kept.
- *The fibres* (l. 26): the fibre over `(e, a)` has the reserve guard `(j)` on `D`, and at `(1, 1)`
  the wildcard guard `(x)` as well.

**Deferred, with the reason.**
- H8-14c, the six-row selected cut (l. 34): #504's selected execution applied to two closed tables;
  an H8-specific construction beyond the guard lemma, whose existence needs `HMGU`.
- H8-14d, the restricted quotient category (l. 38): equality on the admitted inputs, over #498's
  `CaseHom`; an H8-specific construction beyond the guard lemma, whose composition needs `HMGU`.
- H8-15a's uniform compiler as a general theorem (l. 7, l. 13), H8-15b's coherence laws as local
  constraints (ll. 17–25) and H8-15c's variable endpoints and substitution (ll. 29–31): they rest on
  these statements and are not immediate consequences of the guard lemma.
- The uniqueness of the four-guard cover (H8-14's enumeration, l. 42).

**Choice.** One declaration uses `Classical.choice`: `guardedBehaviour_members_iff`, the one
statement that mentions `~E`, through R00's `ErasedEquivalent`. Every other declaration uses at most
`propext` and `Quot.sound`; the cylinders, the combs and the fixtures' data use no axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, each stated here and
proved in `CaseTyped.NegativeGuardProofs` (lean proved), none a target row, since in the base scope
target rows stand only in `CaseTyped.Targets`: `negativeGuard_pSh_iff`, `cylinder_instanceSet`,
`reservedRigidity`, `guardedPoints_members_iff`, `guardedPoints_closed`,
`guardedBehaviour_members_iff` and `guardedBehaviour_classification` (G1.rel, given S0.*). Support:
the definitions (S0.interface, S0.pres, S0.sorts). Calibration: the fixtures (G1.rel, given S0.*),
proved there too, and their data (S0.sorts, S0.pres, G1.rel).

**Imports.** `CaseTyped.Behaviours`, for the types, co-points, points of a set and `≃_c`; through it
`CaseTyped.Shadows` (`PSh`, `testsOf`, `membersOf`), `CaseTyped.Bundles` (`UniverseOne`,
`TestUniverse`), `CaseTyped.Constellations` (`point`, `blanks`, `familyConsumers`),
`CaseTyped.Patterns` (`GuardFamily`, `FamilyCovers`, `WellSortedFamily`, `LinearTerm`),
`CaseTyped.Sorts` (the term languages, values and instance sets) and R00's `ErasedEquivalent`. No
proof module: `CaseTyped.NegativeGuardProofs` proves the statements, importing this module with
`CaseTyped.PointBiorthogonals`, `CaseTyped.InternalCompleteness` and `CaseTyped.ErasureInvariance`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The negative-guard test (H8-14a) -/

/-- **The negative-guard test `N_g`** (support; ledger S0.interface; #58 record 7341973333, H8-14a,
l. 7: "put N_g=(familyConsumers o [(Γg,g)]).disjointUnion (blanks 1)"): the consumer `[+o(g)]` of
the guard `g`, beside one blank star. Lemma B counts `[t unifies with g] + 1` shadow classes against
a point `[−o(t)]`, and the pole asks for exactly one, so the point passes `N_g` exactly when it does
not meet the guard (`negativeGuard_pSh_iff`). -/
def guardTest {S : SortSignature} (o : StableSite) (g : SortCtx S × Term signature) :
    RawConstellation signature :=
  (familyConsumers o [g]).disjointUnion (blanks 1)

/-! ## Cylinders (H8-14a) -/

/-- **A cylinder over a fixed product bracketing** (support; ledger S0.pres; #58 record 7341973333,
H8-14a, l. 19: "Cylinders: for fixed product bracketing, insert given ground values at selected
coordinates, use distinct fresh sorted variables at all unspecified coordinates"; H8-15a, l. 7): a
binary tree of products, the bracketing, whose leaves are the coordinates, each fixed to a value or
left free. -/
inductive Cylinder where
  /-- A coordinate of sort `σ`, fixed to the value `v`. -/
  | fixed (σ : CaseSort genSignature.Base) (v : Term signature)
  /-- A free coordinate of sort `σ`, a wildcard. -/
  | wild (σ : CaseSort genSignature.Base)
  /-- The product of two cylinders, in this bracketing. -/
  | prod (l r : Cylinder)

namespace Cylinder

/-- **The sort of a cylinder** (support; ledger S0.sorts): the product, in its bracketing, of its
leaves' sorts. -/
def sort : Cylinder → CaseSort genSignature.Base
  | .fixed σ _ => σ
  | .wild σ => σ
  | .prod l r => .prod l.sort r.sort

/-- **A well-formed cylinder** (support; ledger S0.pres; H8-14a, l. 19, "ground values"): every
fixed coordinate holds a closed value of its sort. -/
def WellFormed : Cylinder → Prop
  | .fixed σ v => IsValue genSignature σ v
  | .wild _ => True
  | .prod l r => l.WellFormed ∧ r.WellFormed

/-- **The number of free coordinates** (support; ledger S0.pres). -/
def width : Cylinder → Nat
  | .fixed _ _ => 0
  | .wild _ => 1
  | .prod l r => l.width + r.width

/-- **The cylinder's pattern, its variables numbered from `n`** (support; ledger S0.pres; H8-14a,
l. 19): the fixed values at the fixed coordinates, and the variables `n`, `n + 1`, … at the free
ones, left to right, under `pair` at the products. -/
def patternFrom : Cylinder → Nat → Term signature
  | .fixed _ v, _ => v
  | .wild _, n => .var n
  | .prod l r, n => pairTerm (l.patternFrom n) (r.patternFrom (n + l.width))

/-- **The sorts of the pattern's variables, numbered from `n`** (support; ledger S0.sorts): each
free coordinate's variable at the coordinate's sort, and no other variable sorted. -/
def ctxFrom : Cylinder → Nat → SortCtx genSignature
  | .fixed _ _, _ => fun _ => none
  | .wild σ, n => fun x => if x = n then some σ else none
  | .prod l r, n => fun x => (l.ctxFrom n x).or (r.ctxFrom (n + l.width) x)

/-- **The cylinder's guard** (support; ledger S0.pres; H8-14a, l. 19): its pattern, with variables
from `0`, in their sort context, a guard for `guardTest`. -/
def guard (c : Cylinder) : SortCtx genSignature × Term signature :=
  (c.ctxFrom 0, c.patternFrom 0)

/-- **The cylinder as a set of values** (support; ledger S0.pres; H8-14a, l. 19: "every instance
satisfies the assignment"): the values that hold the fixed value at every fixed coordinate and a
value of its sort at every free one. -/
def Mem : Cylinder → Term signature → Prop
  | .fixed _ v, w => w = v
  | .wild σ, w => IsValue genSignature σ w
  | .prod l r, w => ∃ a b, w = pairTerm a b ∧ l.Mem a ∧ r.Mem b

end Cylinder

/-! ## Right combs with a reserved last leaf, and their products (H8-15a, H8-14b) -/

/-- **The right comb with `n + 1` unit leaves** (support; ledger S0.sorts; #58 record 7342327667,
H8-15a, l. 7: "use right-comb sum D_i with |A_i|+1 unit leaves, last leaf reserved j_i. Empty A_i
is allowed (D_i=1, its sole value reserved)"): `1`, `1 + 1`, `1 + (1 + 1)`, …; H8-14b's
`D = 1 + (1 + 1)` is `combSort 2` (record 7341973333, l. 23). -/
def combSort : Nat → CaseSort genSignature.Base
  | 0 => .one
  | n + 1 => .sum .one (combSort n)

/-- **The reserved last leaf of `combSort n`** (support; ledger S0.pres; H8-15a, l. 7): `⋆`,
`inr ⋆`, `inr (inr ⋆)`, …; H8-14b's `j = inr(inr ⋆)` is `combReserved 2` (l. 23). -/
def combReserved : Nat → Term signature
  | 0 => unitTerm
  | n + 1 => inrTerm (combReserved n)

/-- **A product of right combs, in a fixed bracketing** (support; ledger S0.sorts; H8-15a, l. 7:
"Fix product bracketing T"; H8-14b, l. 23: "Ambient T=D×(D×D)"): its leaves are the coordinates,
each a right comb with a reserved last leaf. -/
inductive CombProduct where
  /-- One coordinate, the right comb `combSort n`. -/
  | comb (n : Nat)
  /-- The product of two, in this bracketing. -/
  | prod (l r : CombProduct)

namespace CombProduct

/-- **The sort of a product of right combs** (support; ledger S0.sorts). -/
def sort : CombProduct → CaseSort genSignature.Base
  | .comb n => combSort n
  | .prod l r => .prod l.sort r.sort

/-- **A value with a reserved leaf in some coordinate** (support; ledger S0.pres; H8-14b, l. 28,
"Any nonsingleton instance set contains j"; H8-15a, l. 11): at a comb, its reserved leaf; at a
product, a pair with a reserved leaf on one side. -/
def HasReservedLeaf : CombProduct → Term signature → Prop
  | .comb n, w => w = combReserved n
  | .prod l r, w => ∃ u v, w = pairTerm u v ∧ (l.HasReservedLeaf u ∨ r.HasReservedLeaf v)

/-- **The all-wildcard cylinder over the coordinates** (support; ledger S0.pres): a fresh variable
at each coordinate. -/
def wildCylinder : CombProduct → Cylinder
  | .comb n => .wild (combSort n)
  | .prod l r => .prod l.wildCylinder r.wildCylinder

/-- **The reserve cylinders** (support; ledger S0.pres; H8-15a, l. 7: "Compile (i) one reserve
cylinder fixing j_i for each i"; H8-14b, ll. 24–25, the guards `(j,x,y)`, `(x,j,y)` and
`(x,y,j)`): one for each coordinate, its reserved leaf there and a fresh variable at every other
coordinate, in the order of the coordinates. -/
def reserveCylinders : CombProduct → List Cylinder
  | .comb n => [.fixed (combSort n) (combReserved n)]
  | .prod l r => l.reserveCylinders.map (fun c => .prod c r.wildCylinder) ++
      r.reserveCylinders.map (fun c => .prod l.wildCylinder c)

end CombProduct

/-- **The guards reject the reserved values** (support; ledger S0.pres; H8-15a, l. 7; H8-14b,
l. 26): every value of `P`'s sort with a reserved leaf is an instance of a guard of `G`. The
reserve cylinders' guards do so (`reservedRigidity`, its last clause). -/
def CoversReserves (P : CombProduct) (G : GuardFamily genSignature) : Prop :=
  ∀ w, IsValue genSignature P.sort w → P.HasReservedLeaf w → FamilyCovers genSignature G w

/-! ## The guarded behaviour (H8-14a's corollary, H8-15a) -/

/-- **The co-points and the negative-guard tests of a finite family** (support; ledger S0.interface;
#58 record 7341973333, H8-14a, ll. 16–17; H8-15a, l. 7: "Each cylinder is a separate
N_g=familyConsumers o [(Γg,g)] disjointUnion blanks 1, with coPoints baseline. Do NOT concatenate
these tests into a single multi-consumer constellation"): the co-points of `τ` at `o`, and the test
`N_g` of each guard `g` of `G`, each on its own. -/
def guardedTests (τ : CaseSort genSignature.Base) (o : StableSite) (G : GuardFamily genSignature) :
    PreBehaviour signature :=
  fun T => coPoints τ o T ∨ ∃ g ∈ G, T = guardTest o g

/-- **The guarded behaviour** `membersOf (coPoints ∪ {N_g | g ∈ G})` (support; ledger S0.pres;
H8-14a, ll. 16–18; H8-15a, l. 9: "Let B=membersOf L (coPoints ∪ {N_g})"): the members of the
universe at `{o : τ}` orthogonal to every co-point and to each `N_g`. -/
def guardedBehaviour (τ : CaseSort genSignature.Base) (o : StableSite)
    (G : GuardFamily genSignature) : PreBehaviour signature :=
  membersOf (Location.single o τ) (guardedTests τ o G)

/-- **An admitted value** (support; ledger S0.pres; H8-14b, ll. 23 and 26; H8-15a, l. 9, "all
closed instances satisfy every constraint and contain no reserve"): a closed value of `τ` that is
an instance of no guard of `G`. -/
def GuardAdmitted (τ : CaseSort genSignature.Base) (G : GuardFamily genSignature)
    (v : Term signature) : Prop :=
  IsValue genSignature τ v ∧ ¬ FamilyCovers genSignature G v

/-! ## The statements, proved in `CaseTyped.NegativeGuardProofs` -/

/-- **1. The negative-guard lemma** (generated, proved in `CaseTyped.NegativeGuardProofs`:
`negativeGuard_pSh_iff_holds`; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14a, ll. 7–10, its `forbiddenGuard_pSh_iff`: "PSh (Location.single o T) (point o t)
N_g ↔ ¬ ∃ v, InstanceSet genSignature Γ t v ∧ InstanceSet genSignature Γg g v"; H8-15a, l. 7: "With
typed t … gives PSh(point t,N_g) iff Inst(t)∩Inst(g)=∅. No HMGU"): at a generated type `τ` at its
own site `o`, for a point `[−o(t)]`, `t ∈ T_τ` under `Γ`, and a guard `g ∈ T_τ` under `Γg`, the test
`N_g` is an interface test, and the point passes it iff no closed value is an instance of both `t`
and `g`. No `HMGU`, and no new pole, count or execution rule (l. 16).

*Its form is the library's* (H8-14a's proof, ll. 11–15): `N_g` is in the universe with the point
(`Fixtures.pairUniverseCore_consumerBlank`) and has no internal link
(`noInternalLinks_consumerBlank`), so it is an interface test; it has no `−` ray at `o`, read off
`Fixtures.rayRef_consumerBlank` as in `biorthogonalFormula_holds`; its one guard is `g`, at `(0, 0)`
(`guardAt_consumerBlank`); and `Fixtures.testLists_consumerBlank` lists its consumer `[0]` and its
blank star `[1]`. Lemma B's verdict (`pSh_point_iff_of_testLists`) is then that the point passes iff
it does not unify with `g`, and over the generated types that is having no common closed instance
(`unifiable_iff_exists_instanceSet`). -/
def negativeGuard_pSh_iff : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite) (Γ Γg : SortCtx genSignature)
    (t g : Term signature), InT genSignature Γ τ t → InT genSignature Γg τ g →
      TestUniverse (Location.single o τ) (guardTest o (Γg, g)) ∧
        (PSh (Location.single o τ) (point o t) (guardTest o (Γg, g)) ↔
          ¬ ∃ v, InstanceSet genSignature Γ t v ∧ InstanceSet genSignature Γg g v)

/-- **2. A cylinder's instance set is the cylinder** (generated, proved in
`CaseTyped.NegativeGuardProofs`: `cylinder_instanceSet_holds`; ledger G1.rel, given S0.*;
#58 record 7341973333, H8-14a, l. 19: "By constructor inversion/injectivity and sorted
substitution, every instance satisfies the assignment, and any completion is a sorted instance";
H8-15a, l. 9: "For each guard, constructor inversion plus extension of sorted substitutions using
sortInhabited_gen gives Inst(g) exactly its cylinder"): the guard of a well-formed cylinder is a
term of the cylinder's sort in the guard's context, with no variable twice, and its closed instances
are exactly the values of the cylinder. -/
def cylinder_instanceSet : Prop :=
  ∀ c : Cylinder, c.WellFormed →
    InT genSignature c.guard.1 c.sort c.guard.2 ∧ LinearTerm c.guard.2 ∧
      ∀ w, InstanceSet genSignature c.guard.1 c.guard.2 w ↔ c.Mem w

/-- **3. Reserved-value rigidity** (generated, proved in `CaseTyped.NegativeGuardProofs`:
`reservedRigidity_holds`; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14b, l. 28: "Any nonsingleton instance set contains j … This handles repeated
variables, open unit subterms and variables at product nodes, not just ground table values";
record 7342327667, H8-15a, l. 11: "a nonsingleton instance set in a right-comb D_i contains its
reserve … for pair, each projection of the full instance set is the child's instance set … (shared
variables are NOT independently reassigned)"): at a product `P` of right combs,
- every term of `P`'s sort, under any sort context, with two distinct closed instances, has an
  instance with a reserved leaf in some coordinate: variables at any node, shared variables and
  open unit subterms included;
- the reserve cylinders (H8-15a, l. 7, "(i)") are well-formed cylinders over `P`'s sort;
- and their guards cover exactly the values of `P`'s sort with a reserved leaf.

[computed] The blind reproduction (record 7343331874, l. 13) finds no counterexample to the first
clause among 552 sorted patterns with shared variables: bounded evidence, not a proof (l. 17). -/
def reservedRigidity : Prop :=
  ∀ P : CombProduct,
    (∀ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ P.sort t →
      ∀ w w', InstanceSet genSignature Γ t w → InstanceSet genSignature Γ t w' → w ≠ w' →
        ∃ u, InstanceSet genSignature Γ t u ∧ P.HasReservedLeaf u) ∧
    (∀ c ∈ P.reserveCylinders, c.WellFormed ∧ c.sort = P.sort) ∧
    ∀ w, IsValue genSignature P.sort w →
      (P.HasReservedLeaf w ↔ FamilyCovers genSignature (P.reserveCylinders.map Cylinder.guard) w)

/-- **4a. Point-level exactness for a finite guard family** (generated, proved in
`CaseTyped.NegativeGuardProofs`: `guardedPoints_members_iff_holds`; ledger G1.rel, given
S0.*; #58 record 7341973333, H8-14a, ll. 16–17: "The exact corollary for any finite guard family G
plus coPoints is member(point t) ↔ ∀ v∈Inst(t), ∀ g∈G, v∉Inst(g)"; record 7342327667, H8-15a, l. 9:
"for typed t, B(point t) iff all closed instances satisfy every constraint and contain no
reserve"): at a generated type `τ` at `o`, for a well-sorted guard family `G` and a point
`[−o(t)]`, `t ∈ T_τ`, the point is a member of `membersOf (coPoints ∪ {N_g | g ∈ G})` iff no
instance of `t` is an instance of a guard of `G`. -/
def guardedPoints_members_iff : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite) (G : GuardFamily genSignature),
    WellSortedFamily genSignature τ G →
      ∀ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ τ t →
        (guardedBehaviour τ o G (point o t) ↔
          ∀ v, InstanceSet genSignature Γ t v → ¬ FamilyCovers genSignature G v)

/-- **4b. With reserve guards, the point members are closed points** (generated, proved in
`CaseTyped.NegativeGuardProofs`: `guardedPoints_closed_holds`; ledger
G1.rel, given S0.*; #58 record 7341973333, H8-14b, l. 28: "If every full instance has no reserve,
each coordinate has singleton instance set; hence full instance set singleton (inhabitation ensures
nonempty)"; record 7342327667, H8-15a, l. 11: "the full set is singleton, nonempty by
sortInhabited_gen"): at a product `P` of right combs, when `G` is well-sorted and covers every value
with a reserved leaf, a point member `[−o(t)]` of the guarded behaviour has exactly one instance,
and that instance is an admitted value. -/
def guardedPoints_closed : Prop :=
  ∀ (P : CombProduct) (o : StableSite) (G : GuardFamily genSignature),
    WellSortedFamily genSignature P.sort G → CoversReserves P G →
      ∀ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ P.sort t →
        guardedBehaviour P.sort o G (point o t) →
          ∃ v, GuardAdmitted P.sort G v ∧ ∀ w, InstanceSet genSignature Γ t w ↔ w = v

/-- **5a. The raw members, by erasure to typed points** (generated, proved in
`CaseTyped.NegativeGuardProofs`: `guardedBehaviour_members_iff_holds`; ledger G1.rel, given
S0.*; #58 record 7341973333, H8-14a, l. 18: "For arbitrary raw member Φ, inclusion of coPoints
gives UniverseOne and erased-equivalent typed point via typeMembers_holds …; use
psh_iff_of_erasedEquivalent … to transfer verdicts. Thus no extra raw members beyond erasure
variants of admitted points. Closed-point biorthogonal equivalence follows from
membersOf_testsOf_closedPoints_iff"; record 7342327667, H8-15a, l. 9: "Conversely every such erased
variant belongs … B is exactly the biorthogonal of valid closed records"): at a generated type `τ`
at `o`, for a well-sorted guard family `G`,
- a constellation is a member of the guarded behaviour iff it is in the members' universe and is,
  up to pads and renaming (`~E`), a point `[−o(t)]`, `t ∈ T_τ`, whose instances are all admitted;
- the guarded behaviour is the biorthogonal of the closed points of the admitted values;
- and it has a member iff some value is admitted: with none it is empty, although `τ` is
  inhabited. -/
def guardedBehaviour_members_iff : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (o : StableSite) (G : GuardFamily genSignature),
    WellSortedFamily genSignature τ G →
      (∀ Φ, guardedBehaviour τ o G Φ ↔ UniverseOne (Location.single o τ) Φ ∧
          ∃ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ τ t ∧
            LocalisedStellar.ErasedEquivalent Φ (point o t) ∧
              ∀ v, InstanceSet genSignature Γ t v → GuardAdmitted τ G v) ∧
      (∀ Φ, guardedBehaviour τ o G Φ ↔
          membersOf (Location.single o τ) (testsOf (Location.single o τ)
            (pointsOf o fun (_ : SortCtx genSignature) v => GuardAdmitted τ G v)) Φ) ∧
      ((∃ Φ, guardedBehaviour τ o G Φ) ↔ ∃ v, GuardAdmitted τ G v)

/-- **5b. The classification up to `≃_c`** (generated, proved in `CaseTyped.NegativeGuardProofs`:
`guardedBehaviour_classification_holds`; ledger G1.rel, given S0.*; #58
record 7341973333, H8-14b, l. 28: "By equivC_point_iff, exactly six observational point classes in
B, one per valid triple. Arbitrary raw members are classified up to erasure to typed point and
hence observationally by same six values"; record 7342327667, H8-15a, l. 11: "equivC_point_iff then
classifies B modulo EquivC by valid records, including the empty-behaviour case"): at a product `P`
of right combs, when `G` is well-sorted and covers every value with a reserved leaf,
- the closed point `[−o(v)]` of every admitted value is a member;
- every member, raw ones included, is `≃_c` to the closed point of an admitted value;
- and the closed points of two admitted values are `≃_c` iff the values are equal.

So the members up to `≃_c` and the admitted values correspond one to one, and with no admitted
value there is no member (`guardedBehaviour_members_iff`). Instance equality is `≃_c` here; the raw
members are `~E` to typed points, not to closed points. -/
def guardedBehaviour_classification : Prop :=
  ∀ (P : CombProduct) (o : StableSite) (G : GuardFamily genSignature),
    WellSortedFamily genSignature P.sort G → CoversReserves P G →
      (∀ v, GuardAdmitted P.sort G v → guardedBehaviour P.sort o G (point o v)) ∧
      (∀ Φ, guardedBehaviour P.sort o G Φ →
        ∃ v, GuardAdmitted P.sort G v ∧ EquivC (Location.single o P.sort) Φ (point o v)) ∧
      ∀ v v', GuardAdmitted P.sort G v → GuardAdmitted P.sort G v' →
        (EquivC (Location.single o P.sort) (point o v) (point o v') ↔ v = v')

/-! ## The C2 fixture (H8-14b) -/

namespace Fixtures

/-- **H8-14b's coordinates, `D × (D × D)`** (calibration; ledger S0.sorts; #58 record 7341973333,
H8-14b, l. 23: "Ambient T=D×(D×D). Write triple(e,a,z) with fixed right bracketing"). -/
def c2Shape : CombProduct := .prod (.comb 2) (.prod (.comb 2) (.comb 2))

/-- **`D = 1 + (1 + 1)`** (calibration; ledger S0.sorts; H8-14b, l. 23). -/
def c2Field : CaseSort genSignature.Base := combSort 2

/-- **`T = D × (D × D)`** (calibration; ledger S0.sorts; H8-14b, l. 23). -/
def c2Ambient : CaseSort genSignature.Base := c2Shape.sort

/-- **`0 = inl ⋆`** (calibration; ledger S0.pres; H8-14b, l. 23). -/
def c2Zero : Term signature := inlTerm unitTerm

/-- **`1 = inr(inl ⋆)`** (calibration; ledger S0.pres; H8-14b, l. 23). -/
def c2One : Term signature := inrTerm (inlTerm unitTerm)

/-- **`j = inr(inr ⋆)`, the reserved leaf** (calibration; ledger S0.pres; H8-14b, l. 23: "j=inr(inr
⋆) (excluded reserve)"). -/
def c2Reserve : Term signature := combReserved 2

/-- **`triple(e, a, z) = pair(e, pair(a, z))`** (calibration; ledger S0.pres; H8-14b, l. 23, the
fixed right bracketing). -/
def c2Triple (e a z : Term signature) : Term signature := pairTerm e (pairTerm a z)

/-- **The guard `(j, x, y)`** (calibration; ledger G1.rel; H8-14b, l. 25). -/
def c2ReserveFirst : Cylinder :=
  .prod (.fixed c2Field c2Reserve) (.prod (.wild c2Field) (.wild c2Field))

/-- **The guard `(x, j, y)`** (calibration; ledger G1.rel; H8-14b, l. 25). -/
def c2ReserveSecond : Cylinder :=
  .prod (.wild c2Field) (.prod (.fixed c2Field c2Reserve) (.wild c2Field))

/-- **The guard `(x, y, j)`** (calibration; ledger G1.rel; H8-14b, l. 25). -/
def c2ReserveThird : Cylinder :=
  .prod (.wild c2Field) (.prod (.wild c2Field) (.fixed c2Field c2Reserve))

/-- **The guard `(1, 1, x)`** (calibration; ledger G1.rel; H8-14b, l. 25; l. 26: "The fourth rejects
both z labels and reserved z"): the splitting constraint `e·a = 0`. -/
def c2Splitting : Cylinder :=
  .prod (.fixed c2Field c2One) (.prod (.fixed c2Field c2One) (.wild c2Field))

/-- **The four cylinders** (calibration; ledger G1.rel; H8-14b, ll. 24–25: "Generate exactly four
guards, with each unspecified coordinate a fresh variable of sort D"). -/
def c2Cylinders : List Cylinder := [c2ReserveFirst, c2ReserveSecond, c2ReserveThird, c2Splitting]

/-- **Their guards** (calibration; ledger G1.rel; H8-14b, l. 26: "Their tests are N_g with one
consumer and one blank each, plus the unchanged coPoints baseline"). -/
def c2Guards : GuardFamily genSignature := c2Cylinders.map Cylinder.guard

/-- **The six admitted triples** (calibration; ledger G1.rel; H8-14b, l. 23: "admitted triple iff
e,a,z∈{0,1}, e a=0"): `(0,0,0)`, `(0,0,1)`, `(0,1,0)`, `(0,1,1)`, `(1,0,0)` and `(1,0,1)`. -/
def c2Admitted : List (Term signature) :=
  [c2Triple c2Zero c2Zero c2Zero, c2Triple c2Zero c2Zero c2One, c2Triple c2Zero c2One c2Zero,
    c2Triple c2Zero c2One c2One, c2Triple c2One c2Zero c2Zero, c2Triple c2One c2Zero c2One]

/-- **The C2 fixture** (calibration, proved in `CaseTyped.NegativeGuardProofs`:
`Fixtures.fixtureC2Guards_holds`; ledger G1.rel, given S0.*; #58 record 7341973333, H8-14b,
ll. 23–28):
- `D`'s values are `0`, `1` and the reserved `j` (l. 23);
- the four guards are well-formed cylinders over `T`, and the first three are `T`'s reserve
  cylinders (ll. 24–25);
- exactly six values are admitted, H8-14b's six triples (l. 23; l. 26: "complement six of the 27
  ambient values");
- and at every site, the guarded behaviour is the biorthogonal of those six ground points (l. 26:
  "The resulting behaviour B is exactly the biorthogonal of six ground values"), their closed
  points are members, every member is `≃_c` to one of them, and the six points are pairwise not
  `≃_c` (l. 28: "exactly six observational point classes in B, one per valid triple"). The
  pairwise clause is the review of #513's addition (point 4), so that the six classes read from
  the fixture alone. -/
def fixtureC2Guards : Prop :=
  (∀ v, IsValue genSignature c2Field v ↔ v = c2Zero ∨ v = c2One ∨ v = c2Reserve) ∧
  (∀ c ∈ c2Cylinders, c.WellFormed ∧ c.sort = c2Ambient) ∧
  c2Shape.reserveCylinders = [c2ReserveFirst, c2ReserveSecond, c2ReserveThird] ∧
  c2Admitted.length = 6 ∧ c2Admitted.Nodup ∧
  (∀ v, GuardAdmitted c2Ambient c2Guards v ↔ v ∈ c2Admitted) ∧
  ∀ o : StableSite,
    (∀ Φ, guardedBehaviour c2Ambient o c2Guards Φ ↔
      membersOf (Location.single o c2Ambient) (testsOf (Location.single o c2Ambient)
        (pointsOf o fun (_ : SortCtx genSignature) v => v ∈ c2Admitted)) Φ) ∧
    (∀ v ∈ c2Admitted, guardedBehaviour c2Ambient o c2Guards (point o v)) ∧
    (∀ Φ, guardedBehaviour c2Ambient o c2Guards Φ →
      ∃ v ∈ c2Admitted, EquivC (Location.single o c2Ambient) Φ (point o v)) ∧
    c2Admitted.Pairwise fun v v' =>
      ¬ EquivC (Location.single o c2Ambient) (point o v) (point o v')

/-- **The reserve guard on one coordinate, `(j)`** (calibration; ledger G1.rel; H8-14b, l. 26:
"Fixing (e,a) gives lift behaviour on D with reserve test (j)"). -/
def c2FibreReserve : Cylinder := .fixed c2Field c2Reserve

/-- **The wildcard guard on one coordinate, `(x)`** (calibration; ledger G1.rel; H8-14b, l. 26: "if
e=a=1 also a wildcard guard at D (rejects all points)"). -/
def c2FibreWildcard : Cylinder := .wild c2Field

/-- **The fibres over a fixed `(e, a)`** (calibration, proved in `CaseTyped.NegativeGuardProofs`:
`Fixtures.fixtureC2Fibres_holds`; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14b, l. 26: "Fixing (e,a) gives lift behaviour on D with reserve test (j); if e=a=1
also a wildcard guard at D (rejects all points). Empty fibre is a polar in inhabited D, not native
empty generated sort"; l. 28: "Empty fibre has no members (typed instance set nonempty)"): on `D`,
the reserve guard `(j)` admits `0` and `1`; with the wildcard guard `(x)` as well, nothing is
admitted, and the guarded behaviour has no member at any site, although `D` is inhabited. The last
clause is the review of #513's addition (point 4): at every site, with the reserve guard alone,
`[−o(0)]` and `[−o(1)]` are members, they are not `≃_c`, and every member is `≃_c` to one of them,
so the reserve-only fibre has exactly these two observational classes. -/
def fixtureC2Fibres : Prop :=
  (∀ v, GuardAdmitted c2Field [c2FibreReserve.guard] v ↔ v = c2Zero ∨ v = c2One) ∧
  (∀ v, ¬ GuardAdmitted c2Field [c2FibreReserve.guard, c2FibreWildcard.guard] v) ∧
  (∀ (o : StableSite) (Φ : RawConstellation signature),
    ¬ guardedBehaviour c2Field o [c2FibreReserve.guard, c2FibreWildcard.guard] Φ) ∧
  ∀ o : StableSite,
    guardedBehaviour c2Field o [c2FibreReserve.guard] (point o c2Zero) ∧
    guardedBehaviour c2Field o [c2FibreReserve.guard] (point o c2One) ∧
    ¬ EquivC (Location.single o c2Field) (point o c2Zero) (point o c2One) ∧
    ∀ Φ, guardedBehaviour c2Field o [c2FibreReserve.guard] Φ →
      EquivC (Location.single o c2Field) Φ (point o c2Zero) ∨
        EquivC (Location.single o c2Field) Φ (point o c2One)

/-- **The four guards are optimal among the cylinders over `T`** (calibration, proved in
`CaseTyped.NegativeGuardProofs`: `Fixtures.fixtureC2Optimal_holds`; ledger
G1.rel, given S0.*; #58 record 7341973333, H8-14b, l. 30: "Four guards are optimal in the class of
axis-aligned cylinders over T, with coPoints baseline fixed: pick invalid witnesses (j,0,0),
(0,j,0), (0,0,j), (1,1,0). Any cylinder containing two contains (0,0,0) … Need at least four;
displayed four suffice. This does NOT claim minimal among arbitrary stellar tests, correlated term
patterns or multi-consumer tests"): every family of well-formed cylinders over `T` whose guarded
behaviour, the co-points kept, is the C2 behaviour at a site has at least four cylinders. That the
four suffice is `fixtureC2Guards`. -/
def fixtureC2Optimal : Prop :=
  ∀ (o : StableSite) (cs : List Cylinder),
    (∀ c ∈ cs, c.WellFormed ∧ c.sort = c2Ambient) →
    (∀ Φ, guardedBehaviour c2Ambient o (cs.map Cylinder.guard) Φ ↔
      guardedBehaviour c2Ambient o c2Guards Φ) →
    4 ≤ cs.length

/-! ### The well-sortedness hypothesis, and overlapping guards (the review of #513, point 1) -/

/-- **The ill-sorted guard `inl ⋆`, for the type `1`** (calibration; ledger S0.pres; the choice
"Well-sorted guard families" of this module): a closed term of no `T_1`, under the empty sort
context. -/
def illSortedGuard : SortCtx genSignature × Term signature := (fun _ => none, inlTerm unitTerm)

/-- **Without well-sortedness the guard lemma's corollary fails** (calibration, proved in
`CaseTyped.NegativeGuardProofs`: `Fixtures.fixtureIllSortedGuard_holds`; ledger
G1.rel, given S0.*; #58 record 7341973333, H8-14a, ll. 7 and 16, whose "any finite guard family G"
is read with every guard in `T_τ`; the review of #513, point 1: "an ill-sorted consumer cannot be
treated as a disjoint guard merely because there is no common value"): at `τ = 1`, the guard
`inl ⋆`
- is not a well-sorted family;
- has no closed instance in common with `⋆`, the one value of `1`, so `⋆` is admitted;
- yet at every site its test `N_g` is not an interface test at `{o : 1}`, its consumer
  `[+o(inl ⋆)]` not being typed there, so the pair is outside the universe and the point
  `[−o(⋆)]` fails `N_g`;
- and the guarded behaviour has no member at all, although a value is admitted: both
  `guardedPoints_members_iff` and the existence clause of `guardedBehaviour_members_iff` fail
  without `WellSortedFamily`. -/
def fixtureIllSortedGuard : Prop :=
  ¬ WellSortedFamily genSignature .one [illSortedGuard] ∧
  (¬ ∃ v, InstanceSet genSignature (fun _ => none) unitTerm v ∧
    InstanceSet genSignature illSortedGuard.1 illSortedGuard.2 v) ∧
  GuardAdmitted .one [illSortedGuard] unitTerm ∧
  ∀ o : StableSite,
    ¬ TestUniverse (Location.single (S := genSignature) o .one) (guardTest o illSortedGuard) ∧
    ¬ PSh (Location.single (S := genSignature) o .one) (point o unitTerm)
      (guardTest o illSortedGuard) ∧
    ∀ Φ, ¬ guardedBehaviour .one o [illSortedGuard] Φ

/-- **Two coordinates with one admitted leaf each, `(1 + 1) × (1 + 1)`** (calibration; ledger
S0.sorts): the product of two right combs `1 + 1`, each with the value `inl ⋆` and the reserved leaf
`r = inr ⋆`. -/
def overlapShape : CombProduct := .prod (.comb 1) (.comb 1)

/-- **Two overlapping guards, `(r, x)` and `(x, r)`** (calibration; ledger G1.rel): the guards of
`overlapShape`'s reserve cylinders. Both cover `(r, r)`. -/
def overlapGuards : GuardFamily genSignature := overlapShape.reserveCylinders.map Cylinder.guard

/-- **The value that both guards cover, `(r, r)`** (calibration; ledger S0.pres). -/
def overlapShared : Term signature := pairTerm (combReserved 1) (combReserved 1)

/-- **The one value that no guard covers, `(inl ⋆, inl ⋆)`** (calibration; ledger S0.pres). -/
def overlapAdmitted : Term signature := pairTerm (inlTerm unitTerm) (inlTerm unitTerm)

/-- **An overlapping family, each guard its own test** (calibration, proved in
`CaseTyped.NegativeGuardProofs`: `Fixtures.fixtureOverlappingGuards_holds`; ledger G1.rel, given
S0.*; #58 record 7341973333, H8-14a, l. 19: "No requirement of pairwise disjoint guard tests; each
separate N_g is tested, not concatenated into a multi-guard constellation. This is essential to
avoid #502 ill-split collapse"; record 7342327667, H8-15a, l. 7: "Do NOT concatenate these tests
into a single multi-consumer constellation: overlapping guards are allowed"; the review of #513,
point 1): at `(1 + 1) × (1 + 1)`, the guards `(r, x)` and `(x, r)`
- are a well-sorted family, both cover `(r, r)`, and they are not a disjoint family;
- admit exactly `(inl ⋆, inl ⋆)`;
- and at every site, the one test that puts their two consumers beside a blank star is passed by
  no constellation, since its split's guards unify and no pair with it is in the universe; while,
  each `N_g` being a test on its own, the closed point of the admitted value is a member of the
  guarded behaviour, and every member is `≃_c` to it. -/
def fixtureOverlappingGuards : Prop :=
  WellSortedFamily genSignature overlapShape.sort overlapGuards ∧
  (∀ g ∈ overlapGuards, InstanceSet genSignature g.1 g.2 overlapShared) ∧
  ¬ DisjointFamily genSignature overlapGuards ∧
  (∀ v, GuardAdmitted overlapShape.sort overlapGuards v ↔ v = overlapAdmitted) ∧
  ∀ o : StableSite,
    (∀ Φ, ¬ PSh (Location.single o overlapShape.sort) Φ
      ((familyConsumers o overlapGuards).disjointUnion (blanks 1))) ∧
    guardedBehaviour overlapShape.sort o overlapGuards (point o overlapAdmitted) ∧
    ∀ Φ, guardedBehaviour overlapShape.sort o overlapGuards Φ →
      EquivC (Location.single o overlapShape.sort) Φ (point o overlapAdmitted)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
