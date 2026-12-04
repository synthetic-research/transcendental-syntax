import Experiments.CaseTyped.ContextualSufficiencyFull

/-!
# R_c⁺: positive B1.5 at the typed points against splits, the mixed class, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states the step that the retrospective review of
#571 (review 7409005871), next work item 1, sets: "Test the missing mixed class: a
variable-containing typed input p against a genuine exhaustive disjoint split G. Do not simply
combine the existing two census proofs." #570 took a closed point against a split
(`ContextualSufficiencyFull.splitCensus`), #571 a typed point against `∅` or `ε`
(`ContextualSufficiencyFull.varPointCensus`); a typed point against a split is in neither class.
It is a statement-first specification: every target and every fixture is a `def … : Prop`, stated
before any proof. The proofs are in `CaseTyped.ContextualSufficiencyMixedProofs`, the fixtures' in
`CaseTyped.ContextualSufficiencyMixedCalibration`, which nothing imports; each docstring names its
proof. Every declaration here is in the namespace `ContextualSufficiencyMixed`. **Status: all ten
statements are proved as stated, and none was found false: the eight general statements,
`mixedTestAdmissible`, `mixedContains`, `mixedPoleConstant`, `jointForkSemantic`,
`jointForkClosed`, `mixedCensus`, `mixedMultiplicityAt` and `mixedMultiplicity`, in
`CaseTyped.ContextualSufficiencyMixedProofs`, and the two fixtures, `genericPointForks` and
`jointlyIncompatible`, in `CaseTyped.ContextualSufficiencyMixedCalibration`; each docstring names
its proof. The module's code has not changed since the commit that stated it.**

**The fragment** is #564's: list presentations `l = [(g₀, t₀), …]` whose constellation
`caseStars l` is a case-defined arrow `A → B` between generated types (`InFragment`). **The
observations** are ES2022's raw ones, as #557, #561, #564 and #570 state them: the classes of the
ray-injective execution of the union `caseStars l ⊎ X` for a selection of both boundary sites'
colours (`Classes`, `OnStars`), their entries (`rayInjectiveExecution`) and class multiplicity
(`AgreeMultiplicity`). They are not the regime's pole `P_sh`, which every arrow of the fragment
passes at every test of the class (`mixedPoleConstant`), so it separates nothing here.

**1. The test class** (`MixedTestClass`): #570's `splitTest p G`, `[−i(p)] ⊎ (H ⊎ ∅)`, with `p` a
term of `T_A` under a context `Δ`, possibly with variables, and `H` the consumers of an exhaustive
disjoint split `G` at `B` (`IsSplit`). Each is a test of `⊢ A^⊥, B` (`mixedTestAdmissible`):
`[−i(p)]` is a member of `⟦A⟧` (`typeMembers`), the split's consumers are a co-point of `B` (G2′'s
(⇐), `coPoints_of_shape`), and `arrowSequentTests` joins them. The class contains #570's split
tests, a closed value being a term of `T_A` under every context, and #571's typed points against
`ε`, `ε` being the split `[(x : B)]` (`mixedContains`).

**2. Joint forks and their semantic index** (`JointFork`, `ForkMeets`, `jointForkSemantic`). At a
typed point the matched star `k` and the consumer `s` make a correct fork `point – k – s` exactly
when `gₖ = p` and `tₖ = hₛ` have one solution together: a substitution `σ` of the star's variables,
shared by its guard and its output, `ρ` of the point's and `τ` of the consumer's, the three kept
apart (`JointFork`). Two independent matches, `gₖ ~ p` and `tₖ ~ hₛ`, do not suffice: the output's
instance must be the one that the point's instance forces. Under the sorted common-instance
hypotheses (the arrow in the fragment, `p ∈ T_A`, the split well-sorted), a joint fork at `(k, s)`
exists exactly when `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧` is nonempty (`ForkMeets`, `jointForkSemantic`), #570's
`exists_commonInstance` and `outputMeetsSemantic` showing the pattern: the sorted grounding of a
joint solution gives one closed instance of the three. At a closed point the joint forks are #570's
matched pair (`jointForkClosed`).

**3. The census at the mixed tests** (`mixedCensusAt`, `mixedCensus`). A star of the arrow has one
`+i` ray and one `−o` ray, the point one `−i` ray and each consumer one `+o` ray, so a diagram is a
path `point – k – s` or a part of one, and the point may be copied, one copy in each class. The
classes are indexed by a type, `MixedIndex`, so that no decision of unifiability is needed:
- *a fork* for each jointly compatible pair `(k, s)` (`ForkIndex`): `[2k, 1, 8s + 3]` with two
  edges, closed, with entry `[]`; with the point copied as needed, one copy in each fork;
- *a leg* for each unmatched star `j` and each consumer `s` that its output meets (#570's
  `LegIndex`, at `p`): `[2j, 8s + 3]` with one edge, its entry the guard ray `[+i(gⱼσ)]` for a
  principal unifier `σ` of `tⱼ` and `hₛ`;
- *a lone consumer* for each consumer that no output meets (#570's `LoneIndex`): `[8s + 3]` alone,
  its entry its own ray.

Each matched star has some joint fork, so every matched star and the point lie in a class. *What
creates no class*: a matched star `k` and a consumer `s` that its output meets, with no joint
solution. Their fork `point – k – s` is saturated but not correct, and `k – s` without the point is
not saturated, its guard being linkable to the point: "Structural saturation is not correctness; an
individually linkable but jointly inconsistent fork must not create a leg." So no class has both
`k` and `s`, and a consumer that only such pairs reach lies in no class.

**4. Calibration** (`genericPointForks`, `jointlyIncompatible`), the review's two checks: "Check the
generic point at the one-star identity 2→2 against the discrete split (two correct forks, not one
class per star), and a matched star with individually compatible but jointly incompatible output
consumer."
- *The generic point* `x : 2` at the one-star identity `[(x, x)]` against the discrete split
  `[+o(inl ⋆)] + [+o(inr ⋆)]`: two fork classes, one star, the point copied into both.
- *The point* `inl y`, `y : 1`, at `[(x, x)]` against the discrete split: one fork, with the
  consumer `inl ⋆`. The output `x` meets the consumer `inr ⋆` and the guard `x` meets `inl y`, each
  alone, but `x = inl y` and `x = inr ⋆` have no joint solution: `inr ⋆` lies in no class.

**5. Class multiplicity over the mixed class** (`mixedMultiplicityAt`, `mixedMultiplicity`). By the
census the count is `#{(k, s) : ⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧ ≠ ∅} + #{(j, s) : ⟦p⟧ ∩ ⟦gⱼ⟧ = ∅,
f⟦gⱼ⟧ ∩ ⟦hₛ⟧ ≠ ∅} + #{s : f⟦A⟧ ∩ ⟦hₛ⟧ = ∅}`, which reads the blocks, the function and the
instances of `p` only. So the guarded partition, the function with the guard partition, meets
B1.5's contract for class multiplicity over the mixed class, and so do the guarded incidence and the
sharing, which refine it. "Minimum" is not claimed here.

**Which test class, which observation, which fragment.** Each statement names them. The test class
is `MixedTestClass`, a selected subfamily of B18's tests: the typed points against the exhaustive
disjoint splits in G2′'s normal form, not a test only `~E` to one of these, and not `∅`.
Extensional equality stays the equality for functional substitution (`≃_c`); the raw execution and
its provenance keep their own equality, the agreement of each observation.

**Source contract.**
- The review of #571 (review 7409005871), next work item 1: "For each guard g_k and consumer h_s,
  the correct fork requires a *joint* solution of g_k=p and t_k=h_s in the shared case-star scope,
  not independent matches. A candidate semantic index for forks is the nonempty intersection of the
  input point's instance set, the guard block, and the inverse image under the function of the
  consumer block. Under the sorted common-instance hypotheses, prove the equivalence, then enumerate
  all correct saturated classes: jointly compatible forks at matched stars, legs at unmatched stars,
  lone consumers with no output partner. Structural saturation is not correctness; an individually
  linkable but jointly inconsistent fork must not create a leg." And: "This is a proposed
  extension, not a theorem verified by #571."
- #58's B1.5: "Specify a source-qualified open-interface abstraction `I`, an actual
  composition/context operation, and a class of **admissible external tests** `T`. For each
  selected observation `O` … test the falsifiable contract `I(Φ)=I(Ψ) ⇒ ∀ T, O(Φ ⊎ T)=O(Ψ ⊎ T)`."
- #570's specification, none changed (`CaseTyped.ContextualSufficiencyFull`): `IsSplit`,
  `splitTest`, `SplitTestClass`, `OutputMeets`, `SplitLink`, `MatchedPair`, `LegIndex`,
  `LoneIndex`, `PrincipalUnifier` and `consumerEntry` (ll. 241, 249, 255, 282, 288, 295, 302, 306,
  317 and 324); the fixtures `discreteTwo` and `idTwo` (ll. 446 and 467).
- #564's, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `caseStars`, `InFragment`,
  `inputTest`, `SequentTestAt`, `MatchesAt`, `guardEntry`, `functionOf`, `blockOf`,
  `guardedPartition`, `guardedIncidence`, `sharing` and `FragmentContract` (ll. 323, 327, 333, 364,
  378, 384, 437, 531, 545, 557, 570, 578 and 598).
- #557's and #561's, none changed: `Classes`, `OnStars` and `AgreeMultiplicity`
  (`CaseTyped.ConstantSplitCensus`, ll. 251, 258 and 486); `MatchesBoth`
  (`CaseTyped.BoundaryTestCensus`, l. 221).
- The regime's, none changed: `InT`, `IsValue` and `InstanceSet` (`CaseTyped.Sorts`, ll. 382, 357
  and 392); `GuardFamily` and `WellSortedFamily` (`CaseTyped.Patterns`, ll. 63 and 66); `PSh`
  (`CaseTyped.Shadows`, l. 325); `arrowLocation` (`CaseTyped.Behaviours`, l. 204); `arrowTyping`
  (`CaseTyped.Targets`, l. 993); `HMGU` (`CaseTyped.Execution`, l. 267). The execution is the
  library's ray-injective execution of ES2022 Def 2.27 of the union `⊎` (ES2022 Notation 2.10,
  Def 5.1).

**What is not claimed.**
- Any proof here: every statement is a `Prop`.
- *Tests beyond the mixed class*: a typed point against `∅`, a test only `~E` to a mixed test, and
  selections that miss a boundary colour are not stated; nothing is transported through `~E`.
- *A combination of #570's and #571's censuses*: the forks are read off joint solutions, not off
  two independent matches.
- *A kernel, or a minimum among the stated maps*, for class multiplicity over the mixed class: only
  that the guarded partition, and the maps that refine it, meet the contract.
- *Entries, `⊥1`, `⊥R` or `⊥fin` over the mixed class* beyond the census's entries.
- No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types.
  No universal property at the raw observation.
- A change to any definition or statement: Gate 0, the targets, `OrthogonalOne`, `coPoints`,
  `EquivC`, `CaseArrow`, and the statements of #557 to #572 are as they were.

**Choices made here.**
- *The mixed tests are #570's `splitTest`*, in B18's shape `P ⊎ (H ⊎ ∅)`, the consumer `s` at
  `8s + 3`, so that #570's links and legs read them unchanged.
- *A joint fork is stated by three substitutions* (`JointFork`): the star's, shared by its guard and
  its output, the point's and the consumer's, so that the point's, the star's and the consumer's
  variables are kept apart, as the diagram's scopes keep them.
- *The semantic index is stated through instance sets* (`ForkMeets`): `⟦p⟧` under the point's
  context, `gₖ`'s block (`blockOf`), the function (`functionOf`) and `⟦hₛ⟧` under the guard's.
- *The classes are indexed by a type* (`MixedIndex`), the forks before #570's legs and lone
  consumers, so that no decision of unifiability is needed.
- *What creates no class is stated on the stars of the classes* (`OnStars`): no class is on a list
  with both `2k` and `8s + 3`, or with `8s + 3`.
- *The fixtures are #570's* `idTwo` and `discreteTwo`, with the points `x` and `inl y` inline.
- *`HMGU` is a hypothesis* of the clauses that read an entry, as in #557, #561, #564 and #570.

**Choice.** As in #557, #561, #564 and #570, the library's class carrier depends on
`Classical.choice`, through its correctness, and so do the observations and `rayInjectiveExecution`:
every declaration here that mentions a class, an entry or an observation depends on it, six as the
axiom probe reports: `mixedCensusAt`, `mixedCensus`, `genericPointForks`, `jointlyIncompatible`,
`mixedMultiplicityAt` and `mixedMultiplicity`. The test class, the joint forks, their semantic
index, the indices and the other statements rest on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support, lean targets, as a statement
module's definitions are: `MixedTestClass` (S0.sequent); `JointFork`, `ForkMeets`, `ForkIndex`,
`MixedIndex` and `mixedCensusAt` (S0.exec). Generated, each stated here and proved, its proof
`X_holds` in `CaseTyped.ContextualSufficiencyMixedProofs`: `mixedTestAdmissible`, `mixedContains`
and `mixedPoleConstant` (G0.roles, given S0.*); `jointForkSemantic`, `jointForkClosed`,
`mixedMultiplicityAt` and `mixedMultiplicity` (G1.eqc, given S0.*); `mixedCensus` (G1.eqc, given
S0.* and L.hMGU). Calibration, proved, its proof `X_holds` in
`CaseTyped.ContextualSufficiencyMixedCalibration`: `genericPointForks` and `jointlyIncompatible`
(G1.eqc, given S0.* and L.hMGU).

**Imports.** `CaseTyped.ContextualSufficiencyFull`, for #570's split tests, links, legs, lone
consumers and fixtures, and through it #564's fragment, interfaces and contract, #557's and #561's
carrier and agreements, the regime's definitions and `TranscendentalSyntax.Orthogonality`. No proof
module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyMixed

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull

/-! ## 1. The test class -/

/-- **The mixed tests at `A → B`** (support; ledger S0.sequent): #570's `splitTest p G`,
`[−i(p)] ⊎ (H ⊎ ∅)`, with `p` a term of `T_A` under a context `Δ`, possibly with variables, and
`H` the consumers of an exhaustive disjoint split `G` at `B`. In the union with an arrow, the point
is at `1` and the consumer `s` at `8s + 3`. -/
def MixedTestClass (A B : CaseSort genSignature.Base) (X : RawConstellation signature) : Prop :=
  ∃ (Δ : SortCtx genSignature) (p : Term signature) (G : GuardFamily genSignature),
    InT genSignature Δ A p ∧ IsSplit B G ∧ X = splitTest p G

/-- **Every mixed test is a test of the sequent** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `mixedTestAdmissible_holds`; ledger G0.roles, given
S0.*): `[−i(p)]`, `p ∈ T_A`, is a member of `⟦A⟧` (`typeMembers`), and an exhaustive disjoint
split's consumers are a co-point of `B` (G2′'s (⇐), `coPoints_of_shape`), so `[−i(p)] ⊎ (H ⊎ ∅)`
is a test of `⊢ A^⊥, B` by `arrowSequentTests`. -/
def mixedTestAdmissible : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (X : RawConstellation signature), MixedTestClass A B X →
    SequentTestAt A B X

/-- **The mixed class contains #570's split tests and #571's typed points against `ε`** (generated,
proved in `CaseTyped.ContextualSufficiencyMixedProofs`: `mixedContains_holds`; ledger G0.roles,
given S0.*): a closed value of `A` is a term of `T_A` under every context; and `ε = [+o(x)]` is the
consumer of the split `[(x : B)]`, with one guard, well-sorted, disjoint and exhaustive. -/
def mixedContains : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (X : RawConstellation signature),
    (SplitTestClass A B X → MixedTestClass A B X) ∧
      ((∃ (Δ : SortCtx genSignature) (p : Term signature),
          InT genSignature Δ A p ∧ X = inputTest p true) → MixedTestClass A B X)

/-- **The regime's pole separates nothing at the mixed tests** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `mixedPoleConstant_holds`; ledger G0.roles, given
S0.*): every arrow of the fragment passes every mixed test under `P_sh`, being a member of the
sequent and the test a test of it. So the raw observations below are kept apart from `P_sh`. -/
def mixedPoleConstant : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ X, MixedTestClass A B X → PSh (arrowLocation (arrowTyping A B) 0 1) (caseStars l) X

/-! ## 2. Joint forks and their semantic index -/

/-- **A joint fork at `(k, s)`** (support; ledger S0.exec): one solution of `gₖ = p` and `tₖ = hₛ`
together, `σ` on the star's variables, shared by its guard and its output, `ρ` on the point's and
`τ` on the consumer's, the three kept apart. It is what a correct fork `point – k – s` solves; two
independent matches, `gₖ ~ p` and `tₖ ~ hₛ`, are not one. -/
def JointFork (l : Cases) (p : Term signature) (G : GuardFamily genSignature) (k s : Nat) : Prop :=
  ∃ q h, l[k]? = some q ∧ G[s]? = some h ∧
    ∃ σ ρ τ : Nat → Term signature,
      Term.subst σ q.1 = Term.subst ρ p ∧ Term.subst σ q.2 = Term.subst τ h.2

/-- **The semantic index of a fork, `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧ ≠ ∅`** (support; ledger S0.exec): a closed
value `v` that is an instance of `p` under `Δ` and of the guard `gₖ`, whose image `w` under the
function is an instance of the consumer's guard `hₛ` under its own context. -/
def ForkMeets (A B : CaseSort genSignature.Base) (l : Cases) (Δ : SortCtx genSignature)
    (p : Term signature) (G : GuardFamily genSignature) (k s : Nat) : Prop :=
  ∃ q h, l[k]? = some q ∧ G[s]? = some h ∧
    ∃ v w, InstanceSet genSignature Δ p v ∧ blockOf A q.1 v ∧ functionOf A B l v w ∧
      InstanceSet genSignature h.1 h.2 w

/-- **A joint fork exists exactly when `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧` is nonempty** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `jointForkSemantic_holds`; ledger G1.eqc, given S0.*;
the review of #571: "Under the sorted common-instance hypotheses, prove the equivalence"): for an
arrow of the fragment at `A → B`, a typed point `p ∈ T_A` under `Δ` and a well-sorted family at `B`,
`JointFork l p G k s ↔ ForkMeets A B l Δ p G k s`. *By hand:* the sorted groundings of the three
halves of a joint solution (`SortOracle.subst_sortedGrounding_of_inT`) send `gₖ` and `p` to one
closed value `v`, and `tₖ` and `hₛ` to one closed value, which is `f v`, the case being
determinate; conversely the guard's matcher of `v` and the instantiations of `p` to `v` and of
`hₛ` to `f v` are a joint solution. -/
def jointForkSemantic : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ (Δ : SortCtx genSignature) (p : Term signature), InT genSignature Δ A p →
      ∀ G, WellSortedFamily genSignature B G →
        ∀ k s, JointFork l p G k s ↔ ForkMeets A B l Δ p G k s

/-- **At a closed point the joint forks are #570's matched pair** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `jointForkClosed_holds`; ledger G1.eqc, given S0.*):
for any presentation and any family, at a closed `c`, `JointFork l c G k s ↔ MatchedPair l c G k s`.
*By hand:* `ρc = c`, so the joint solution's `σ` sends `gₖ` to `c`, and `tₖσ` unifies with `hₛ`;
conversely a unifier of `tₖσ` and `hₛ`, composed with `σ`, is the star's half of a joint
solution. -/
def jointForkClosed : Prop :=
  ∀ (l : Cases) (c : Term signature) (G : GuardFamily genSignature), Term.Ground c →
    ∀ k s, JointFork l c G k s ↔ MatchedPair l c G k s

/-! ## 3. The census at the mixed tests -/

/-- **The forks at a mixed test** (support; ledger S0.exec): the jointly compatible pairs of a star
and a consumer. -/
abbrev ForkIndex (l : Cases) (p : Term signature) (G : GuardFamily genSignature) : Type :=
  {q : Nat × Nat // JointFork l p G q.1 q.2}

/-- **The index of the classes at a mixed test** (support; ledger S0.exec): the forks, then #570's
legs (`LegIndex`, at the point `p`: the unmatched stars and the consumers their outputs meet) and
lone consumers (`LoneIndex`). A type, not a number, so that no decision of unifiability is
needed. -/
abbrev MixedIndex (l : Cases) (p : Term signature) (G : GuardFamily genSignature) : Type :=
  ForkIndex l p G ⊕ (LegIndex l p G ⊕ LoneIndex l G)

/-- **The census against `[−i(p)] ⊎ (H ⊎ ∅)`, `p` a typed point** (support; ledger S0.exec): the
body of `mixedCensus`.
- *the match*: some star matches `p`, and every matched star has a joint fork with some consumer;
- for every selection of both boundary sites' colours in both polarities:
  - *the links* (the selected colours): exactly #570's split links at `p`, in either orientation;
  - *the classes* (class multiplicity): one class `cls i` for each index `i : MixedIndex`,
    distinct, and no other;
  - *a fork* `(k, s)`: `[2k, 1, 8s + 3]` with two edges, closed, with entry `[]`, the point copied
    into each fork;
  - *a leg* `(j, s)`: `[2j, 8s + 3]` with one edge, its entry the guard ray `[+i(gⱼσ)]` for a
    principal unifier `σ` of `tⱼ` and `hₛ`;
  - *a lone consumer* `s`: `[8s + 3]` alone, its entry its own ray `[+o(hₛ)]`;
  - *what creates no class*: a matched star `k` and a consumer `s` that its output meets, with no
    joint fork: no class is on a list with both; and a consumer that only such pairs reach is on no
    class's list. -/
def mixedCensusAt (l : Cases) (p : Term signature) (G : GuardFamily genSignature) : Prop :=
  (∃ k, MatchesAt l p k) ∧ (∀ k, MatchesAt l p k → ∃ s, JointFork l p G k s) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      (∀ a b, ((caseStars l).disjointUnion (splitTest p G)).LinkedRefs Asel a b ↔
        SplitLink l p G a b ∨ SplitLink l p G b a) ∧
      ∃ cls : MixedIndex l p G → Classes Asel (caseStars l) (splitTest p G),
        (∀ d, ∃ i, d = cls i) ∧ (∀ i i', cls i = cls i' → i = i') ∧
        (∀ q : ForkIndex l p G,
          OnStars (cls (Sum.inl q)) [2 * q.1.1, 1, 8 * q.1.2 + 3] 2 ∧
            ∀ hMGU : HMGU,
              rayInjectiveExecution hMGU (cls (Sum.inl q)) = UnorderedAlphaStar.empty) ∧
        (∀ q : LegIndex l p G,
          OnStars (cls (Sum.inr (Sum.inl q))) [2 * q.1.1, 8 * q.1.2 + 3] 1 ∧
            ∀ hMGU : HMGU, ∃ r h σ ρ, l[q.1.1]? = some r ∧ G[q.1.2]? = some h ∧
              PrincipalUnifier r.2 h.2 σ ρ ∧
              rayInjectiveExecution hMGU (cls (Sum.inr (Sum.inl q))) =
                guardEntry (Term.subst σ r.1)) ∧
        (∀ s : LoneIndex l G,
          OnStars (cls (Sum.inr (Sum.inr s))) [8 * s.1 + 3] 0 ∧
            ∀ hMGU : HMGU, ∃ h, G[s.1]? = some h ∧
              rayInjectiveExecution hMGU (cls (Sum.inr (Sum.inr s))) = consumerEntry h.2) ∧
        (∀ k s, MatchesAt l p k → OutputMeets l G k s → ¬ JointFork l p G k s →
          ∀ (d : Classes Asel (caseStars l) (splitTest p G)) (L : List Nat) (m : Nat),
            OnStars d L m → 2 * k ∈ L → 8 * s + 3 ∉ L) ∧
        ∀ s, (∃ k, OutputMeets l G k s) →
          (∀ k, OutputMeets l G k s → MatchesAt l p k ∧ ¬ JointFork l p G k s) →
          ∀ (d : Classes Asel (caseStars l) (splitTest p G)) (L : List Nat) (m : Nat),
            OnStars d L m → 8 * s + 3 ∉ L

/-- **The census at the mixed tests** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `mixedCensus_holds`; ledger G1.eqc, given S0.* and
L.hMGU; the review of #571: "enumerate all correct saturated classes: jointly compatible forks at
matched stars, legs at unmatched stars, lone consumers with no output partner"): for every arrow `l`
of the fragment at `A → B`, every typed point `p` of `A` under `Δ` and every exhaustive disjoint
split `G` at `B`, `mixedCensusAt l p G`.

*By hand.* A diagram is a path `point – k – s` or a part of one. A saturated diagram with a matched
star `k` has its guard linked to a copy of the point, `gₖ` being linkable to it, and its output to
some consumer `s` that it meets; it is correct exactly when one solution solves both links, the
star's variables shared: a joint fork. A saturated diagram with an unmatched star `j` links its
output to some `s` that it meets, and its guard stays free: the leg, correct by the unifier. The
point lies only in classes with a matched star; a consumer that some output meets lies only in
classes with that star; one that none meets is a class alone. Every matched star has a joint fork:
`p` and `gₖ` share a closed instance `v`, whose image `f v` some guard of the split covers. The
labels tell the classes apart. -/
def mixedCensus : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    ∀ (Δ : SortCtx genSignature) (p : Term signature), InT genSignature Δ A p →
      ∀ G, IsSplit B G → mixedCensusAt l p G

/-! ## 4. The fixtures: the review's two checks -/

/-- **The generic point at the one-star identity of `2` against the discrete split: two forks**
(calibration, proved in `CaseTyped.ContextualSufficiencyMixedCalibration`:
`genericPointForks_holds`; ledger G1.eqc, given S0.* and L.hMGU; the review of #571: "Check the
generic point at the one-star identity 2→2 against the discrete split (two correct forks, not one
class per star)"): `[(x, x)]` is an arrow `2 → 2` of the fragment with one star, the discrete split
of `2` is an exhaustive disjoint split, and `[−i(x)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`, `x : 2`,
is a mixed test; the joint forks are the star with each consumer; and for every selection of both
boundary sites' colours there are two classes, each a fork of the star with the point and one
consumer. *By hand:* `x = x` and `x = inl ⋆`, and `x = x` and `x = inr ⋆`, each have a joint
solution; the star is matched, so it has no leg, and both consumers are met, so none is lone. -/
def genericPointForks : Prop :=
  InFragment Fixtures.two Fixtures.two idTwo ∧ IsSplit Fixtures.two discreteTwo ∧
    MixedTestClass Fixtures.two Fixtures.two (splitTest X discreteTwo) ∧ idTwo.length = 1 ∧
    (∀ k s, JointFork idTwo X discreteTwo k s ↔ k = 0 ∧ (s = 0 ∨ s = 1)) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      Nonempty (IndexBijection
        (Classes Asel (caseStars idTwo) (splitTest X discreteTwo)) (Fin 2)) ∧
      ∀ d : Classes Asel (caseStars idTwo) (splitTest X discreteTwo),
        OnStars d [0, 1, 3] 2 ∨ OnStars d [0, 1, 11] 2

/-- **A matched star with an individually compatible but jointly incompatible consumer**
(calibration, proved in `CaseTyped.ContextualSufficiencyMixedCalibration`:
`jointlyIncompatible_holds`; ledger G1.eqc, given S0.* and L.hMGU; the review of #571: "a matched
star with individually compatible but jointly incompatible output consumer"): at `[(x, x)]` on `2`
and the point `inl y`, `y : 1`, against the discrete split, the star matches the point and its
output meets the consumer `inr ⋆`, but `x = inl y` and `x = inr ⋆` have no joint solution; the only
joint fork is the star with `inl ⋆`; and for every selection of both boundary sites' colours there
is one class, the fork with `inl ⋆`, and the consumer `inr ⋆`, at `11`, lies in no class. -/
def jointlyIncompatible : Prop :=
  InFragment Fixtures.two Fixtures.two idTwo ∧ IsSplit Fixtures.two discreteTwo ∧
    MixedTestClass Fixtures.two Fixtures.two (splitTest (inlTerm X) discreteTwo) ∧
    MatchesAt idTwo (inlTerm X) 0 ∧ OutputMeets idTwo discreteTwo 0 1 ∧
    ¬ JointFork idTwo (inlTerm X) discreteTwo 0 1 ∧
    (∀ k s, JointFork idTwo (inlTerm X) discreteTwo k s ↔ k = 0 ∧ s = 0) ∧
    ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
      Nonempty (IndexBijection
        (Classes Asel (caseStars idTwo) (splitTest (inlTerm X) discreteTwo)) (Fin 1)) ∧
      (∀ d : Classes Asel (caseStars idTwo) (splitTest (inlTerm X) discreteTwo),
        OnStars d [0, 1, 3] 2) ∧
      ∀ (d : Classes Asel (caseStars idTwo) (splitTest (inlTerm X) discreteTwo)) (L : List Nat)
        (m : Nat), OnStars d L m → 11 ∉ L

/-! ## 5. Class multiplicity over the mixed class -/

/-- **Class multiplicity at a mixed test: the index of the classes** (generated, proved in
`CaseTyped.ContextualSufficiencyMixedProofs`: `mixedMultiplicityAt_holds`; ledger G1.eqc, given
S0.*): two arrows of the fragment have equally many classes against a mixed test exactly when
their indices `MixedIndex` are in bijection. *By hand:* `mixedCensus`. -/
def mixedMultiplicityAt : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    ∀ l l', InFragment A B l → InFragment A B l' →
      ∀ (Δ : SortCtx genSignature) (p : Term signature) (G : GuardFamily genSignature),
        InT genSignature Δ A p → IsSplit B G →
        (AgreeMultiplicity Asel (caseStars l) (caseStars l') (splitTest p G) ↔
          Nonempty (IndexBijection (MixedIndex l p G) (MixedIndex l' p G)))

/-- **Class multiplicity over the mixed class: the guarded partition, and the stated maps that
refine it** (generated, proved in `CaseTyped.ContextualSufficiencyMixedProofs`:
`mixedMultiplicity_holds`; ledger G1.eqc, given S0.*): the guarded partition meets B1.5's contract
for class multiplicity over `MixedTestClass`, and so do the guarded incidence and the sharing, each
of which refines it on the fragment (#570's `splitMultiplicityStated`). *By hand:* one guarded
partition gives a bijection of the stars keeping their blocks; it keeps the joint forks, a joint
fork being `⟦p⟧ ∩ ⟦gₖ⟧ ∩ f⁻¹⟦hₛ⟧ ≠ ∅` (`jointForkSemantic`), the matched stars, a match being
`⟦p⟧ ∩ ⟦gₖ⟧ ≠ ∅`, and which consumers each output meets (`outputMeetsSemantic`), so it gives a
bijection of the indices. The count reads the blocks, the function and the instances of `p` only.
-/
def mixedMultiplicity : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (Asel : Bool → Nat → Prop), MatchesBoth Asel →
    FragmentContract A B (guardedPartition A B) (MixedTestClass A B) (AgreeMultiplicity Asel) ∧
      FragmentContract A B (guardedIncidence A B) (MixedTestClass A B)
        (AgreeMultiplicity Asel) ∧
      FragmentContract A B sharing (MixedTestClass A B) (AgreeMultiplicity Asel)

end ContextualSufficiencyMixed

end TranscendentalSyntax.MLL.CaseTyped
