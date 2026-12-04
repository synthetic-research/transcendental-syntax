import Experiments.CaseTyped.ContextualCuts

/-!
# R_c⁺: the sharing under actual cut, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense (role
X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. #571 proves that the sharing, the stars up to renaming, meets
B1.5's contract for entry support and `⊥1` on sets of entries over `SplitOrVarPointTestClass`
(`splitOrVarPointEntries`), through equivalent presentations (`presentationEquivalent_of_sharing`);
#572 reads every composite of two arrows of the fragment through its presentations
(`compositeStars`), and proves that the direct-test kernels of the entries are no congruence for
composition (`entryCutSeparator`). This module states the next step, the review of #572
(6187045648), next research item 3: "For entries, investigate sharing as a compositional sufficient
invariant via presentation equivalence and actual-cut transport; check that equality of the set of
star variants really supplies an occurrence bijection on InFragment (nonempty disjoint guards should
exclude duplicate cases). Then either prove or refute the stronger congruence, with representative
invariance and the existing variable-point separators." It is a statement-first specification:
every target and every fixture is a `def … : Prop`, stated before any proof. The proofs are in
`CaseTyped.ContextualSharingProofs`, the fixtures' in `CaseTyped.ContextualSharingCalibration`,
which nothing imports. Every declaration here is in the namespace `ContextualSharing`. **Status:
all nine statements are proved as stated, and none was found false: `distinctVariants`,
`sharingBridge`, `presentsSharing`, `sharingCongruence`, `compositesEquivalent` and
`compositeEntries`, in `CaseTyped.ContextualSharingProofs`, and `duplicatesOffFragment`,
`entryCutSharing` and `varPointSeparatorsSharing`, in `CaseTyped.ContextualSharingCalibration`;
each docstring names its proof. So the stronger congruence that the review asks to prove or refute
holds.** The module's code has not changed since the commit that stated it.

**What the sharing is.** `sharing l` is the set of the stars `[+i(gₖ), −o(tₖ)]` of `l` up to
renaming and reindexing of their rays. On the fragment it is the constellation up to the library's
identity of constellations, the equivalence of presentations (`sharingBridge`): as the review of
#571 (7409005871) puts it, "sharing recovers the original constellation up to its library identity.
It is not a compressed interface and must not be counted as a positive solution to the nontrivial
interface problem." Its congruence below says that the actual cut respects that identity on the
fragment; it compresses nothing.

**The composition is an actual execution**, as in #572: a composite of `l : A → B` and `m : B → C`
is every execution of the wired cut of `caseStars l` against `caseStars m` (`CompositeExecution`),
at every cut atom and every relocation, read through every one of its presentations (`Presents`).
Existence is #572's `compositeStars`, under `HMGU`; nothing here asserts it again, so no statement
here takes `HMGU` but the one that reads entries.

**What it states.**
- *1. The sharing and presentation equivalence*:
  - *no duplicate variants* (`distinctVariants`): in the fragment every block is nonempty and two
    blocks at distinct positions are disjoint, so two stars at distinct positions are never variants
    of one another;
  - *the bridge, both ways* (`sharingBridge`): two arrows of the fragment have one sharing exactly
    when their constellations are equivalent presentations. #571's
    `presentationEquivalent_of_sharing` is the direction (⇒): it builds the occurrence bijection
    from the two inclusions of the sets of star variants, which are mutually inverse because no
    star of an arrow of the fragment is a variant of another (`distinctVariants`). The direction
    (⇐) holds for every two lists;
  - *representative invariance* (`presentsSharing`): every two presentations of one raw
    constellation, every composite's included, have one sharing.
- *2. The congruence* (`sharingCongruence`, `compositesEquivalent`): arrows `l, l' : A → B` with one
  sharing and `m, m' : B → C` with one sharing have composites, at every cut atom, execution and
  relocation, whose presentations all have one sharing; so the composites themselves are equivalent
  presentations, the actual-cut transport.
- *3. The entries after one composition* (`compositeEntries`): so at every test of
  `SplitOrVarPointTestClass A C`, every selection of both boundary sites' colours and every `hMGU`,
  the composites and every presentation of them agree in entry support and in `⊥1` on sets of
  entries, through #571's `splitOrVarPointEntries`. One composition step only: a chained form, for
  finite sequences of cuts, follows the same way, the composites being again arrows of the fragment
  (`compositeStars`), but is not stated here.
- *4. Calibration*:
  - *the bridge needs the fragment* (`duplicatesOffFragment`): off the fragment, `[(x, x), (x, x)]`
    and `[(x, x)]` at `1 → 1` have one sharing, and their constellations are not equivalent
    presentations, one occurrence against two;
  - *the sharing is finer than the entry kernels before the cut* (`entryCutSharing`): #572's
    `entryCutSeparator` pair, `[(x, x)]` and `[(⋆, ⋆)]` at `1 → 1`, agree in both entry kernels and
    have different sharings, and so do their composites after `h`; so the sharing's congruence does
    not contradict that separator;
  - *#571's variable-point separators still apply, unchanged* (`varPointSeparatorsSharing`): the
    pairs of `varPointEntriesSeparator` and `varPointOneSeparator` have different sharings, so they
    separate the guarded incidence and the guarded partition without contradicting the sharing's
    sufficiency or its congruence.

**By hand, the congruence.** By `compositeStars`, the cases of every presentation of a composite of
`l` and `m` are the principal cases `(σgₖ, τt'ⱼ)` of the unifiable pairs `(k, j)`, one per pair.
With one sharing, the stars of `l` and `l'`, and of `m` and `m'`, correspond, each a renaming of its
partner. A renaming `ρ` of `l`'s star and `μ` of `m`'s carries unifiability, and a principal unifier
`(σ, τ)` of `tₖ` and `g'ⱼ` to one `(σρ⁻¹, τμ⁻¹)` of the renamed pair; principal unifiers of one pair
factor through each other, so their images are instances of each other, hence variants: the
principal case of the renamed pair is a renaming of `(σgₖ, τt'ⱼ)`. So the two presentations have the
same stars up to renaming.

**Source contract.**
- The review of #572 (6187045648), next research item 3, quoted above, and its corrections: "Keep
  HMGU visible in summaries, and do not promote guardedPartition to a universal equality".
- The review of #571 (7409005871): "`presentationEquivalent_of_sharing` is the right proof of entry
  invariance: disjoint guards exclude duplicate variant stars, allowing the set of star variants to
  recover their indexed presentation … sharing recovers the original constellation up to its
  library identity. It is not a compressed interface and must not be counted as a positive solution
  to the nontrivial interface problem"; and: "For entry support, do not prescribe a new quotient
  before checking which raw distinctions survive under actual cuts. A test-only kernel is not a
  compositional congruence."
- The review of #566 (7404349667): "Do not use sharing (essentially the original constellation up to
  its identity) as a purported compression."
- #572's specification, none changed (`CaseTyped.ContextualCuts`): `Presents`, `UnifiablePair`,
  `PrincipalCase` and `compositeStars` (ll. 222, 228, 235 and 294); the fixtures `unitOne`,
  `forkTwoOne` and `unitForkTwoOne` (ll. 344, 349 and 353) and `entryCutSeparator` (l. 447).
- #564's specification, none changed (`CaseTyped.ContextualSufficiency`): `Cases`, `caseStars`,
  `InFragment`, `starEntry`, `blockOf`, `sharing`, `AgreeEntries`, `SameEpsilonEntries` and
  `SameEntries` (ll. 323, 327, 333, 441, 545, 578, 585, 615 and 620).
- #570's and #571's, none changed (`CaseTyped.ContextualSufficiencyFull`):
  `SplitOrVarPointTestClass`, `PrincipalUnifier` and `splitOrVarPointEntries` (ll. 274, 317 and
  686); the fixtures `idOne`, `constOne`, `constGuardsTwo` and `sharedGuardsTwo` (ll. 580, 583, 607
  and 611), and `varPointEntriesSeparator` and `varPointOneSeparator` (ll. 594 and 624).
- #557's and #561's, none changed: `AgreeOne` (`CaseTyped.ConstantSplitCensus`, l. 481) and
  `MatchesBoth` (`CaseTyped.BoundaryTestCensus`, l. 221).
- The composite and the presentations, none changed: `CompositeExecution` (`CaseTyped.Targets`,
  l. 869), `HMGU` (`CaseTyped.Execution`, l. 267); `RawConstellation.PresentationEquiv` and
  `RawConstellation.PresentationEquivalent` (`TranscendentalSyntax.ConstellationIdentity`, ll. 374
  and 413).

**What is not claimed.**
- *A proof in this module*: every statement here is a `Prop`.
- *That the sharing is a compression or a solution to the interface problem*: it is the
  constellation up to the library's identity (`sharingBridge`), and its congruence is that the
  actual cut respects that identity on the fragment.
- *A category or a quotient by the sharing*, or by presentation equivalence: none is formed.
- *The converse of the congruence, or full abstraction*: that arrows whose composites agree in
  every observation have one sharing is not stated, nor any minimality of the sharing for
  composition.
- *The raw observations as the regime's pole*: they stay apart from `P_sh`, and `≃_c` stays the
  equality for functional substitution.
- *Chains of compositions*: one composition step only; porter B15K's modules treat chains for the
  guarded partition.
- *Anything beyond the fragment, #571's test class and the composites of the fragment's arrows*:
  no pads, no other presentations than lists of two-ray stars, no test beyond
  `SplitOrVarPointTestClass`.
- No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity types.
- A change to any definition or statement: Gate 0, the targets, `CompositeExecution`, Lemma A,
  presentation equivalence, and the statements of #557 to #572 are as they were.

**Choices made here.**
- *Disjointness through the blocks*: `distinctVariants` states the guards' blocks nonempty and
  pairwise disjoint, the reading the review names, rather than the guards' non-unification, which
  the fragment's conditions state (`CaseConditions`).
- *Representative invariance over every raw constellation*: a presentation of a composite is one
  of a raw constellation, so the statement covers every composite at every cut atom, execution and
  relocation.
- *The congruence at both levels*: the presentations' sharing (`sharingCongruence`), as the review
  asks, and the composites' equivalence of presentations (`compositesEquivalent`), the actual-cut
  transport.
- *The entries at the composites and at their presentations* (`compositeEntries`), each through
  #571's `splitOrVarPointEntries`, the composites' through their presentations.
- *The fixtures*: #570's, #571's and #572's, and one new presentation, `[(x, x), (x, x)]` at
  `1 → 1`, written inline.

**Choice.** The statements that mention a composite depend on `Classical.choice`, through
`CompositeExecution` (`SiteRelocation.relocate`, `freezeRay`), as in #572, and the entries through
the class carrier: three of the nine, `sharingCongruence`, `compositesEquivalent` and
`compositeEntries`. The other six rest on `propext` and `Quot.sound`, as the axiom probe reports.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, each stated here, a lean
target until its proof `X_holds` in `CaseTyped.ContextualSharingProofs`: `distinctVariants`
(G0.exhaustive, given S0.*); `sharingBridge` (G1.eqc, given S0.*); `presentsSharing` (G1.comp,
given S0.*); `sharingCongruence` and `compositesEquivalent` (G1.comp, given S0.* and S1.wire);
`compositeEntries` (G1.comp, given S0.*, S1.wire and L.hMGU). Calibration, a lean target until its
proof in `CaseTyped.ContextualSharingCalibration`: `duplicatesOffFragment` and
`varPointSeparatorsSharing` (G1.eqc, given S0.*); `entryCutSharing` (G1.comp, given S0.*).

**Imports.** `CaseTyped.ContextualCuts`, for #572's `Presents`, `UnifiablePair`, `PrincipalCase`
and fixtures, and through it #570's and #571's test class, `PrincipalUnifier` and fixtures, #564's
fragment, interfaces and agreements, #557's and #561's agreements, and the regime's
`CompositeExecution` and `HMGU`. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSharing

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualCuts

/-! ## 1. The sharing and presentation equivalence -/

/-- **No duplicate variants in the fragment** (generated, proved in
`CaseTyped.ContextualSharingProofs`: `distinctVariants_holds`; ledger G0.exhaustive, given S0.*;
the review of #572, next item 3: "nonempty disjoint guards should exclude duplicate cases"): for
every arrow `l` of the fragment at `A → B`,
- *nonempty*: the block of every guard has a closed value;
- *disjoint*: the blocks of the guards at two distinct positions share no closed value;
- *so no duplicate*: two stars at two positions that are variants of one another, one star up to
  renaming (`starEntry`), are at one position.

*By hand:* a guard has a closed sorted instance, a closed value of `A`; a closed value in two
blocks would unify the two guards, which the fragment's guards never do at distinct positions; and
a renaming of a star renames its guard, whose block is the same, nonempty, so shared. -/
def distinctVariants : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l : Cases), InFragment A B l →
    (∀ p ∈ l, ∃ c, blockOf A p.1 c) ∧
      (∀ (k k' : Nat) (p p' : Term signature × Term signature), l[k]? = some p →
        l[k']? = some p' → k ≠ k' → ∀ c, ¬ (blockOf A p.1 c ∧ blockOf A p'.1 c)) ∧
      ∀ (k k' : Nat) (p p' : Term signature × Term signature), l[k]? = some p →
        l[k']? = some p' → starEntry p = starEntry p' → k = k'

/-- **The bridge: one sharing exactly when equivalent presentations** (generated, proved in
`CaseTyped.ContextualSharingProofs`: `sharingBridge_holds`; ledger G1.eqc, given S0.*;
the review of #572, next item 3: "check that equality of the set of star variants really supplies
an occurrence bijection on InFragment"): two arrows `l` and `l'` of the fragment at `A → B` have one
sharing exactly when `caseStars l` and `caseStars l'` are equivalent presentations
(`RawConstellation.PresentationEquivalent`). *By hand:* (⇒) is #571's
`presentationEquivalent_of_sharing`: each inclusion of the sets of star variants gives a map of the
positions, and the two maps are mutually inverse because two stars of one arrow of the fragment are
never variants (`distinctVariants`); (⇐) holds for every two lists: an equivalence of presentations
sends each occurrence to one whose star is a variant of it. So, on the fragment, the sharing is the
constellation up to the library's identity of constellations: it compresses nothing. -/
def sharingBridge : Prop :=
  ∀ (A B : CaseSort genSignature.Base) (l l' : Cases), InFragment A B l → InFragment A B l' →
    (sharing l = sharing l' ↔ (caseStars l).PresentationEquivalent (caseStars l'))

/-- **Representative invariance: every two presentations of one constellation have one sharing**
(generated, proved in `CaseTyped.ContextualSharingProofs`: `presentsSharing_holds`; ledger
G1.comp, given S0.*; the review of #572, next item 3, "with representative invariance"): for
every raw constellation `E`, every composite of two arrows of the fragment at every cut atom,
execution and relocation among them, and every two presentations `n` and `n'` of `E` (#572's
`Presents`), `n` and `n'` have one sharing. *By hand:* `caseStars n` and `caseStars n'` are
equivalent presentations through `E`, and (⇐) of `sharingBridge` holds for every two lists. -/
def presentsSharing : Prop :=
  ∀ (E : RawConstellation signature) (n n' : Cases), Presents E n → Presents E n' →
    sharing n = sharing n'

/-! ## 2. The congruence -/

/-- **The sharing is a congruence for composition** (generated, proved in
`CaseTyped.ContextualSharingProofs`: `sharingCongruence_holds`; ledger G1.comp, given S0.* and
S1.wire; the review of #572, next item 3: "Then either prove or refute the stronger congruence"):
for arrows `l, l' : A → B` of the fragment with one sharing and `m, m' : B → C` of the fragment with
one sharing, every presentation `n` of every composite of `l` and `m` and every presentation `n'` of
every composite of `l'` and `m'`, at every cut atom, execution and relocation, have one sharing.
*By hand:* the module header's argument: the cases of `n` and `n'` are the principal cases of the
unifiable pairs (`compositeStars`), a renaming of each factor's star carries unifiability and
principal unifiers, and two principal unifiers of one pair give one principal case up to renaming.
Not claimed: its converse, nor any quotient by it. A chained form, for finite sequences of cuts,
follows the same way and is not stated here. -/
def sharingCongruence : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l l' m m' : Cases), InFragment A B l →
    InFragment A B l' → InFragment B C m → InFragment B C m' →
    sharing l = sharing l' → sharing m = sharing m' →
    ∀ (b b' : Nat) (E E' : RawConstellation signature),
      CompositeExecution b (caseStars l) (caseStars m) E →
      CompositeExecution b' (caseStars l') (caseStars m') E' →
      ∀ n n', Presents E n → Presents E' n' → sharing n = sharing n'

/-- **The actual-cut transport: composites of factors with one sharing are equivalent
presentations** (generated, proved in `CaseTyped.ContextualSharingProofs`:
`compositesEquivalent_holds`; ledger G1.comp, given S0.* and S1.wire; the review of #572, next item
3: "via presentation equivalence and actual-cut transport"): for arrows `l, l' : A → B` of the
fragment with one sharing and `m, m' : B → C` of the fragment with one sharing, every composite of
`l` and `m` and every composite of `l'` and `m'`, at any cut atoms, executions and relocations, are
equivalent presentations. *By hand:* each has a presentation in the fragment (`compositeStars`),
the two presentations have one sharing (`sharingCongruence`), so equivalent constellations
(`sharingBridge`). This is the library's identity of constellations respected by the actual cut on
the fragment, not a compression; no quotient is formed. -/
def compositesEquivalent : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l l' m m' : Cases), InFragment A B l →
    InFragment A B l' → InFragment B C m → InFragment B C m' →
    sharing l = sharing l' → sharing m = sharing m' →
    ∀ (b b' : Nat) (E E' : RawConstellation signature),
      CompositeExecution b (caseStars l) (caseStars m) E →
      CompositeExecution b' (caseStars l') (caseStars m') E' →
      E.PresentationEquivalent E'

/-! ## 3. The entries after one composition -/

/-- **After one composition, the entries agree over `SplitOrVarPointTestClass`** (generated,
proved in `CaseTyped.ContextualSharingProofs`: `compositeEntries_holds`; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the review of #572, next item 3: "For entries, investigate
sharing as a compositional sufficient invariant"): for arrows `l, l' : A → B` of the fragment with
one sharing and `m, m' : B → C` of the fragment with one sharing, every selection of both boundary
sites' colours, every `hMGU`, every composite `E` of `l` and `m` and every composite `E'` of `l'`
and `m'`, at any cut atoms, executions and relocations, and every test `X` of
`SplitOrVarPointTestClass A C`:
- the composites agree in entry support and in `⊥1` on sets of entries against `X`;
- and so do every presentation of `E` and every presentation of `E'`.
*By hand:* the presentations are arrows of the fragment at `A → C` (`compositeStars`) with one
sharing (`sharingCongruence`), so #571's `splitOrVarPointEntries` applies to them; the composites'
entries are their presentations', by the library's transport of presentations. One composition step
only: a chained form follows the same way, each composite being again an arrow of the fragment, and
is not stated here; porter B15K's modules treat chains for the guarded partition. -/
def compositeEntries : Prop :=
  ∀ (A B C : CaseSort genSignature.Base) (l l' m m' : Cases), InFragment A B l →
    InFragment A B l' → InFragment B C m → InFragment B C m' →
    sharing l = sharing l' → sharing m = sharing m' →
    ∀ (Asel : Bool → Nat → Prop), MatchesBoth Asel → ∀ hMGU : HMGU,
      ∀ (b b' : Nat) (E E' : RawConstellation signature),
        CompositeExecution b (caseStars l) (caseStars m) E →
        CompositeExecution b' (caseStars l') (caseStars m') E' →
        ∀ X, SplitOrVarPointTestClass A C X →
          (AgreeEntries hMGU Asel E E' X ∧ AgreeOne hMGU Asel E E' X) ∧
            ∀ n n', Presents E n → Presents E' n' →
              AgreeEntries hMGU Asel (caseStars n) (caseStars n') X ∧
                AgreeOne hMGU Asel (caseStars n) (caseStars n') X

/-! ## 4. Calibration -/

/-- **Off the fragment, one sharing does not give equivalent presentations** (calibration, proved
in `CaseTyped.ContextualSharingCalibration`: `duplicatesOffFragment_holds`; ledger G1.eqc, given
S0.*; the review of #572, next item 3: "nonempty disjoint guards should exclude
duplicate cases"): at `1 → 1`, `[(x, x), (x, x)]` is not an arrow of the fragment, its two guards
unifying; it has the sharing of `[(x, x)]`; and the two constellations are not equivalent
presentations, two occurrences against one. So the bridge's (⇒) needs the fragment's disjoint
guards. -/
def duplicatesOffFragment : Prop :=
  ¬ InFragment .one .one [(X, X), (X, X)] ∧ sharing [(X, X), (X, X)] = sharing idOne ∧
    ¬ (caseStars [(X, X), (X, X)]).PresentationEquivalent (caseStars idOne)

/-- **The sharing is finer than the entry kernels before the cut** (calibration, proved in
`CaseTyped.ContextualSharingCalibration`: `entryCutSharing_holds`; ledger G1.comp, given S0.*):
#572's `entryCutSeparator` pair at `1 → 1`, `[(x, x)]` and `[(⋆, ⋆)]`, are arrows of
the fragment that agree in both entry kernels (`SameEntries`, `SameEpsilonEntries`), one star each
with one function, and have different sharings; and the presentations of their composites after
`h`, `h` itself up to renaming and `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`, have different sharings too. So the
sharing's congruence does not contradict `entryCutSeparator`: its premise fails for that pair, as
the disagreement of the composites' entries requires. -/
def entryCutSharing : Prop :=
  InFragment .one .one idOne ∧ InFragment .one .one unitOne ∧
    SameEntries .one .one idOne unitOne ∧ SameEpsilonEntries idOne unitOne ∧
    sharing idOne ≠ sharing unitOne ∧ sharing forkTwoOne ≠ sharing unitForkTwoOne

/-- **#571's variable-point separators still apply, unchanged** (calibration, proved in
`CaseTyped.ContextualSharingCalibration`: `varPointSeparatorsSharing_holds`; ledger G1.eqc, given
S0.*): the pair of `varPointEntriesSeparator`, `[(x, x)]` and `[(x, ⋆)]` at `1 → 1`, and the
pair of `varPointOneSeparator`, `[(inl y, inl ⋆), (inr z, inl ⋆)]` and
`[(inl y, inl y), (inr z, inl ⋆)]` at `2 → 2`, have different sharings. So the two separators, which
#571 proves for the guarded incidence and the guarded partition, do not contradict the sharing's
sufficiency (`splitOrVarPointEntries`) or its congruence; they are #571's statements, unchanged. -/
def varPointSeparatorsSharing : Prop :=
  sharing idOne ≠ sharing constOne ∧ sharing constGuardsTwo ≠ sharing sharedGuardsTwo

end ContextualSharing

end TranscendentalSyntax.MLL.CaseTyped
