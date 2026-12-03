import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.CaseArrowContexts

/-!
# R_c⁺: the contexts whose fixed arrows are case-defined, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module continues #550's `CaseTyped.CaseArrowContexts`
after the review of #550 (review 6175160045), items 3 and 5. It is a statement-first
specification: two definitions, one constellation for a fixture, and every target and fixture as
a `def … : Prop`, stated before any proof. The proofs are in `CaseTyped.CaseDefinedContextProofs`,
and the fixtures' in `CaseTyped.CaseDefinedContextCalibration`, which nothing imports; each
docstring names its proof. **Status: the five statements and the two fixtures are proved, as
stated, and none was found false: the review's conjecture holds.** The module's code has not
changed since the commit that stated it, all three parts at once, before any proof. No statement
of #550 or of any earlier step is changed, and every declaration here is in the namespace
`CaseDefinedContexts`.

**What it states, in three parts.**
- *Part 1, every result is typed* (the review of #550, item 3): `copairContextResultsTyped`. For a
  per-star arrow `F` between generated types and every context `C` of #550's grammar
  (`CaseArrowContexts.CopairContext`, all of it), **every** constellation that `C` sends `F` to
  is a per-star arrow at `C`'s target atoms, which have sorts. #550's `copairContextTotality`
  gives some result under `HMGU`; this is about every supplied result, and takes no `HMGU`.
- *Part 2, the restricted grammar* (the review of #550, item 5). `FixedCaseDefined`: the contexts
  of #550's grammar whose fixed arrows are all case-defined at their typings, a predicate on
  `CopairContext`. `RestrictedContextEquiv`: every result of every such context on one arrow is
  `≃_c` to every result of it on the other. The review's conjecture, stated as it is, for a
  case-defined `F : A → B` and a restricted context `C`:
  - (a) `restrictedClosure`: every constellation that `C` sends `F` to is case-defined at `C`'s
    target atoms;
  - (b) `restrictedEquivC`: for case-defined `F ≃_c F'`, every result of `C` on `F` is `≃_c` to
    every result of `C` on `F'`;
  - (c) `restrictedTotality`: under `HMGU`, `C` sends `F` to some constellation;
  - the consequence, `restrictedContextEquivIsEquivC`: on the case-defined arrows the restricted
    contextual relation is `≃_c`, (b) giving one direction and the hole the other; and at the
    fixed typing it is the kernel of the comparison with functions (`CaseHom.toFun`, #498).
- *Part 3, the constant and its split* (the review of #550, item 5: "demonstrate with the
  constant/split example"). `fixtureConstantSplitRestricted`: #546's constant `x ↦ v : 2 → T` and
  its split are `RestrictedContextEquiv`; every context of #550's grammar that separates them has
  a fixed arrow that is not case-defined; and under `HMGU` some context of #550's grammar does
  separate them. `fixtureFreshSeparator`: one such context, one former: the selected composite
  with `freshPair = [+i(x), −o(y)] : 2 → 2` in front, an R_c-shaped member of `⊢ 2^⊥, 2` that is
  not determinate, so that of `CaseArrow`'s clauses exactly the determinacy of `RcAdmissible`
  fails; every result on the constant is `≃_c` to no result on the split.

**Where `HMGU` enters the statements.** `HMGU` is a hypothesis of existence only: of
`restrictedTotality`, and of the clauses of the two fixtures that ask a separating context's
results to exist. Part 1, (a), (b), the consequence and the other clauses of the fixtures are
about supplied results, and take none. The formers carry the sorts of their atoms (#550's
`CopairContext`), which are the availability hypotheses of the intermediate sorts.

**Source contract.**
- The review of #550 (review 6175160045), item 3: "copairContextTotality (CaseArrowContexts.lean
  565–570) proves existence of *a* well-typed result, not that *every* result is well typed …
  Either correct the prose or add the separate forall E, Sends F E -> typed result lemma (likely a
  short induction); do not claim it from exists_sends."
- The same review, item 5: "Next decision, not a theorem ladder: test the conjecture that
  contexts with only case-defined fixed arrows (composition, pairing, copairing) preserve
  CaseArrow and EquivC for *every supplied result*, and are total under HMGU with the typed sorts.
  Use the existing generated-type quotient/function correspondence rather than build another
  category. If successful, the hole gives the converse and the restricted contextual relation
  equals EquivC. The important issue is whether the excluded nondeterminate tests are required
  for B1.5's independently specified observation/context domain; demonstrate with the
  constant/split example and the existing variable-sharing negative calibration. If the tests
  must remain, distinguish extensional arrow equality from operational/provenance observation
  rather than force universal properties at the finer relation. If the restriction fails, obtain a
  smallest typed separating context instead."
- The same review, item 4: "Do not identify the R_c+ grammar with all #58 B1.5 external tests";
  and its item 6: "No C3/B1.5 closure, HoTT or identity-type claims."
- The brief of this step (porter C6, wave 6 of #58's C3 programme), item 2: "Write it as a
  predicate on CopairContext, so that #550's Sends and its results serve as they are, rather than a
  new datatype", and "Read them before you state (a)", of `composite_caseArrow_freshNormal` and
  `composite_equivC_caseArrow_iff_reachablyFunctional` (`CaseTyped.ContextDeterminacy`, ll. 288
  and 263). Read: both are about a composite of a case-defined `p` with a **per-star** `M`, and
  name `ContextOK` and reachable functionality as what `M` must satisfy; when `M` is itself
  case-defined, Lemma A (`compositionLemmaA`, `CaseTyped.Targets`, l. 916) says that every
  composite is a case-defined arrow, with no further condition. So (a) is stated as the review
  writes it, with no condition on the composites.
- The definitions it builds on, none changed: `CaseArrowContexts.CopairContext`,
  `CaseArrowContexts.CopairContext.Sends` and `CaseArrowContexts.CopairContextEquiv`
  (`CaseTyped.CaseArrowContexts`, ll. 441, 489 and 514); `CaseArrow`, `EquivC` and `arrowLocation`
  (`CaseTyped.Behaviours`, ll. 211, 105 and 204); `RcShaped`, `RcAdmissible` and `Determinate`
  (`CaseTyped.Constellations`, ll. 396, 413 and 375); `PerStarArrow` (`CaseTyped.ArrowPlacement`,
  l. 572); `HMGU` (`CaseTyped.Execution`, l. 267); `SelectedCompositeExecution`
  (`CaseTyped.CutDischarge`, l. 2523); `CaseArrowRep`, `CaseHom`, `CaseHom.ofRep` and
  `CaseHom.toFun` (`CaseTyped.ArrowCategory`, ll. 744, 758, 828 and 898), the comparison of
  `arrowCategoryEquivFinSet_holds` (l. 702); `arrowTyping`, `Fixtures.two` and `Fixtures.varY`
  (`CaseTyped.Targets`); `CoproductContexts.constArrow`, `groundSplit` and `genValues`, as #546's
  `constantSplitApart` (`CaseTyped.CoproductEta`, l. 691) reads them.

**What is not claimed.**
- Any proof here: every statement and fixture is a `Prop`.
- A category, a quotient or an identity type: none is built. The consequence reads the existing
  comparison of the generated types' arrows with functions (#498's `CaseHom.toFun`), and
  `RestrictedContextEquiv` is a relation between raw constellations.
- That the restricted grammar is the right class of tests, or that it is B1.5's class of
  admissible external tests: B1.5's observations and its context operation are specified apart
  from #550's grammar (#58's description, B1.5), and this grammar's contexts are not all of
  them. Seiller's construction (Interaction Graphs: Additives, Def. 66, Props. 85–86, Cor. 87) is
  an analogy of motivation only: his equality is quantitative, and the pole here is boolean.
- A universal property, or its failure, in any category; a closure of C3 or of B1.5; anything
  about HoTT, identity types or univalence; a context with several holes; anything at N.
- That `RestrictedContextEquiv` is an equivalence relation on raw constellations: the consequence
  is about the case-defined arrows only.

**Choices made here.**
- *The restricted grammar is a predicate on #550's datatype* (`FixedCaseDefined`), by recursion on
  the context, not a new datatype: #550's `Sends`, `CopairContextEquiv` and its theorems then read
  the restricted contexts as they are, and a restricted context is a context of #550's grammar by
  definition. Each former's fixed arrow is asked to be case-defined at the typing that #550's
  former gives it as a per-star arrow: `p` at `(x, a')`, `h` at `(b', c)`, `G` at `(a', c)` and
  `g` at `(c, b')`. The hole asks nothing.
- *The restricted relation* is #550's `CopairContextEquiv` with its contexts restricted: every
  result of a restricted context on `F` is `≃_c`, at the result's location, to every result of it
  on `F'`. The observation is `≃_c` alone, as for #550's relation.
- *"Typed" in part 1* is what #550's `copairContextTotality` gives of its one result: the target
  atoms have sorts, and the result is a per-star arrow there.
- *The consequence is stated twice*: at every assignment, as `≃_c`; and at the fixed typing, as
  the equality of the functions that #498's comparison gives the two classes, so that the
  restricted relation is read through the existing correspondence with functions.
- *The fixtures are at `2 → T`*, on the arrows of #546's `constantSplitApart`, at every closed
  value `v` of every generated type `T`. The separating context of `fixtureFreshSeparator` is one
  former, `compLeft`, with `freshPair` written out as the ground split of the guard `x` with the
  output `y` (`groundSplit [X] fun _ => Fixtures.varY`).

**Choice.** `CopairContext.Sends` depends on `Classical.choice` through the execution predicates,
so `RestrictedContextEquiv` and every statement that mentions a context's results do: all five
statements and the two fixtures. `FixedCaseDefined` and `freshPair` do not: `CaseArrow` does not
depend on it.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Support: `FixedCaseDefined` and
`RestrictedContextEquiv` (S0.interface); calibration data: `freshPair` (G1.comp); lean targets, as
a statement module's definitions are. Generated, each stated here and proved in
`CaseTyped.CaseDefinedContextProofs`, none a target row, since in the base scope target rows
stand only in `CaseTyped.Targets`: `copairContextResultsTyped`, `restrictedClosure` and
`restrictedEquivC` (G1.comp, given S0.*, S1.syntax and S1.wire); `restrictedTotality` (G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU); `restrictedContextEquivIsEquivC` (G1.eqc, given S0.*,
S1.syntax and S1.wire). Calibration, proved in `CaseTyped.CaseDefinedContextCalibration`:
`fixtureConstantSplitRestricted` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU) and
`fixtureFreshSeparator` (G1.comp, given S0.*, S1.wire and L.hMGU).

**Imports.** `CaseTyped.CaseArrowContexts`, for #550's `CopairContext`, its `Sends` and
`CopairContextEquiv`; through it `CaseTyped.CoproductEta` and the definitions that #546's
`constantSplitApart` reads (`CoproductContexts.constArrow`, `groundSplit`, `genValues`).
`CaseTyped.ArrowCategory`, for the comparison with functions (`CaseArrowRep`, `CaseHom.ofRep`,
`CaseHom.toFun`), imported by name rather than reached through another module. No proof module of
this step and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseDefinedContexts

/-! ## The restricted grammar, as a predicate on #550's contexts -/

/-- **Every fixed arrow of the context is case-defined, at its typing** (support; ledger
S0.interface; the review of #550, item 5: "contexts with only case-defined fixed arrows
(composition, pairing, copairing)"; the brief of this step, item 2: "a predicate on
CopairContext"): by recursion on a context of #550's grammar, the hole asks nothing, and each
former asks its fixed arrow to be a case-defined arrow (`CaseArrow`) at the atoms where the former
types it as a per-star arrow, and the inner context to be restricted:
- `compLeft`: the arrow `p` in front, at `(x, a')`;
- `compRight`: the arrow `h` behind, at `(b', c)`;
- `pairLeft` and `pairRight`: the arrow `G` beside the hole, at `(a', c)`;
- `copairLeft` and `copairRight`: the arrow `g` beside the hole, at `(c, b')`.

A restricted context is a context of #550's grammar, with its `Sends`; nothing is asked of the
arrow that fills the hole. No choice: `CaseArrow` uses none. -/
def FixedCaseDefined {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat} :
    {a' b' : Nat} → CaseArrowContexts.CopairContext κ a b a' b' → Prop
  | _, _, .hole => True
  | _, _, .compLeft (a' := a') x _ p _ _ C => CaseArrow κ x a' p ∧ FixedCaseDefined C
  | _, _, .compRight (b' := b') c _ h _ _ C => CaseArrow κ b' c h ∧ FixedCaseDefined C
  | _, _, .pairLeft (a' := a') c _ _ _ G _ _ _ _ C => CaseArrow κ a' c G ∧ FixedCaseDefined C
  | _, _, .pairRight (a' := a') c _ _ _ G _ _ _ _ C => CaseArrow κ a' c G ∧ FixedCaseDefined C
  | _, _, .copairLeft (b' := b') c _ _ _ g _ _ _ _ C => CaseArrow κ c b' g ∧ FixedCaseDefined C
  | _, _, .copairRight (b' := b') c _ _ _ g _ _ _ _ C => CaseArrow κ c b' g ∧ FixedCaseDefined C

/-- **`F` and `F'` are equivalent in every restricted context** (support; ledger S0.interface;
the review of #550, item 5: "the restricted contextual relation"): for every context `C` of
#550's grammar whose fixed arrows are case-defined (`FixedCaseDefined`), to any atoms `(a', b')`,
every constellation that `C` sends `F` to is `≃_c`, at `⊢ A'^⊥, B'`, to every constellation that
`C` sends `F'` to. #550's `CopairContextEquiv` with its contexts restricted; the observation is
`≃_c` alone. A relation between raw constellations, with one hole in each context. -/
def RestrictedContextEquiv (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (F F' : RawConstellation signature) : Prop :=
  ∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
    ∀ E E' : RawConstellation signature, C.Sends F E → C.Sends F' E' →
      EquivC (arrowLocation κ a' b') E E'

/-! ## Part 1: every result of a context is typed -/

/-- **Every result of a context of #550's grammar on a per-star arrow is a per-star arrow, at the
context's target atoms** (generated, proved in `CaseTyped.CaseDefinedContextProofs`:
`copairContextResultsTyped_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review
of #550, item 3: "add the separate forall E, Sends F E -> typed result lemma (likely a short
induction)"): for a per-star arrow `F : A → B` between generated types, at the atoms `a` and `b`,
with or without a star, every context `C` of #550's grammar (`CopairContext`, all of it: its
fixed arrows are per-star arrows), and **every** constellation `E` that `C` sends `F` to, the
target atoms `a'` and `b'` of `C` have sorts, and `E` is a per-star arrow at them.

By hand: by induction on the context. Every selected composite of two per-star arrows is one
(`keyedJoin_of_selected`), every selected pairing is one (#537's `selectedPairingsExist`, second
clause), and every copairing is one at the sum (`copairOf_perStarArrow_typing`). **No `HMGU`**:
the statement is about supplied results; that some result exists is #550's
`copairContextTotality`, under `HMGU`. -/
def copairContextResultsTyped : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, PerStarArrow κ a b F →
    ∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a b a' b')
      (E : RawConstellation signature), C.Sends F E →
        ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E

/-! ## Part 2: the restricted grammar, the review's conjecture -/

/-- **(a) Closure: every result of a restricted context on a case-defined arrow is case-defined**
(generated, proved in `CaseTyped.CaseDefinedContextProofs`: `restrictedClosure_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #550, item 5: "contexts with only
case-defined fixed arrows (composition, pairing, copairing) preserve CaseArrow … for *every
supplied result*"): for a case-defined arrow `F : A → B` between generated types, at the atoms `a`
and `b`, every context `C` of #550's grammar whose fixed arrows are case-defined
(`FixedCaseDefined`), and **every** constellation `E` that `C` sends `F` to, the target atoms of
`C` have sorts and `E` is a case-defined arrow at them (`CaseArrow`).

The review's conjecture, stated as it is. By hand: by induction on the context; every selected
composite of two case-defined arrows is a composite (#512's nonempty conservativity, a
case-defined arrow having a star), and every composite of two case-defined arrows is one
(Lemma A, `compositionLemmaA`); every selected pairing of two is a pairing (#527's nonempty
conservativity) and every pairing of two is one (`pairing_caseArrow`); every copairing of two is
one (`copairOf_caseArrow`). The composite lemmas of `CaseTyped.ContextDeterminacy`, which ask
`ContextOK` and reachable functionality, are about a per-star second factor, which is not asked to
be case-defined. **No `HMGU`**: the statement is about supplied results. -/
def restrictedClosure : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, CaseArrow κ a b F →
    ∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
      ∀ E : RawConstellation signature, C.Sends F E →
        ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ CaseArrow κ a' b' E

/-- **(b) `≃_c` is kept: every result of a restricted context on one of two `≃_c` case-defined
arrows is `≃_c` to every result of it on the other** (generated, proved in
`CaseTyped.CaseDefinedContextProofs`: `restrictedEquivC_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #550, item 5: "preserve … EquivC for *every supplied
result*"): for case-defined arrows `F, F' : A → B` between generated types, at the atoms `a` and
`b`, with `F ≃_c F'` at `⊢ A^⊥, B`, every context `C` of #550's grammar whose fixed arrows are
case-defined, every constellation `E` that `C` sends `F` to and every constellation `E'` that `C`
sends `F'` to are `≃_c` at `C`'s target atoms. So `≃_c` gives `RestrictedContextEquiv`.

By hand, through the existing correspondence with functions: `≃_c` between case-defined arrows is
the equality of their relations, which are functions of the closed values (D1-b,
`equivC_iff_arrowRel_arrowTyping`; `valueFunction_arrowRel`); and each former's result has the
relation that its arguments' relations give, the composite, the pairing or the copairing of the
functions (Lemma A, `pairing_caseArrow`, `copairOf_caseArrow`), whence the congruences
(`compositionCongr`, `pairing_congr`, `copairOf_congr`), by induction on the context, with (a) for
the inner results. **No `HMGU`.** -/
def restrictedEquivC : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F F', CaseArrow κ a b F → CaseArrow κ a b F' → EquivC (arrowLocation κ a b) F F' →
    ∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
      ∀ E E' : RawConstellation signature, C.Sends F E → C.Sends F' E' →
        EquivC (arrowLocation κ a' b') E E'

/-- **(c) Totality: with principal unifiers, every restricted context sends a case-defined arrow
to some constellation** (generated, proved in `CaseTyped.CaseDefinedContextProofs`:
`restrictedTotality_holds`; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review
of #550, item 5: "and are total under HMGU with the typed sorts"): with principal unifiers
(`HMGU`), for a case-defined arrow `F : A → B` between generated types, at the atoms `a` and `b`,
every context `C` of #550's grammar whose fixed arrows are case-defined sends `F` to some
constellation. The sorts are the formers' and the two atoms' of `F`.

By hand: a case-defined arrow is a per-star arrow (`perStarArrow_of_rcShaped`), and #550's
`copairContextTotality` gives every context of its grammar a result on a per-star arrow;
(a) makes it case-defined. `HMGU` is the hypothesis of existence of each composite and each
pairing; a copairing exists with none. So `RestrictedContextEquiv` does not hold by vacuity. -/
def restrictedTotality : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ F, CaseArrow κ a b F →
    ∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
      ∃ E : RawConstellation signature, C.Sends F E

/-- **The consequence: on the case-defined arrows, the restricted contextual relation is `≃_c`,
and at the fixed typing it is the kernel of the comparison with functions** (generated, proved in
`CaseTyped.CaseDefinedContextProofs`: `restrictedContextEquivIsEquivC_holds`; ledger G1.eqc, given
S0.*, S1.syntax and S1.wire; the review of #550, item 5: "If successful, the hole gives the
converse and the restricted contextual relation equals EquivC", and "Use the existing
generated-type quotient/function correspondence rather than build another category"):
1. at every assignment `κ` with atoms `a` and `b` of generated types `A` and `B`, two case-defined
   arrows `F, F' : A → B` are `RestrictedContextEquiv` iff they are `≃_c` at `⊢ A^⊥, B`;
2. at the fixed typing `arrowTyping A B`, two case-defined representatives `f, f'` are
   `RestrictedContextEquiv` iff #498's comparison sends their classes to one function
   `V_A → V_B` (`CaseHom.toFun`).

By hand: (⇐) of 1 is (b); (⇒) is the hole, which is a restricted context and sends each arrow to
itself alone. 2 is 1 with #498's `CaseHom.ofRep_eq_ofRep_iff` and `CaseHom.toFun_injective`. **No
`HMGU`**: neither direction asks a result to exist; that results exist is (c). No category is
built: the comparison is #498's, and the relation is between raw constellations. -/
def restrictedContextEquivIsEquivC : Prop :=
  (∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
      (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
      ∀ F F', CaseArrow κ a b F → CaseArrow κ a b F' →
        (RestrictedContextEquiv κ a b F F' ↔ EquivC (arrowLocation κ a b) F F')) ∧
    ∀ (A B : CaseSort genSignature.Base) (f f' : CaseArrowRep A B),
      RestrictedContextEquiv (arrowTyping A B) 0 1 f.1 f'.1 ↔
        CaseHom.toFun (CaseHom.ofRep f) = CaseHom.toFun (CaseHom.ofRep f')

/-! ## Part 3: the constant and its split, the fixtures -/

/-- **`[+i(x), −o(y)]`, the fixed arrow of the fresh separator** (calibration data; ledger
G1.comp): one star, the ground split of the guard `x` with the output `y`, the variables `X` and
`Fixtures.varY`. Read at an atom of sort `2` on both sides it relates every value of `2` to every
value of `2`; its output variable does not occur in its input. No choice. -/
def freshPair : RawConstellation signature :=
  groundSplit [X] fun _ => Fixtures.varY

/-- **Fixture: no restricted context separates #546's constant from its split, and every context
of #550's grammar that separates them has a fixed arrow that is not case-defined** (calibration,
proved in `CaseTyped.CaseDefinedContextCalibration`: `fixtureConstantSplitRestricted_holds`;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #550, item 5:
"demonstrate with the constant/split example"; the brief of this step, item 3: "State in Lean, if
it is short, that no restricted context separates them"): at every typing with an atom `a` of
sort `2` and an atom `t` of a generated type `T`, for every closed value `v` of `T`, the constant
`x ↦ v` (`CoproductContexts.constArrow`) and its ground split `inl ⋆ ↦ v`, `inr ⋆ ↦ v`, the two
arrows of #546's `constantSplitApart`,
1. are `RestrictedContextEquiv`, with no hypothesis;
2. for every context `C` of #550's grammar and all results `E` of `C` on the constant and `E'` of
   `C` on the split that are not `≃_c`, some fixed arrow of `C` is not case-defined
   (`¬ FixedCaseDefined C`);
3. with principal unifiers (`HMGU`), are not `CopairContextEquiv`: some context of #550's grammar
   has results on the two that are not `≃_c`.

By hand: 1 is (b) at the two arrows, which are case-defined and `≃_c` (`constantSplitApart`,
clause 1); 2 is 1, read back; 3 is `constantSplitApart`, clause 3, through #550's adequacy, clause
2 (`CopairContextEquiv` gives `PairingContextEquiv`). So on this pair the relation of #550's
grammar is strictly finer than the restricted one, and what tells the two apart there is a fixed
arrow that is not case-defined. A statement about two named arrows and the relations `≃_c`,
`RestrictedContextEquiv` and `CopairContextEquiv`. -/
def fixtureConstantSplitRestricted : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base) (v : Term signature), κ a = some Fixtures.two →
    κ t = some T → IsValue genSignature T v →
      RestrictedContextEquiv κ a t (CoproductContexts.constArrow v)
          (groundSplit (genValues Fixtures.two) fun _ => v) ∧
        (∀ (a' b' : Nat) (C : CaseArrowContexts.CopairContext κ a t a' b')
          (E E' : RawConstellation signature), C.Sends (CoproductContexts.constArrow v) E →
          C.Sends (groundSplit (genValues Fixtures.two) fun _ => v) E' →
          ¬ EquivC (arrowLocation κ a' b') E E' → ¬ FixedCaseDefined C) ∧
        (HMGU → ¬ CaseArrowContexts.CopairContextEquiv κ a t (CoproductContexts.constArrow v)
          (groundSplit (genValues Fixtures.two) fun _ => v))

/-- **Fixture: a separating context of one former, whose fixed arrow fails only determinacy**
(calibration, proved in `CaseTyped.CaseDefinedContextCalibration`: `fixtureFreshSeparator_holds`;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of #550, item 5: "obtain a smallest
typed separating context"; the brief of this step, item 3: "Say which fixed arrow it uses, and why
it is not case-defined: which clause of CaseArrow fails"): at every typing with an atom `a` of
sort `2` and an atom `t` of a generated type `T`, for every closed value `v` of `T`,
1. `freshPair = [+i(x), −o(y)]`, at `(a, a)`, is a per-star arrow, R_c-shaped and a member of
   `⊢ 2^⊥, 2`, and is not determinate: of `CaseArrow`'s clauses, `RcAdmissible`'s determinacy
   alone fails, so it is not case-defined;
2. for every typing `hp` of it as a per-star arrow, the context of #550's grammar with
   `freshPair` composed in front of the hole (`compLeft`, one former) is not restricted, and every
   constellation that it sends the constant `x ↦ v` to is `≃_c` to no constellation that it sends
   the split to;
3. with principal unifiers (`HMGU`), it sends each of the two to some constellation.

By hand: the result on the constant has one star, `[+i(x), −o(v)]`, R_c-shaped; the result on the
split has two, each relating every value of `2` to `v`, so its splits are ill-shaped and it fails
every test. One former, one sort beyond `T` (`2`), one star in the fixed arrow; the hole alone
does not separate them, being `≃_c`. #546's own separation (`constantSplitApart`, through #537's
closed endpoints) is two-sided and chooses its window classically; this one is written out. -/
def fixtureFreshSeparator : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a t : Nat)
    (T : CaseSort genSignature.Base) (v : Term signature) (ha : κ a = some Fixtures.two),
    κ t = some T → IsValue genSignature T v →
      (PerStarArrow κ a a freshPair ∧ RcShaped κ (arrowPlacement a a) freshPair ∧
        arrowSequent κ a a freshPair ∧
        ¬ Determinate (arrowLocation κ a a) (arrowPlacement a a) freshPair ∧
        ¬ CaseArrow κ a a freshPair) ∧
      ∀ hp : PerStarArrow κ a a freshPair,
        ¬ FixedCaseDefined (CaseArrowContexts.CopairContext.compLeft (b := t) a Fixtures.two
          freshPair ha hp .hole) ∧
        (∀ E E' : RawConstellation signature,
          (CaseArrowContexts.CopairContext.compLeft (b := t) a Fixtures.two freshPair ha hp
            .hole).Sends (CoproductContexts.constArrow v) E →
          (CaseArrowContexts.CopairContext.compLeft (b := t) a Fixtures.two freshPair ha hp
            .hole).Sends (groundSplit (genValues Fixtures.two) fun _ => v) E' →
          ¬ EquivC (arrowLocation κ a t) E E') ∧
        (HMGU → ∃ E E' : RawConstellation signature,
          (CaseArrowContexts.CopairContext.compLeft (b := t) a Fixtures.two freshPair ha hp
            .hole).Sends (CoproductContexts.constArrow v) E ∧
          (CaseArrowContexts.CopairContext.compLeft (b := t) a Fixtures.two freshPair ha hp
            .hole).Sends (groundSplit (genValues Fixtures.two) fun _ => v) E')

end CaseDefinedContexts

end TranscendentalSyntax.MLL.CaseTyped
