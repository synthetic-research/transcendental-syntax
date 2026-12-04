import Experiments.CaseTyped.DirectWitnesses
import Experiments.CaseTyped.Naturals.PMCutsTargets

/-!
# R_c⁺ with N: direct witnesses of actual cuts with no `HMGU`, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the actual
cuts with no `HMGU` that the two focused experiments of the reviews of #559 and #558 ask for. It is
in the naturals' scope because #558's actual cuts (`CaseTyped.Naturals.PMCutsTargets` and its
proofs) and its boundary fixture are there; its first and third statements hold over every sort
signature, as #558's `linearCutExecutions` does. Statement first: this module holds the definitions
and every target as a `def … : Prop`, **with no proof but those a definition needs**. The
statements were committed before any proof (4dfae488); the four targets are now proved, each in
full, in `CaseTyped.Naturals.DirectWitnessesProofs`. Every name is in the namespace
`Naturals.DirectWitnesses`.

**Item 1, the direct arrow's actual cuts** (`directCuts`; the review of #559, 6178183346, item 6: "A
direct two-star representative of distribution can serve as a focused HMGU-free experiment"). The
direct arrow `CaseTyped.DirectWitnesses.distArrow` and #559's inverse `undistArrow` face each other
with linear terms on both sides, so #558's `FacingLinear` holds both ways round; over every sort
signature with a sort oracle, a code and closed values, both cuts have actual executions with no
`HMGU` (#558's `linearCutExecutions`), each `≃_c` to the identity star; so, at every proof of the
statements that #559's `dist` reads, the canonical class has a representative whose two cuts against
the inverse exist with no `HMGU` and whose inverse laws hold through every actual cut. That is not
the canonical construction's own execution with no `HMGU`, and not the owner's composition with no
`HMGU`.

**Item 2, a direct witness outside `FacingLinear`** (`outsideRoute`, `outsideComposite`; the review
of #558, 7391521504, item 5: "`fixtureOutsideRoute` is a boundary of this solver, not a negative
result for cut existence. Its facing nonlinear pair `pair(x,x)=pair(y,y)` is easily unifiable by
hand after scoping; a direct HMGU-free positive witness would be a good next test. General
first-order unification is standard, but a certified bridge must satisfy the exact
scoped/source-grammar contracts").
- *The pair*: #558's boundary pair at N's signature, the diagonal `2 → 2 × 2` (`diagTwo`) and the
  equality test `2 × 2 → 2` (`eqTwo`), the same cells as #558's `PMCuts.calDiagCells sortTwo` and
  `PMCuts.calEqTwoCells`, restated here because that calibration is imported by nothing
  (`diagTwoCells`, `eqTwoCells`). Their facing output and guard `pair(x, x)`, `pair(x, x)` have no
  linear side, so `FacingLinear` fails, and the equality test's guards are not all linear.
- *The explicit principal solution after scoping* (`outsideSolution`): every correct saturated
  diagram of their cut passes through the diagonal's star and the equality test's first star, at
  three vertices `v₀`, `v₁` (the wire) and `v₂`; read in their scopes, the facing pair is
  `pair(x₀, x₀) = pair(x₂, x₂)`, with `xᵥ` the code of `(v, 0)` under `ScopeCode.forFin`. Its
  solution sends `x₂` to `x₀` and the wire's variable to `pair(x₀, x₀)`, and fixes every other
  variable; read back through `liftTerm`, it is a `ScopedEquation.PrincipalFamilySolution` of the
  diagram's equations.
- *An actual execution with no `HMGU`*, by #536's constructor `tableExecution_of_principalFamily`,
  at every relocations of a composite, as #558's step 6 builds one; at the owner's fixed typing, a
  `CompositeExecution 1`.
- *Its relation and its class*: every execution relates each closed value of `2` to `a`, the
  composite of the two functions; and at every proof of #558's class-level interface at N, #558's
  class-level composite of the two classes is the class of every such execution, with that relation.

**A short general family** (`instanceCutExecutions`, with `FacingLinearOrInstance`): every facing
output and guard pair that unifies has a linear side, or one side is an instance of the other. It
contains `FacingLinear` and the boundary pair. Over every sort signature, a cut with it has an
actual execution with no `HMGU`: #538's unifier at a linear side, as #558's step 5, and the matcher
at an instance, which is a principal solution. Guards that repeat a variable of a finite sort
against an output that is neither linear nor an instance of them, as `pair(x, x)` against
`pair(pair(y, z), pair(z, y))`, are outside it: they need a unifier for two nonlinear terms.

**The two existences, never mixed.** `directCuts`, `outsideRoute` and `instanceCutExecutions` are
existences of actual executions of given representatives, `IsExecution` unchanged, with no `HMGU`.
`outsideComposite`'s second clause is about #558's class-level composite, at every proof of
`PMCuts.ClassExecutionsAt natSignature`: existence on classes, a separate lane, not substituted for
the owner's hypothesis.

**Which equality each statement is about.** `≃_c` of representatives (`EquivC`) and equalities of
classes (`ArrowQuotientHom`) in `directCuts` and `outsideComposite`; equalities of scoped terms
(`ScopedEquation.PrincipalFamilySolution`'s substitution, read through `liftTerm`) in
`outsideRoute`; equalities of relations between closed terms in `outsideComposite`.

**Source contract.**
- The reviews quoted above: of #559 (6178183346), item 6; of #558 (7391521504), item 5.
- #558's statements (`CaseTyped.Naturals.PMCutsTargets`): `LinearGuards` (l. 198), `FacingLinear`
  (l. 207), `CutOf` (l. 218), `inScope` (l. 226), `wireEquations` (l. 296), `principalFactorisation`
  (l. 352), `linearCutExecutions` (l. 401), `ClassExecutionsAt` (l. 420), `classComp` (l. 433); its
  calibration (`CaseTyped.Naturals.PMCutsCalibration`): `calDiagCells` (l. 78), `calEqTwoCells`
  (l. 201), `fixtureOutsideRoute` (l. 293).
- #536's constructor `tableExecution_of_principalFamily` (`CaseTyped.CutDischarge`, l. 3706); the
  main library's `ScopedEquation.PrincipalFamilySolution`
  (`TranscendentalSyntax/PrincipalUnification.lean`, l. 175) and `ScopeCode.forFin`
  (`TranscendentalSyntax/ScopedReification.lean`, l. 31).
- #559's `undistArrow` and `dist` (`CaseTyped.ArrowQuotientDistributive`, ll. 217 and 187), and the
  direct arrow (`CaseTyped.DirectWitnesses`).

**What is not claimed.**
- *The owner's `arrowQuotientExecutionsAt` with no `HMGU`*, at N or anywhere: the cuts here are of
  given pairs, and the family is a sufficient condition.
- *A general first-order unifier*: the only unifiers are #538's, at a linear side, and the matcher
  of an instance, written out. Nothing is said of a facing pair outside the family.
- *An execution of #559's canonical construction with no `HMGU`*, or the owner's composition with no
  `HMGU`.
- *A category beyond the owner's*: #560's category on the classes at N is open and not used.
- *Anything about dependent or higher types*, identity types or univalence; no closure of C3 or
  B1.5.
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution`, the owner's
  hypotheses, #558's or #559's statements, or the statement of an existing theorem: every
  declaration here is new.

**Reading choices.**
- *#558's boundary pair is restated cell for cell* (`diagTwoCells`, `eqTwoCells`): its calibration
  module is imported by nothing, and stays so.
- *A facing pair is read at its scoped form*, `inScope` at the diagram's vertices, as #558's route
  reads it; the explicit solution is given at that form, unscoped, and read back through `liftTerm`.
- *The diagram clause quantifies over every relocations of a composite*, and the owner's
  `CompositeExecution 1` takes R00's root ones.
- *An instance is one-sided*: `t = uσ` for a substitution `σ`, or `u = tσ`, matching and not
  unification; the two terms' variables are then kept apart by their scopes.

**Choice.** No `Classical.choice` in `diagTwoCells`, `eqTwoCells`, `diagTwo`, `eqTwo`,
`outsideSolution` and `FacingLinearOrInstance`. The targets mention executions, the cut union or
`CompositeExecution`, which use it through `SiteRelocation.relocate` and
`LocalisedStellar.freezeRay`, as the base's statements do; `outsideComposite` also through #558's
`classComp`, which chooses by `Classical.choose`. Choice is existence here, not a runnable
normalisation algorithm.

**Ledger** (plan §4). Scope: naturals. Calibration, the boundary pair's data, definitions of a
specification (lean target): `diagTwoCells`, `eqTwoCells`, `diagTwo` and `eqTwo` (G3.PM). Support,
definitions of a specification (lean target): `outsideSolution` (G3.PM) and `FacingLinearOrInstance`
(S0.exec). Targets (generated, lean proved, each by its `X_holds`): `directCuts` (G1.comp, given
S0.*, S1.syntax and S1.wire: cuts enter, and `dist`'s pairings and copairing in its last
clause); `outsideRoute` and `outsideComposite` (G3.PM, given S0.*, S1.wire and S3.N);
`instanceCutExecutions` (G3.PM, given S0.* and S1.wire, over every sort signature). No `L.hMGU`: no
statement takes it.

**Imports.** `CaseTyped.DirectWitnesses`, for the direct arrow, and through it #559's statements;
`CaseTyped.Naturals.PMCutsTargets`, for #558's predicates and class-level interface, and through it
N's signature, `cellSplit`, the composite's cut union and the owner. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar
open ArrowQuotientUniversal (InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)

namespace DirectWitnesses

/-! ## Item 1: the direct arrow's actual cuts against the inverse -/

/-- **The statement: the direct arrow's cuts against the inverse, with no `HMGU`** (target, proved
in `CaseTyped.Naturals.DirectWitnessesProofs`: `Naturals.DirectWitnesses.directCuts_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #559, 6178183346, item 6: "A direct
two-star representative of distribution can serve as a focused HMGU-free experiment"):
1. *a linear side at every facing pair, both ways round*: #558's `FacingLinear` holds for the direct
   arrow against #559's `undistArrow`, and for `undistArrow` against the direct arrow;
2. *actual cuts and the inverse laws through them*: over every sort signature with a sort oracle, a
   code of its sorts and a closed value of each sort, at every three sorts, the wired cut of the
   direct arrow against `undistArrow` has an execution `≃_c` to the identity star, and so has the
   cut the other way round;
3. *what it gives*: at every proof of the statements that #559's `dist` reads, the canonical class
   has a representative whose two cuts against `undistArrow` have executions and every execution of
   either is `≃_c` to the identity star.

Existences of actual executions, `IsExecution` unchanged, with no `HMGU`; `≃_c` and equalities of
classes. Not the canonical construction's own execution with no `HMGU`: in the review's words,
"showing its relation equals the canonical class is not by itself a proof of HMGU-free execution
of the canonical construction"; and not the owner's composition with no `HMGU`. -/
def directCuts : Prop :=
  PMCuts.FacingLinear CaseTyped.DirectWitnesses.distArrow ArrowQuotientDistributive.undistArrow ∧
    PMCuts.FacingLinear ArrowQuotientDistributive.undistArrow CaseTyped.DirectWitnesses.distArrow ∧
    (∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) → ∀ A B C : CaseSort S.Base,
        (∃ E, CompositeExecution 1 CaseTyped.DirectWitnesses.distArrow
            ArrowQuotientDistributive.undistArrow E ∧
          EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
            (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow) ∧
        ∃ E, CompositeExecution 1 ArrowQuotientDistributive.undistArrow
            CaseTyped.DirectWitnesses.distArrow E ∧
          EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C)) (.prod A (.sum B C))) 0 1)
            E Fixtures.idArrow) ∧
    ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) →
      ∀ (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
        (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
        (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
        (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base),
        ∃ F : ArrowQuotientRep (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)),
          ArrowQuotientHom.ofRep F =
              ArrowQuotientDistributive.dist hj hk hkc hπ hpc hpk hex hA hc A B C ∧
            (∃ E, CompositeExecution 1 F.1 ArrowQuotientDistributive.undistArrow E) ∧
            (∃ E, CompositeExecution 1 ArrowQuotientDistributive.undistArrow F.1 E) ∧
            (∀ E, CompositeExecution 1 F.1 ArrowQuotientDistributive.undistArrow E →
              EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
                (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow) ∧
            ∀ E, CompositeExecution 1 ArrowQuotientDistributive.undistArrow F.1 E →
              EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C))
                (.prod A (.sum B C))) 0 1) E Fixtures.idArrow

/-! ## Item 2: a direct witness outside `FacingLinear`

#558's boundary pair, restated cell for cell, and the explicit principal solution of its cut. -/

/-- **The cell of the diagonal `2 → 2 × 2`** (calibration; ledger G3.PM): `[+i(x), −o(pair(x, x))]`,
`x` of sort `2`; #558's `PMCuts.calDiagCells sortTwo`, restated. No choice. -/
def diagTwoCells : List (SortCtx natSignature × Term signature × Term signature) :=
  [(fun _ => some sortTwo, X, pairTerm X X)]

/-- **The cells of the equality test `2 × 2 → 2`** (calibration; ledger G3.PM): `pair(x, x) ↦ a`,
`pair(a, b) ↦ b` and `pair(b, a) ↦ b`, `x` of sort `2`; the first guard repeats `x`, a variable of
the finite sort `2`. #558's `PMCuts.calEqTwoCells`, restated. No choice. -/
def eqTwoCells : List (SortCtx natSignature × Term signature × Term signature) :=
  [(fun _ => some sortTwo, pairTerm X X, valueA),
    (fun _ => none, pairTerm valueA valueB, valueB),
    (fun _ => none, pairTerm valueB valueA, valueB)]

/-- **The diagonal `2 → 2 × 2`, as a constellation** (calibration; ledger G3.PM): the split of its
cell, #558's `PMCuts.calDiagTwo`'s constellation. No choice. -/
def diagTwo : RawConstellation signature := cellSplit diagTwoCells

/-- **The equality test `2 × 2 → 2`, as a constellation** (calibration; ledger G3.PM): the split of
its cells, #558's `PMCuts.calEqTwo`'s constellation. No choice. -/
def eqTwo : RawConstellation signature := cellSplit eqTwoCells

/-- **The explicit principal solution of a diagram through the boundary pair, unscoped** (support;
ledger G3.PM; the review of #558, 7391521504, item 5: "easily unifiable by hand after scoping"): at
a diagram with `n` vertices, the diagonal's star at `v₀`, the wire at `v₁` and the equality test's
first star at `v₂`, write `xᵥ` for the code of `(v, 0)` under `ScopeCode.forFin n`; the facing
pair, read in its scopes, is `pair(x₀, x₀) = pair(x₂, x₂)`, with the wire's variable `x₁` between.
The solution sends `x₁` to `pair(x₀, x₀)` and `x₂` to `x₀`, and fixes every other variable. Given,
not searched for. No choice. -/
def outsideSolution (n : Nat) (v₀ v₁ v₂ : Fin n) : Nat → Term signature := fun z =>
  if z = (ScopeCode.forFin n).encode v₁ 0 then
    pairTerm (.var ((ScopeCode.forFin n).encode v₀ 0)) (.var ((ScopeCode.forFin n).encode v₀ 0))
  else if z = (ScopeCode.forFin n).encode v₂ 0 then .var ((ScopeCode.forFin n).encode v₀ 0)
  else .var z

/-- **Every facing pair that unifies has a linear side, or one side is an instance of the other**
(support; ledger S0.exec; the review of #558, 7391521504, item 5): for every output `t` of a star
of `f`, at `(1, [])`, and every guard `u` of a star of `g`, at `(0, [])`, that unify with their
variables apart (`LocalisedStellar.Unifiable`), `t` or `u` is linear, or `t = uσ` or `u = tσ` for
some substitution `σ`. It contains #558's `FacingLinear` and the boundary pair. A sufficient
condition, not a necessary one. No choice. -/
def FacingLinearOrInstance (f g : RawConstellation signature) : Prop :=
  ∀ k q t j q' u, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
    g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      LocalisedStellar.Unifiable t u →
        LinearTerm t ∨ LinearTerm u ∨ (∃ σ, t = Term.subst σ u) ∨ ∃ σ, u = Term.subst σ t

/-- **The statement: a direct witness outside `FacingLinear`, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.DirectWitnessesProofs`: `Naturals.DirectWitnesses.outsideRoute_holds`; ledger
G3.PM, given S0.*, S1.wire and S3.N; the review of #558, 7391521504, item 5: "a direct HMGU-free
positive witness would be a good next test … a certified bridge must satisfy the exact
scoped/source-grammar contracts"), at N's signature, for #558's boundary pair:
1. *the representatives*: the diagonal is a case-defined arrow `2 → 2 × 2`, and the equality test
   one `2 × 2 → 2`, at the owner's fixed typing;
2. *outside #558's solver*: `FacingLinear` fails at them, and the equality test's guards are not
   all linear; *inside the family*: `FacingLinearOrInstance` holds;
3. *the explicit principal solution after scoping*: at every relocations of a composite, every
   correct saturated diagram of the cut union has three vertices, at the diagonal's star (`0`), the
   wire (`2`) and the equality test's first star (`1`), and no other; and a
   `ScopedEquation.PrincipalFamilySolution` of its equations whose substitution is
   `outsideSolution`, read back through `liftTerm`;
4. *an actual execution*: at every relocations of a composite, the wired cut has an execution
   (`WiredCutExecution`), built by #536's constructor from these solutions; at the owner's fixed
   typing, a `CompositeExecution 1`.

The exact contracts: the cut union and `DualD` of the base, `CorrectSaturated` diagrams,
`ScopeCode.forFin` and `liftTerm`, the library's `ScopedEquation.PrincipalFamilySolution`, and
`IsExecution` unchanged. No `HMGU`, and no general unifier: the solution is written out. In the
review's words, `fixtureOutsideRoute` "is a boundary of this solver, not a negative result for cut
existence". -/
def outsideRoute : Prop :=
  CaseArrow (arrowQuotientTyping (S := natSignature) sortTwo (.prod sortTwo sortTwo)) 0 1
      diagTwo ∧
    CaseArrow (arrowQuotientTyping (S := natSignature) (.prod sortTwo sortTwo) sortTwo) 0 1 eqTwo ∧
    ¬ PMCuts.FacingLinear diagTwo eqTwo ∧ ¬ PMCuts.LinearGuards eqTwo ∧
    FacingLinearOrInstance diagTwo eqTwo ∧
    (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∀ δ : LinkDiagram (compositeUnion 1 ρ₀ ρ₁ diagTwo eqTwo) DualD, δ.CorrectSaturated →
        ∃ v₀ v₁ v₂ : Fin δ.graph.vertexCount,
          δ.map.vertex v₀ = 0 ∧ δ.map.vertex v₁ = 2 ∧ δ.map.vertex v₂ = 1 ∧
            (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) ∧
            ∃ w : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y,
              w.substitution v y = liftTerm δ.connected.1
                (outsideSolution δ.graph.vertexCount v₀ v₁ v₂
                  ((ScopeCode.forFin δ.graph.vertexCount).encode v y))) ∧
    (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∃ E, WiredCutExecution (.negAtom 1) (2, []) (3, []) (ρ₀.relocate diagTwo)
        (ρ₁.relocate eqTwo) E) ∧
    ∃ E, CompositeExecution 1 diagTwo eqTwo E

/-- **The statement: the boundary pair's composite, its relation and its class** (target, proved
in `CaseTyped.Naturals.DirectWitnessesProofs`: `Naturals.DirectWitnesses.outsideComposite_holds`;
ledger G3.PM, given S0.*, S1.wire and S3.N; the review of #558, 7391521504, item 5), at N's
signature:
1. *its relation*: every execution `E` of the wired cut of the diagonal against the equality test
   relates each closed value of `2` to `a`, and nothing else: the composite of the two functions,
   `x ↦ (x, x) ↦ a`; an equality of relations, by Lemma A at N, which takes no `HMGU`;
2. *its class*: at every proof of #558's class-level interface at N (`PMCuts.ClassExecutionsAt`),
   #558's class-level composite of the two classes is the class of every such execution, and its
   relation is the one of clause 1; equalities of `≃_c`-classes and of relations.

Existence on classes is #558's separate lane: `classComp` reads `ClassExecutionsAt`, not the owner's
hypothesis, and nothing here is substituted for it. No `HMGU`. -/
def outsideComposite : Prop :=
  (∀ E : RawConstellation signature, CompositeExecution 1 diagTwo eqTwo E → ∀ x z,
      arrowQuotientRel (S := natSignature) sortTwo sortTwo E x z ↔
        IsValue natSignature sortTwo x ∧ z = valueA) ∧
    ∀ (hcl : PMCuts.ClassExecutionsAt natSignature)
      (hf : CaseArrow (arrowQuotientTyping (S := natSignature) sortTwo (.prod sortTwo sortTwo)) 0 1
        diagTwo)
      (hg : CaseArrow (arrowQuotientTyping (S := natSignature) (.prod sortTwo sortTwo) sortTwo) 0 1
        eqTwo),
      (∀ E : ArrowQuotientRep (S := natSignature) sortTwo sortTwo,
        CompositeExecution 1 diagTwo eqTwo E.1 →
          PMCuts.classComp hcl (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
              (ArrowQuotientHom.ofRep ⟨diagTwo, hf⟩) (ArrowQuotientHom.ofRep ⟨eqTwo, hg⟩) =
            ArrowQuotientHom.ofRep E) ∧
      ∀ x z, NatHom.rel (PMCuts.classComp hcl
          (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
          (ArrowQuotientHom.ofRep ⟨diagTwo, hf⟩) (ArrowQuotientHom.ofRep ⟨eqTwo, hg⟩)) x z ↔
        IsValue natSignature sortTwo x ∧ z = valueA

/-- **The statement: a short general family, beside the witness** (target, proved in
`CaseTyped.Naturals.DirectWitnessesProofs`: `Naturals.DirectWitnesses.instanceCutExecutions_holds`;
ledger G3.PM, given S0.* and S1.wire; the review of #558, 7391521504, item 5), over every sort
signature:
1. *it contains #558's domain*: `FacingLinear` gives `FacingLinearOrInstance`;
2. *a cut*: every cut (`PMCuts.CutOf`) whose facing pairs that unify have a linear side or one side
   an instance of the other has an execution of its wired cut (`WiredCutExecution`), by #536's
   constructor, each diagram's principal solution #538's unifier at a linear side, as in #558's
   step 5, or the matcher at an instance, extended at the wire's variable;
3. *at the owner's fixed typing*: every two representatives `f : A → B` and `g : B → C` with
   `FacingLinearOrInstance` have an execution of their wired cut (`CompositeExecution 1`).

For every such pair: the owner's hypothesis restricted to them, and not `arrowQuotientExecutionsAt`,
which quantifies over every pair. A sufficient condition, not a general unifier: a facing pair of
two nonlinear terms neither of which is an instance of the other is outside it. No `HMGU`. -/
def instanceCutExecutions : Prop :=
  (∀ f g : RawConstellation signature, PMCuts.FacingLinear f g → FacingLinearOrInstance f g) ∧
    (∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
        (B : CaseSort S.Base) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
        PMCuts.CutOf κ a b c B ρ₀ ρ₁ f g → FacingLinearOrInstance f g →
        ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
    ∀ (S : SortSignature) (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B)
      (g : ArrowQuotientRep B C), FacingLinearOrInstance f.1 g.1 →
        ∃ E, CompositeExecution 1 f.1 g.1 E

end DirectWitnesses

end TranscendentalSyntax.MLL.CaseTyped.Naturals
