import Experiments.CaseTyped.Naturals.Category
import Experiments.CaseTyped.Naturals.PMUnification

/-!
# R_c⁺ with N: actual cuts of linear PM representatives with no `HMGU`, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the last item
of P3's queue from the review of #542 (6171532939, item 8 (iv)): "pursue HMGU-free actual cuts of
linear PM representatives using #538's principal unification and #536's representative-family
constructor. A construction by equivalent linear representatives might give a new existence
hypothesis on CLASSES but not the owner's present arrowQuotientExecutionsAt, which quantifies over
EVERY case-defined representative. If needed design a weaker class-level existence interface and
prove compatibility when both hold; don't weaken the all-witness operational laws silently or claim
direct PM closure solves existence". Statement first: this module holds the definitions and every
target as a `def … : Prop`, **with no proof but those a definition needs**, and nothing here is a
hypothesis of a definition of an existing module. The statements were committed before any proof;
the nine targets are now proved, each in full, in `CaseTyped.Naturals.PMCutsProofs`, each as
`PMCuts.X_holds`, in the route's order. Every name is in the namespace `PMCuts`.

**The route, in the review of #538's order** (6169801694, item 7: "linear PM cell outputs/guards,
apart scoped variables, wire equations and pads, all correct saturated diagram classes,
factorization in ScopedEquation.PrincipalFamilySolution, then representative-family construction
as in #536. Do not infer raw execution existence from pmCompPresentation"). A cut is the wired
cut `f ⊎ K ⊎ g` of `f : A → B` and `g : B → C`, at relocations of a composite (`CutOf`).
1. `PMCuts.cellOutputsGuards`, *linear PM cell outputs and guards*: the split of a presentation
   with linear guards has linear guards (the linear PM representatives); and every correct
   saturated diagram of a cut is the chain of a star `k` of `f`, the wire, and a star `j` of `g`,
   whose output `t` and guard `u` are terms of `T_B`, one of them linear when every facing pair has
   a linear side (`FacingLinear`), `u` when `g`'s guards are linear (`LinearGuards`).
2. `PMCuts.apartScopedVariables`, *apart scoped variables*: read through `ScopeCode.forFin` at two
   distinct vertices (`inScope`), `t` and `u` share no variable, neither holds a variable of a
   third vertex, both are terms of `T_B` under one joined context, and linearity is kept.
3. `PMCuts.wireEquations`, *wire equations and pads*: an unscoped substitution solves the
   diagram's equations, reified, exactly when it sends `t`, the wire's variable and `u` to one
   term. The wire carries its variable `X` on both edges; the pads of the two stars meet no edge,
   so they add no equation.
4. `PMCuts.diagramClasses`, *all the correct saturated diagram classes*: each correct saturated
   diagram passes through a solvable pair of stars (`SolvablePair`), each solvable pair is passed
   through by one, and two are isomorphic exactly when they pass through the same pair.
5. `PMCuts.principalFactorisation`, *the factorisation in
   `ScopedEquation.PrincipalFamilySolution`*: an unscoped substitution that solves a family of
   scoped equations, reified, and through which every unscoped solution factors, read back through
   `liftTerm`, is a `ScopedEquation.PrincipalFamilySolution` of the family; and every correct
   saturated diagram of a cut with a linear side has one, given explicitly by #538's principal
   unifier (`pmUnified_of_linear`, `PMPrincipal`), extended at the wire's variable.
6. `PMCuts.linearCutExecutions`, *the representative-family construction, as in #536*: a cut whose
   facing pairs have a linear side has an actual execution (`WiredCutExecution`), the frozen
   outputs of one diagram for each solvable pair under those principal solutions
   (`tableExecution_of_principalFamily`'s construction); at the owner's fixed typing, every two
   representatives `f`, `g` whose facing pairs have a linear side, in particular every `f` and
   every `g` with linear guards, have an execution of their wired cut (`CompositeExecution`).

**The two existences, never mixed.**
- *For every representative*: the owner's present hypothesis `arrowQuotientExecutionsAt S`, the
  existence of an execution for every two case-defined representatives. The route does not give
  it: `pmUnified_of_linear` unifies a term with a linear pattern apart from it, and a
  representative may have a guard that repeats a variable of a finite sort, facing an output that
  does too. Target 6 is the owner's hypothesis restricted to the pairs with a linear side at every
  facing pair, for every such pair; it does not claim the rest.
- *On classes*: `PMCuts.ClassExecutionsAt S`, a weaker interface: for every two classes, some
  representatives of them have an execution of their wired cut. Composition on the classes reads
  it (`PMCuts.classComp`), with Lemma A. At N it holds with no `HMGU`
  (`PMCuts.classExecutionsNat`): every class has a representative with linear guards, the split of
  a linear presentation of its relation, and every representative cuts it.
- *Compatibility* (`PMCuts.classComposition`): the owner's hypothesis gives the class-level one;
  every actual cut of any representatives computes the class-level composite, given congruence;
  when both hypotheses hold, the owner's composite and the class-level one are the same class; and
  the relation of the class-level composite is the relational composite. At N
  (`PMCuts.classCompositionNat`): the class-level composite exists with no `HMGU`, its relation is
  the relational composite, and under `HMGU` it is the composition of `natCaseArrowCategory hMGU`.
No all-witness operational law changes: Lemma A, congruence, the unit and associativity statements
and Result S are the owner's, read as they are.

**Which equality each statement is about.**
- *Targets 1–4*: equalities of terms, of vertex labels and of payloads; target 4 also
  `LinkDiagram.IsoRel`, the isomorphism of diagrams, which is how `IsExecution` counts classes.
- *Target 5*: equalities of scoped terms (`ScopedTerm`), the principal solution's substitution
  read off `θ` through `liftTerm`.
- *Target 6*: existence of a constellation `E` with `WiredCutExecution` or `CompositeExecution`;
  `E` is an actual execution, defined by `IsExecution` as every other one is.
- *The class-level targets*: equalities of `≃_c`-classes (`ArrowQuotientHom`), the owner's
  quotient; equalities of relations between closed terms for the relation clauses. `≃_c` is not
  the finer contextual equality of the contexts with pairing.

**Where `HMGU` is.** No statement here takes `HMGU` as a hypothesis of a cut's existence. Only
`PMCuts.classCompositionNat`'s last clause mentions it, to compare with the composition of
`natCaseArrowCategory hMGU`, which takes it. `HMGU` is a hypothesis of existence only.

**Source contract.**
- The review of #542 (6171532939), item 8 (iv), quoted above; the review of #538 (6169801694),
  item 7, quoted above, and its item 2 ("pmCompPresentation gives each output guard a first-cell
  specialization, not a named bijection to compatible input cell pairs"); the review of #551
  (6175459804), item 6: "Keep the no-HMGU composite existence problem separate and distinguish
  every representative from class-level existence".
- `CaseTyped.Naturals.PMUnification`: `PMPrincipal` (l. 224), `PMKeepsLinear` (l. 320),
  `PMUnified` (l. 401), `pmUnified_of_linear` (l. 536); `pmCompCell` (l. 771) and
  `pmCompPresentation` (l. 943), read and not used for existence.
- `CaseTyped.Naturals.Presentations`: `CellRel` (l. 228), `cellSplit` (l. 383),
  `caseArrow_cellSplit` (l. 608); `CaseTyped.Naturals.PM`: `isPMFunction_of_caseArrow` (l. 514),
  `exists_caseArrow_of_isPMFunction` (l. 538); `IsPMFunction` (`CaseTyped.Naturals.Targets`,
  l. 781).
- #536's representative-family constructor, `tableExecution_of_principalFamily`
  (`CaseTyped.CutDischarge`, l. 3706); the main library's `ScopedEquation.PrincipalFamilySolution`
  (`TranscendentalSyntax/PrincipalUnification.lean`, l. 175).
- The owner's `arrowQuotientExecutionsAt` (`CaseTyped.ArrowQuotient`, l. 289), Lemma A (l. 297)
  and congruence (l. 307); `IsExecution` (`CaseTyped.Execution`, l. 249) and `HMGU` (l. 267); the
  one use of `HMGU` in the base's existence proofs, `exists_fin_of_singleMGU`
  (`CaseTyped.ChainExecutions`, l. 1667, in `SiteChain.exists_execution_of_choices`, l. 1651).
- The composite's diagrams: `composite_line_perStar` (`CaseTyped.Composition`, l. 865),
  `composite_solves_iff_perStar` (l. 909), `composite_cover_perStar_at` (l. 2518),
  `SolvablePair` (l. 2969).
- IK's report, l. 79 (PM's presentations, "a finite partition of V_A into instance sets of linear
  patterns, with output terms over each pattern's variables") and §1.5, l. 297 ("every arrow is
  ≃_c to a presentation with linear, N-sorted guards"). Read-only in the Gate 0 notes
  (reports/IK-final-report.md).

**Reading choices, where the sources leave room.**
- *"Linear PM representatives" are the representatives whose guards are linear*
  (`LinearGuards`): the splits of PM's presentations are. The cut needs less: at every facing pair
  of an output of `f` and a guard of `g`, one side linear (`FacingLinear`), the exact domain of
  #538's unifier, which unifies a term with a linear pattern apart from it. Target 6 states both.
- *The first factor is any representative* when the second has linear guards: the term side of
  #538's unifier may repeat variables (the diagonal's `pair(x, x)`).
- *The steps are stated for per-star arrows* (`PerStarArrow`), as the base's composite lemmas are
  since HD4e; an R_c-shaped arrow is one (`perStarArrow_of_rcShaped`), and the owner's
  representatives are R_c-shaped. Target 6 is restated at the owner's fixed typing.
- *A term in the scope of a vertex* (`inScope`) is the term with its variable `y` renamed to the
  code of `(v, y)` under `ScopeCode.forFin n`, as the reified equations of a diagram read it
  (`ScopedTerm.toSource_fromTerm`); the wire's variable is the code of `(v₁, 0)`, `X` being the
  variable `0`.
- *A diagram passes through the pair `(k, j)`* (`PassesThrough`) when it has vertices at the star
  `k` of `f` and the star `j` of `g`, numbered `4k` and `2j + 1` in the cut union, as
  `composite_line_perStar` numbers them.
- *The class-level interface takes statements, not data*, as the owner's operations do:
  `ClassExecutionsAt S` is a proposition, and `classComp` chooses, by `Classical.choose`, the
  representatives and the execution it names. Two proofs of it give one `classComp`, by proof
  irrelevance.

**What is not claimed.**
- *The owner's present hypothesis* `arrowQuotientExecutionsAt S` at any signature, N included: it
  quantifies over every representative, and the route reaches the pairs with a linear side only.
- *That `pmCompPresentation` gives executions*: it composes presentations, lists of cells, with no
  execution; no statement here infers an execution from it.
- *Most general unifiers in general*, or that a cut with no linear side at a facing pair has no
  execution: nothing is said of those pairs.
- *The category laws of the class-level composite with no `HMGU`*: its unit and associativity
  equations are not stated; under `HMGU` they are the owner's, the two composites being one.
- *Exhaustiveness, a canonical presentation, or a count of an execution's occurrences*, beyond
  the classes of target 4.
- *A natural-number object, recursion, an internal empty type*, or anything about dependent or
  higher types, identity types or univalence; and no closure of C3 or B1.5.
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution`, the owner's
  hypotheses or the statement of an existing theorem: every declaration here is new.

**Choice.** `LinearGuards`, `FacingLinear`, `CutOf`, `inScope` and `PassesThrough` use no
`Classical.choice`, nor does the statement `apartScopedVariables`, which mentions no diagram.
`classComp` chooses its representatives and execution by `Classical.choose`. The statements that
mention the cut union, an execution or a diagram's output (`compositeUnion`, `WiredCutExecution`,
`CompositeExecution`, the owner's statements) use it through `SiteRelocation.relocate` and
`LocalisedStellar.freezeRay`, as the base's do: `cellOutputsGuards`, `wireEquations`,
`diagramClasses`, `principalFactorisation`, `linearCutExecutions`, `ClassExecutionsAt`,
`classComposition` and `classExecutionsNat`; `classCompositionNat` also through Result S and the
chosen composite of `NatHom.comp`.

**Ledger** (plan §4). Scope: naturals. Support: `PMCuts.LinearGuards`, `PMCuts.FacingLinear`,
`PMCuts.CutOf`, `PMCuts.inScope` and `PMCuts.PassesThrough` (S0.exec); `PMCuts.ClassExecutionsAt`
and `PMCuts.classComp` (G1.comp, given S0.* and S1.wire). Targets (kind generated, lean proved:
each is proved in `CaseTyped.Naturals.PMCutsProofs`): `PMCuts.cellOutputsGuards`,
`PMCuts.wireEquations`, `PMCuts.diagramClasses`, `PMCuts.principalFactorisation` and
`PMCuts.linearCutExecutions` (G3.PM, given S0.* and S1.wire: a cut enters);
`PMCuts.apartScopedVariables` (G3.PM, given S0.*); `PMCuts.classComposition` (G3.PM, given S0.*
and S1.wire, over every sort signature); `PMCuts.classExecutionsNat` (G3.PM, given S0.*, S1.wire
and S3.N); and `PMCuts.classCompositionNat` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N: its last
clause compares with the composition under `HMGU`). Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.Naturals.Category`, for the category at N (`NatHom`, `NatHom.rel`,
`NatHom.comp`, N's sort oracle, code and values), and through it `CaseTyped.ArrowQuotientProofs`
(the owner, `arrowQuotientLemmaA_at`), `CaseTyped.Composition` (`compositeUnion`, `SolvablePair`,
`PerStarArrow`), `CaseTyped.ChainExecutions` (`liftTerm`) and `CaseTyped.Naturals.PM`
(`cellSplit`); `CaseTyped.Naturals.PMUnification`, for `PMPrincipal`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace PMCuts

/-! ## The linearity of a cut's facing payloads -/

/-- **The guards of a constellation are linear** (support; ledger S0.exec; IK report l. 79,
"instance sets of linear patterns"): every `+` ray at the arrows' input `(0, [])` has a linear
payload (`LinearTerm`). The split of a presentation of PM has the presentation's guards, so these
are the linear PM representatives. No choice. -/
def LinearGuards (g : RawConstellation signature) : Prop :=
  ∀ j q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) → LinearTerm u

/-- **Every facing output and guard of a cut has a linear side** (support; ledger S0.exec; the
review of #538, 6169801694, item 7: "linear PM cell outputs/guards"): for every output `t` of a
star of `f`, at `(1, [])`, and every guard `u` of a star of `g`, at `(0, [])`, `t` or `u` is
linear. The exact domain of #538's unifier (`pmUnified_of_linear`), a term against a linear
pattern apart from it. It holds when `g`'s guards are linear (`LinearGuards`), whatever `f`. No
choice. -/
def FacingLinear (f g : RawConstellation signature) : Prop :=
  ∀ k q t j q' u, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
    g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      LinearTerm t ∨ LinearTerm u

/-! ## The setting of a cut -/

/-- **A cut of two per-star arrows, at relocations of a composite** (support; ledger S0.exec):
`f : A → B` and `g : B → C` per-star arrows at the atoms `a`, `b` and `c` of `κ`, the cut sort
`κ b = some B`, each with a star, and `ρ₀`, `ρ₁` relocations of a composite
(`CompositeRelocations`). The base's composite lemmas take these, one by one. No choice. -/
def CutOf {S : SortSignature} (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
    (B : CaseSort S.Base) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature) : Prop :=
  κ b = some B ∧ PerStarArrow κ a b f ∧ (∃ k, (f k).isSome = true) ∧ PerStarArrow κ b c g ∧
    (∃ j, (g j).isSome = true) ∧ CompositeRelocations ρ₀ ρ₁

/-- **A term in the scope of the vertex `v` of a diagram with `n` vertices** (support; ledger
S0.exec): its variable `y` renamed to the code of `(v, y)` under `ScopeCode.forFin n`, as a
diagram's reified equations read a star's payload (`ScopedTerm.toSource_fromTerm`). No choice. -/
def inScope (n : Nat) (v : Fin n) (t : Term signature) : Term signature :=
  Term.subst (fun y => .var ((ScopeCode.forFin n).encode v y)) t

/-- **A diagram passes through the star `k` of `f` and the star `j` of `g`** (support; ledger
S0.exec): it has a vertex at the star `4k` of the cut union, `f`'s star `k`, and one at `2j + 1`,
`g`'s star `j`, as `composite_line_perStar` numbers them. No choice. -/
def PassesThrough {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)
    (k j : Nat) : Prop :=
  ∃ v₀ v₂ : Fin δ.graph.vertexCount, δ.map.vertex v₀ = 4 * k ∧ δ.map.vertex v₂ = 2 * j + 1

/-! ## The route, in the review of #538's order -/

/-- **The statement, step 1: linear PM cell outputs and guards** (target, proved in
`CaseTyped.Naturals.PMCutsProofs`: `PMCuts.cellOutputsGuards_holds`; ledger G3.PM, given S0.* and
S1.wire; the review of #538, 6169801694, item 7: "linear PM cell outputs/guards"):
1. *the linear PM representatives*: over every sort signature, the split of a list of cells whose
   guards are linear (`cellSplit`) has linear guards;
2. *the cells a diagram meets*: for every cut (`CutOf`), every correct saturated diagram `δ` of
   the cut union has exactly three vertices: `v₀` at a star `k` of `f`, `v₁` at the wire and `v₂`
   at a star `j` of `g`; the star `k` has an output `t` and the star `j` a guard `u`, terms of
   `T_B` under sort contexts `Γ` and `Γ'`, those that type the two stars; and if every facing pair
   has a linear side (`FacingLinear`), `t` or `u` is linear.
Equalities of vertex labels and of rays; typing; linearity. No `HMGU`, and no execution. -/
def cellOutputsGuards : Prop :=
  (∀ (S : SortSignature) (cells : List (SortCtx S × Term signature × Term signature)),
      (∀ c ∈ cells, LinearTerm c.2.1) → LinearGuards (cellSplit cells)) ∧
    ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat) (B : CaseSort S.Base)
      (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature), CutOf κ a b c B ρ₀ ρ₁ f g →
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
        ∃ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k j q q' : Nat) (t u : Term signature)
          (Γ Γ' : SortCtx S),
          δ.map.vertex v₀ = 4 * k ∧ δ.map.vertex v₁ = 2 ∧ δ.map.vertex v₂ = 2 * j + 1 ∧
          (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) ∧
          f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
          g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
          InT S Γ B t ∧ InT S Γ' B u ∧ (FacingLinear f g → LinearTerm t ∨ LinearTerm u)

/-- **The statement, step 2: apart scoped variables** (target, proved in
`CaseTyped.Naturals.PMCutsProofs`: `PMCuts.apartScopedVariables_holds`; ledger G3.PM, given S0.*;
the review of #538, 6169801694, item 7: "apart scoped variables"), over every sort signature: for
three distinct vertices `v₀`, `v₁` and `v₂` of `n`, a term `t ∈ T_B` under `Γ` and a term
`u ∈ T_B` under `Γ'`, read in the scopes of `v₀` and `v₂` (`inScope`):
1. they share no variable;
2. neither holds a variable of the scope of `v₁`, the wire's in a cut;
3. one sort context `Δ`, which reads `Γ` in the scope of `v₀` and `Γ'` in that of `v₂`, puts both
   in `T_B`;
4. each is linear if the term it reads is.
So #538's unifier applies to them, under `Δ`, when one is linear (`pmUnified_of_linear`). About
terms and contexts only: no diagram, no execution and no `HMGU`. -/
def apartScopedVariables : Prop :=
  ∀ (S : SortSignature) (n : Nat) (v₀ v₁ v₂ : Fin n) (B : CaseSort S.Base) (Γ Γ' : SortCtx S)
    (t u : Term signature), v₀ ≠ v₂ → v₁ ≠ v₀ → v₁ ≠ v₂ → InT S Γ B t → InT S Γ' B u →
    (∀ z, (inScope n v₀ t).HasVar z → ¬ (inScope n v₂ u).HasVar z) ∧
    (∀ y, ¬ (inScope n v₀ t).HasVar ((ScopeCode.forFin n).encode v₁ y)) ∧
    (∀ y, ¬ (inScope n v₂ u).HasVar ((ScopeCode.forFin n).encode v₁ y)) ∧
    (∃ Δ : SortCtx S, (∀ y, Δ ((ScopeCode.forFin n).encode v₀ y) = Γ y) ∧
      (∀ y, Δ ((ScopeCode.forFin n).encode v₂ y) = Γ' y) ∧
      InT S Δ B (inScope n v₀ t) ∧ InT S Δ B (inScope n v₂ u)) ∧
    (LinearTerm t → LinearTerm (inScope n v₀ t)) ∧ (LinearTerm u → LinearTerm (inScope n v₂ u))

/-- **The statement, step 3: wire equations and pads** (target, proved in
`CaseTyped.Naturals.PMCutsProofs`: `PMCuts.wireEquations_holds`; ledger G3.PM, given S0.* and
S1.wire; the review of #538, 6169801694, item 7: "wire equations and pads"): for every cut, every
saturated diagram `δ` of the cut union with vertices `v₀` at a star `k` of `f`, `v₁` at the wire
and `v₂` at a star `j` of `g`, and no other, the output `t` of `k` and the guard `u` of `j`: an
unscoped substitution `ρ` solves `δ`'s equations, each reified through `ScopeCode.forFin`, exactly
when it sends `t`, read in the scope of `v₀`, the wire's variable, `X` in the scope of `v₁`, and
`u`, read in the scope of `v₂`, to one term. The wire's two rays carry one variable, so the two
edges are equations through it; the pads of the two stars meet no edge, so they add no equation.
Equalities of terms. No `HMGU`, and no execution. -/
def wireEquations : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat) (B : CaseSort S.Base)
    (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature), CutOf κ a b c B ρ₀ ρ₁ f g →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.Saturated →
    ∀ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k j q q' : Nat) (t u : Term signature),
      δ.map.vertex v₀ = 4 * k → δ.map.vertex v₁ = 2 → δ.map.vertex v₂ = 2 * j + 1 →
      (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      ∀ ρ : Nat → Term signature,
        ((∀ e, Term.subst ρ ((δ.equation e).lhs.toSource (ScopeCode.forFin δ.graph.vertexCount)) =
            Term.subst ρ ((δ.equation e).rhs.toSource (ScopeCode.forFin δ.graph.vertexCount))) ↔
          Term.subst ρ (inScope δ.graph.vertexCount v₀ t) =
              ρ ((ScopeCode.forFin δ.graph.vertexCount).encode v₁ 0) ∧
            ρ ((ScopeCode.forFin δ.graph.vertexCount).encode v₁ 0) =
              Term.subst ρ (inScope δ.graph.vertexCount v₂ u))

/-- **The statement, step 4: all the correct saturated diagram classes** (target, proved in
`CaseTyped.Naturals.PMCutsProofs`: `PMCuts.diagramClasses_holds`; ledger G3.PM, given S0.* and
S1.wire; the review of #538, 6169801694, item 7: "all correct saturated diagram classes"): for
every cut,
1. every correct saturated diagram passes through a solvable pair (`PassesThrough`,
   `SolvablePair`): a star `k` of `f` and a star `j` of `g` whose output and guard unify, apart;
2. every solvable pair is passed through by a correct saturated diagram;
3. two correct saturated diagrams are isomorphic (`LinkDiagram.IsoRel`) exactly when they pass
   through the same pair.
So the diagram classes that an execution counts are the solvable pairs, one each. No `HMGU`, and
no execution. -/
def diagramClasses : Prop :=
  ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat) (B : CaseSort S.Base)
    (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature), CutOf κ a b c B ρ₀ ρ₁ f g →
    (∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ k j, PassesThrough δ k j ∧ SolvablePair f g k j) ∧
    (∀ k j, SolvablePair f g k j →
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated ∧
        PassesThrough δ k j) ∧
    ∀ (δ δ' : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) (k j k' j' : Nat),
      δ.CorrectSaturated → δ'.CorrectSaturated → PassesThrough δ k j → PassesThrough δ' k' j' →
        (δ.IsoRel δ' ↔ k = k' ∧ j = j')

/-- **The statement, step 5: the factorisation in `ScopedEquation.PrincipalFamilySolution`**
(target, proved in `CaseTyped.Naturals.PMCutsProofs`: `PMCuts.principalFactorisation_holds`;
ledger G3.PM, given S0.* and S1.wire; the review of #538, 6169801694, item 7: "factorization in
ScopedEquation.PrincipalFamilySolution"):
1. *from unscoped to scoped*: for a family `P` of scoped equations over `n > 0` vertices and an
   unscoped substitution `θ` that solves `P`'s equations, each reified through
   `ScopeCode.forFin n`, and through which every unscoped solution `ρ` of them factors
   (`ρ ∘ θ = ρ`, variable by variable), `θ` read back through `liftTerm` is the substitution of a
   `ScopedEquation.PrincipalFamilySolution` of `P`;
2. *for a cut with a linear side*: for every cut whose facing pairs have a linear side and every
   correct saturated diagram of it, with its vertices, output `t` and guard `u` as in steps 1 and
   3, there are a sort context `Δ` and a principal solution `θ₁` of `t = u`, read in the scopes of
   `v₀` and `v₂`, in #538's sense (`PMPrincipal`), and a `ScopedEquation.PrincipalFamilySolution`
   of the diagram's equations whose substitution is `θ₁`, sent at the wire's variable to `t`'s
   image, read back through `liftTerm`.
Equalities of scoped terms. No `HMGU`: the principal solution is given, not found. -/
def principalFactorisation : Prop :=
  (∀ (n : Nat) (hn : 0 < n) (ι : Type) (P : ι → ScopedEquation signature (Fin n))
      (θ : Nat → Term signature),
      (∀ e, Term.subst θ ((P e).lhs.toSource (ScopeCode.forFin n)) =
        Term.subst θ ((P e).rhs.toSource (ScopeCode.forFin n))) →
      (∀ ρ : Nat → Term signature,
        (∀ e, Term.subst ρ ((P e).lhs.toSource (ScopeCode.forFin n)) =
          Term.subst ρ ((P e).rhs.toSource (ScopeCode.forFin n))) →
        ∀ z, Term.subst ρ (θ z) = ρ z) →
      ∃ w : ScopedEquation.PrincipalFamilySolution P,
        ∀ v y, w.substitution v y = liftTerm hn (θ ((ScopeCode.forFin n).encode v y))) ∧
    ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat) (B : CaseSort S.Base)
      (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature), CutOf κ a b c B ρ₀ ρ₁ f g →
      FacingLinear f g →
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∀ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k j q q' : Nat) (t u : Term signature),
        δ.map.vertex v₀ = 4 * k → δ.map.vertex v₁ = 2 → δ.map.vertex v₂ = 2 * j + 1 →
        (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) →
        f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        ∃ (Δ : SortCtx S) (θ₁ : Nat → Term signature),
          PMPrincipal S Δ
            (fun z => (inScope δ.graph.vertexCount v₀ t).HasVar z ∨
              (inScope δ.graph.vertexCount v₂ u).HasVar z)
            (fun σ => Term.subst σ (inScope δ.graph.vertexCount v₀ t) =
              Term.subst σ (inScope δ.graph.vertexCount v₂ u)) θ₁ ∧
          ∃ w : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y,
            w.substitution v y = liftTerm δ.connected.1
              (if (ScopeCode.forFin δ.graph.vertexCount).encode v y =
                  (ScopeCode.forFin δ.graph.vertexCount).encode v₁ 0
                then Term.subst θ₁ (inScope δ.graph.vertexCount v₀ t)
                else θ₁ ((ScopeCode.forFin δ.graph.vertexCount).encode v y))

/-- **The statement, step 6: actual cuts with no `HMGU`, by the representative-family
construction** (target, proved in `CaseTyped.Naturals.PMCutsProofs`:
`PMCuts.linearCutExecutions_holds`; ledger G3.PM, given S0.* and S1.wire; the review of #538,
6169801694, item 7: "then representative-family construction as in #536"; the review of #542,
6171532939, item 8 (iv)):
1. *a cut*: every cut whose facing pairs have a linear side has an execution of its wired cut
   (`WiredCutExecution`), the frozen outputs of one correct saturated diagram for each solvable
   pair, each under the principal solution of step 5;
2. *at the owner's fixed typing*: over every sort signature, every two case-defined
   representatives `f : A → B` and `g : B → C` whose facing pairs have a linear side have an
   execution of their wired cut (`CompositeExecution 1`);
3. *in particular*: every two representatives the second of which has linear guards, the first
   being any representative.
For every such pair: the owner's present hypothesis `arrowQuotientExecutionsAt S`, restricted to
these pairs, and not that hypothesis, which quantifies over every pair. Existence of an actual
execution, `IsExecution` unchanged; no `HMGU`, and nothing inferred from `pmCompPresentation`. -/
def linearCutExecutions : Prop :=
  (∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat) (B : CaseSort S.Base)
      (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature), CutOf κ a b c B ρ₀ ρ₁ f g →
      FacingLinear f g →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
    (∀ (S : SortSignature) (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B)
      (g : ArrowQuotientRep B C), FacingLinear f.1 g.1 → ∃ E, CompositeExecution 1 f.1 g.1 E) ∧
    ∀ (S : SortSignature) (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B)
      (g : ArrowQuotientRep B C), LinearGuards g.1 → ∃ E, CompositeExecution 1 f.1 g.1 E

/-! ## Existence on classes -/

/-- **The class-level existence interface** (support, a statement's shape; ledger G1.comp, given
S0.* and S1.wire; the review of #542, 6171532939, item 8 (iv): "design a weaker class-level
existence interface"): over `S`, for every two classes `p : A → B` and `q : B → C`, some
representatives `f` of `p` and `g` of `q` have an execution of their wired cut. Weaker than the
owner's `arrowQuotientExecutionsAt S`, which asks it of every two representatives. An existence on
classes, said as such. It mentions `CompositeExecution`, so it uses `Classical.choice`, as the
owner's statements do. -/
def ClassExecutionsAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C),
    ∃ (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C) (E : RawConstellation signature),
      ArrowQuotientHom.ofRep f = p ∧ ArrowQuotientHom.ofRep g = q ∧
        CompositeExecution 1 f.1 g.1 E

/-- **The class-level composite, given class-level existence and Lemma A** (support; ledger
G1.comp, given S0.* and S1.wire): the class of an execution of the wired cut of representatives
`f` of `p` and `g` of `q`, all three chosen by `Classical.choose` from `ClassExecutionsAt S`; the
execution is a case-defined arrow `A → C` by Lemma A (`arrowQuotientLemmaAAt S`). `p` comes first,
as in the owner's `ArrowQuotientHom.comp`. No `HMGU`: the existence that the interface states is
the argument. That every actual cut computes it, and that it is the owner's composite when both
exist, is `PMCuts.classComposition`. -/
noncomputable def classComp {S : SortSignature} (hcl : ClassExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) {A B C : CaseSort S.Base} (p : ArrowQuotientHom A B)
    (q : ArrowQuotientHom B C) : ArrowQuotientHom A C :=
  ArrowQuotientHom.ofRep ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec
      (hcl A B C p q))),
    (hA A B C (Classical.choose (hcl A B C p q))
      (Classical.choose (Classical.choose_spec (hcl A B C p q))) _
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hcl A B C p q)))).2.2).1⟩

/-- **The statement: the class-level interface and its compatibility with the owner's** (target,
proved in `CaseTyped.Naturals.PMCutsProofs`: `PMCuts.classComposition_holds`; ledger G3.PM, given
S0.* and S1.wire; the review of #542, 6171532939, item 8 (iv): "prove compatibility when
both hold"), over every sort signature `S`:
1. the owner's hypothesis gives the class-level one;
2. *every actual cut computes the class-level composite*: given congruence, for representatives
   `f` and `g` and every execution `E` of their wired cut, the class-level composite of their
   classes is `E`'s class, whichever representatives and execution it chose;
3. *the composite on classes is the same*: when the owner's hypothesis and the class-level one
   both hold, with Lemma A and congruence, the owner's composite `ArrowQuotientHom.comp` and the
   class-level one are one class;
4. given Result S, the relation of the class-level composite is the relational composite.
Equalities of `≃_c`-classes, and of relations between closed terms in clause 4. No `HMGU`; the
all-witness statements, Lemma A, congruence and Result S, are the owner's, read as they are. -/
def classComposition : Prop :=
  ∀ S : SortSignature,
    (arrowQuotientExecutionsAt S → ClassExecutionsAt S) ∧
    (∀ (hcl : ClassExecutionsAt S) (hA : arrowQuotientLemmaAAt S), arrowQuotientCongrAt S →
      ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C)
        (E : ArrowQuotientRep A C), CompositeExecution 1 f.1 g.1 E.1 →
        classComp hcl hA (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g) =
          ArrowQuotientHom.ofRep E) ∧
    (∀ (hex : arrowQuotientExecutionsAt S) (hcl : ClassExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base)
      (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C),
      ArrowQuotientHom.comp hex hA hc p q = classComp hcl hA p q) ∧
    ∀ (hs : arrowQuotientSeparationAt S) (hcl : ClassExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (A B C : CaseSort S.Base) (p : ArrowQuotientHom A B)
      (q : ArrowQuotientHom B C) (x z : Term signature),
      ArrowQuotientHom.rel hs (classComp hcl hA p q) x z ↔
        ∃ y, ArrowQuotientHom.rel hs p x y ∧ ArrowQuotientHom.rel hs q y z

/-- **The statement: existence on classes at N, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.PMCutsProofs`: `PMCuts.classExecutionsNat_holds`; ledger G3.PM, given S0.*,
S1.wire and S3.N; the review of #542, 6171532939, item 8 (iv): "A construction by equivalent
linear representatives might give a new existence hypothesis on CLASSES"; IK report §1.5, l. 297),
at N's signature:
1. *linear representatives*: every class has a representative with linear guards, the split of a
   linear presentation of its relation;
2. *every first representative*: for every representative `f : A → B` and every class
   `q : B → C`, some representative of `q` with linear guards has an execution of its wired cut
   with `f`;
3. *the interface*: `PMCuts.ClassExecutionsAt natSignature`.
Existence on classes, and in clause 2 for every first representative; not the owner's hypothesis,
which asks every second one too. Equalities of `≃_c`-classes. No `HMGU`. -/
def classExecutionsNat : Prop :=
  (∀ (A B : CaseSort natSignature.Base) (p : ArrowQuotientHom A B),
      ∃ f : ArrowQuotientRep A B, ArrowQuotientHom.ofRep f = p ∧ LinearGuards f.1) ∧
    (∀ (A B C : CaseSort natSignature.Base) (f : ArrowQuotientRep A B) (q : ArrowQuotientHom B C),
      ∃ (g : ArrowQuotientRep B C) (E : RawConstellation signature),
        ArrowQuotientHom.ofRep g = q ∧ LinearGuards g.1 ∧ CompositeExecution 1 f.1 g.1 E) ∧
    ClassExecutionsAt natSignature

/-- **The statement: composition on the classes at N with no `HMGU`, and the composition of the
category at N** (target, proved in `CaseTyped.Naturals.PMCutsProofs`:
`PMCuts.classCompositionNat_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; the review
of #542, 6171532939, item 8 (iv): "prove compatibility when both hold"), at N's signature, with
Lemma A at N (`arrowQuotientLemmaA_at` at N's sort oracle, code and values, which takes no
`HMGU`):
1. the class-level interface holds, with no `HMGU`;
2. for every proof of it, the relation of the class-level composite of two classes is the
   relational composite of their relations;
3. under `HMGU`, the class-level composite is the composition of `natCaseArrowCategory hMGU`,
   `NatHom.comp hMGU`.
Equalities of relations between closed terms, and of `≃_c`-classes. `HMGU` enters clause 3 only,
as the hypothesis of the composition it compares with. No unit or associativity law of the
class-level composite is stated without `HMGU`. -/
def classCompositionNat : Prop :=
  ClassExecutionsAt natSignature ∧
    ∀ hcl : ClassExecutionsAt natSignature,
      (∀ (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom B C)
          (x z : Term signature),
        NatHom.rel (classComp hcl (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
          p q) x z ↔ ∃ y, NatHom.rel p x y ∧ NatHom.rel q y z) ∧
      ∀ (hMGU : HMGU) (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom B C),
        NatHom.comp hMGU p q =
          classComp hcl (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) p q

end PMCuts

end TranscendentalSyntax.MLL.CaseTyped.Naturals
