import Experiments.CaseTyped.Behaviours
import Experiments.LocalisedStellar.CutWirings
import Experiments.LocalisedStellar.Freezing
import TranscendentalSyntax.FinitePrincipalMGUExistence

/-!
# R_c⁺: execution of cut unions under `D`, and the supplied structural syntax

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries B21 and B22 of the plan
(issuecomment-7284732686, §1.1), definitions, with the lemmas that read an output star ray by ray
(below); Lemma A (the composite of admissible arrows, H's T3) is later. With D-5's specification
(plan §3: "D4 in × form; VDT's literal form; DT's counterexample P"), it also carries the syntax
that the `×` form needs and Gate 0 left out: the projections, the joint refinement and `f × f`.

**Composition (B21).** R00's wiring `K`, one wire `[−a(z), +b(z)]` per cut pair, then ES2022
execution of `f ⊎ K ⊎ g` with branching rays, under ES2022's duality `D` (H report ll. 187–189; VH
report §1.2; vh `wired_cut`, ll. 474–506; rc `wcut`, ll. 496–515):
- the domain: a member of `⊢ A, Γ` and one of `⊢ A^⊥, Δ` (`CutConfiguration`);
- the wiring's variable `z` is sorted like the cut site: sorts are per star (`StarTyped`), so the
  variable `X` of R00's wires takes the cut site's sort;
- the correct saturated `D`-diagrams of the cut union, counted by diagram isomorphism, not by trace
  shadows (requirement 4: two named notions of class, `DiagramClassCount` and `ShadowClassCount`);
- each class actualised by a principal solution of its equations (ES2022 Def 2.23), its free rays at
  the cut sites frozen into pads (R00's `freezeRay`), each output star's variables apart (a star of
  a constellation has its own variables).

`IsExecution R Lcut X E` says that `E` is such an execution: its stars correspond one to one to the
diagram classes, each a variant of the frozen actualisation of a representative. It is a relation,
so no choice of representatives or unifiers enters the definition; that an execution exists needs
principal unifiers (`HMGU`, the plan's L.hMGU), and that it is unique up to presentation is a
theorem to come.

**`D` on cut unions.** Execution uses `D` (`DualD`), as B21 says, and never assumes that `D` and the
typed duality `D_c` agree there. That they agree on the cut unions of admissible arrows, because the
wiring's payloads are variables (H report l. 189; VH report §1.2 (a); plan §1.5, item 11), is the
target `dEqualsDc` (decision of 30 November 2026, requirement 5).

**The supplied syntax (B22).** The copy `δ_τ` (`copyStar`), the discard `ε_τ` (`discardStar`), the
diagonal `Diag_τ` (`diagStar`) and `f⅋f` (`parTwice`, two relocated copies of `f`), written as
syntax, as the synthesis's §4 supplies them (7240184179 §4; DT; VDT; H report l. 549).

**The supplied syntax of the `×` form (B22; plan §3, D-5).** DT's `f×f` is "the joint refinement of
the executed f∘π₁ and f∘π₂ (TFb R7), which is supplied" (DT report l. 273; l. 391: "f×f (the joint
refinement rule)"), and TFb's record lists the constructions among the supplied: "The constructions
themselves (projections, pairing, injections, copairing, !) are written down as syntax, so they are
supplied" (TFb record 7230026267 §2, l. 59).
- *The projections* `π₁ = [+p(pair(x, y)), −q(x)]` and `π₂ = [+p(pair(x, y)), −q(y)]`
  (`projFirstStar`, `projSecondStar`).
- *The joint refinement* `⟨g₁, g₂⟩` (`IsJointRefinement`), TFb's pairing: for each pair of arrow
  stars `[+i(π₁), −o₁(t₁)]` of `g₁` and `[+i(π₂), −o₂(t₂)]` of `g₂` (`IsArrowStar`, pads allowed)
  whose guards unify, their variables apart (`guardEquation`), one star
  `[+i(π₁θ), −o(pair(t₁θ, t₂θ))]` (`jointStar`, with `unifiedTerm`), `θ` a principal unifier of the
  two guards: the guards' common refinement (TFb record l. 63).
- *`f × f`* (`ProdTwice`): a joint refinement of an execution of `f ∘ π₁` and one of `f ∘ π₂`, each
  B21's wired cut of the projection's output against `f`'s input (DT report l. 273). With `f`'s
  stars `[+i(π_k), −o(t_k)]` its stars are `[+p(pair(π_k, π'_l)), −o'(pair(t_k, t'_l))]`, the
  primed copy's variables apart, and `(f × f) ∘ Diag_A` has DT's outputs `pair(t_k, t̃_k)` (DT
  report l. 58).

**What it proves.** An output star, ray by ray: a principal solution read unscoped at a vertex
(`LinkDiagram.solutionAt`, support), an output ray as its port's ray under it, frozen
(`LinkDiagram.outputRay_eq`), and the port of each ray of the output star
(`LinkDiagram.freePortAt`, with `LinkDiagram.outputStar_apply`, `LinkDiagram.freePortAt_mem`,
`LinkDiagram.exists_freePortAt` and `LinkDiagram.freePortAt_injective`). Proved in
`CaseTyped.CopyLaw` for the copy law's output stars, and moved here, beside `outputRay` and
`outputStar`, in the layering follow-up after D4 (the review of #490: "Move the generic free-port,
scoped solution factorisation and grounding-preserves-values lemmas to their actual foundational
owners"). `outputRay` freezes with R00's `freezeRay`, which decides by excluded middle, so every
statement here about output rays or stars uses `Classical.choice`, as it did in `CaseTyped.CopyLaw`;
`LinkDiagram.solutionAt` does not.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5). D-5's syntax follows DT's final report (§0,
ll. 54–80, with l. 58; §1.8, ll. 268–300, with l. 273; §2, l. 391), VDT's final report (claim 4c,
ll. 198–205, with l. 201; claim 4f, ll. 217–223, with l. 220), TFb's final report, which states
R7 (§1.3, ll. 165–168), and TFb's record (7230026267 §2, ll. 59 and 63).

**What is not claimed.** That an execution exists, is unique up to presentation, or freezes
nothing on admissible arrows (H's T3), nor that `D = D_c` on cut unions (`dEqualsDc`): theorems
to come. Lemma A, the composite of admissible arrows, is wave 2. Nor that a joint refinement or an
`f × f` exists (each needs principal unifiers, and arrow stars), is unique up to presentation, or
is R_c-shaped or a member, here; nor pairing's β and η (TFb's G5, record ll. 61–65) or the
universal property of products. The `×` form of the copy law is a target (`copyLawProduct`, with
its non-vacuity target `copyLawProductExecutions`, in `CaseTyped.Targets`), both proved in wave 4
(`CaseTyped.ProductCopyLaw`, `CaseTyped.ProductExecutions`), where an `f × f` is shown to exist for
every non-empty R_c-shaped `f`, under `HMGU` (`exists_prodTwice`).

**Choices made here, where the sources leave them open** (D-5's syntax).
- *Pads are dropped by the joint refinement* (`jointStar`): VDT reads DT's rule so, "Diag∘f keeps
  the pad, while DT's f×f drops it (or doubles it, if pads are kept)" (VDT report l. 201). The other
  reading would keep both stars' pads. `≃_c` and `~E` do not see the difference (pads enter no
  shadow, and `~E` erases them); `~ps` does, and `Fixtures.fixturePaddedIdentity` pins the reading
  taken.
- *The rule* is TFb's R7: "⟨f,g⟩ := the joint refinement {[+p(φθ), −q(pair(tθ, uθ)))] : θ =
  mgu(φ, γ)}", for the stars `[+p(φ), −q(t)]` of `f` and `[+p(γ), −q(u)]` of `g`, with the
  projections `π₁ = [+p(pair(x,y)), −q(x)]` "and π₂ likewise" (TFb report ll. 167–168; also TFb
  record l. 63, "the common refinement"; IK report l. 330, "A × B is a product, with π_i and ⟨f, g⟩
  the joint refinement"; TS record 7229504670 l. 68, "the pairing written as a joint refinement").
  So the joint star's guard is the first guard's image, which is the second's too, and the first
  operand's output comes first in the pair. R7 is stated for two-ray stars, one input and one
  output; how pads are treated, and the domain, are the choices above and below.
- *Its domain* is the arrow stars, one `+` ray at the input, one `−` ray at the output, and pads
  (`IsArrowStar`): "the joint refinement needs one output per star" (VDT report l. 220). Outside it
  no constellation is a joint refinement, so DT's `P` has no `P × P` (`Fixtures.fixtureP`).
- *A relation*, as `IsExecution` is: the stars correspond one to one to the pairs whose guards
  unify, each a variant of their joint star under some principal unifier
  (`ScopedEquation.PrincipalUnifier`, at the scope `Fin 2`). No unifier is chosen.
- *`f × f` keeps `f`'s sites*: each execution cuts the projection's output against `f`'s own input,
  so no relocation enters, unlike `parTwice`, and the joint refinement keeps the two copies'
  variables apart by scopes. The sites are parameters of `ProdTwice A p w w' o o'`: the cut formula
  `A`, the projections' input `p`, the cut vertices `w` and `w'`, `f`'s output `o`, and the output
  `o'` of `f × f`.
- *Variables*: in the projections `x` is `X` and `y` the variable `1`, each with its factor's sort,
  sorts being per star (`StarTyped`).

**Choice.** `LinkDiagram.outputRay` and `outputStar` use `Classical.choice`, through R00's
`freezeRay`, and so do `IsExecution`, `WiredCutExecution` and `ProdTwice`, which mention them;
`parTwice` uses it through `SiteRelocation.relocate`. The projections, `IsArrowStar`,
`guardEquation`, `unifiedTerm`, `jointStar` and `IsJointRefinement` use none.

**Ledger** (plan §4). Scope: base. Supplied here: S0.exec (B21; H report ll. 187–189, T3
ll. 257–289; VH report §1.2; vh ll. 474–520; rc ll. 496–515), S1.syntax (B22: δ, ε, Diag and f⅋f,
and the `×` form's projections, joint refinement and f × f, written as syntax; synthesis 7240184179
§4; DT report l. 273, l. 391; TFb report l. 168; TFb record 7230026267 §2, l. 59) and S1.wire
(B21's wiring, R00's `cutWirePairs`). Lean-only: L.hMGU (`HMGU`). Support: `IsArrowStar`,
`guardEquation` and `unifiedTerm` (S1.syntax); and, proved, the output-star lemmas above (S0.exec),
with the rows they had in `CaseTyped.CopyLaw`. Generated here: nothing.

**Imports.** `CaseTyped.Behaviours`, and through it `LinkDiagram.nodup_freePorts`
(`CaseTyped.Diagrams`), which `LinkDiagram.freePortAt_injective` uses;
`LocalisedStellar.CutWirings`, for R00's wires (`cutWirePairs`); `LocalisedStellar.Freezing`, for
`freezeRay`; `FinitePrincipalMGUExistence`, for `ScopedEquation.SingleEquationMGUExists`.
`ScopedEquation.PrincipalFamilySolution`, `ScopedEquation.PrincipalUnifier`, `ScopeCode` and
`SourceDualDescent.toSource_subst_fromTerm` are in the import closure.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The cut union (B21) -/

/-- **The cut union `f ⊎ K ⊎ g`** (B21; ledger S0.exec): `f`, R00's wiring of the cut of `A`, with
`A` at `w` in `f` and `A^⊥` at `w'` in `g`, and `g` (R00's `compose`, with `wiring A w w'`). -/
def cutUnion (A : Formula) (w w' : SequentVertex) (f g : RawConstellation signature) :
    RawConstellation signature :=
  (f.disjointUnion (ofPairs (LocalisedStellar.cutWirePairs A w w'))).disjointUnion g

/-- **A wired-cut configuration** (B21; ledger S0.exec): `f` a member of `⊢ A, Γ` with `A` at `w`,
and `g` a member of `⊢ A^⊥, Δ` with `A^⊥` at `w'`, the domain of R00's wired cut (`wiredCut_mem`).
-/
def CutConfiguration {S : SortSignature} (κ : Nat → Option (CaseSort S.Base)) (A : Formula)
    (w w' : SequentVertex) (Γ Δ : Placement) (f g : RawConstellation signature) : Prop :=
  placedC κ ((A, w) :: Γ) f ∧ placedC κ ((A.dual, w') :: Δ) g

/-- **The cut sites** (B21; ledger S0.exec): the leaves of `A` at `w` and at `w'`, where leftover
rays are frozen. -/
def cutSites (A : Formula) (w w' : SequentVertex) : StableSite → Prop :=
  sitesUnion (formulaSites A w) (formulaSites A w')

/-! ## Executions (B21) -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **The output ray of a free port** (B21; ledger S0.exec): the port's ray under the solution `u`,
its variables reified by occurrence (`ScopeCode.forFin`), frozen if it is at a cut site. -/
noncomputable def outputRay (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (q : δ.Port) : Term signature :=
  LocalisedStellar.freezeRay Lcut (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)
    (ScopedTerm.subst u.substitution (ScopedTerm.fromTerm q.1 ((δ.starAt q.1).2 q.2))))

/-- **The output star of a diagram** (B21; ledger S0.exec): its free rays, actualised and frozen
(ES2022 Def 2.23; vh `actualise`, ll. 401–413, and `wired_cut`'s freezing, ll. 496–505). -/
noncomputable def outputStar (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) : RawStar signature :=
  listStar (δ.freePorts.map (δ.outputRay u Lcut))

/-! ### The output star, ray by ray

A principal solution read unscoped at a vertex (`solutionAt`), an output ray as its port's ray under
it (`outputRay_eq`), and the port of each ray of the output star (`freePortAt`, with
`outputStar_apply`, `freePortAt_mem`, `exists_freePortAt`, `freePortAt_injective`). Proved in
`CaseTyped.CopyLaw` and moved here, beside `outputRay` and `outputStar`, in the layering follow-up
after D4 (the review of #490). -/

/-- **The image of a vertex's variable under a principal solution, read unscoped** (support;
ledger S0.exec): the solution's term, its variables reified by `ScopeCode.forFin`. -/
noncomputable def solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (v : Fin δ.graph.vertexCount) (y : Nat) : Term signature :=
  (u.substitution v y).toSource (ScopeCode.forFin δ.graph.vertexCount)

/-- **An output ray is its port's ray under the solution, frozen** (support; ledger S0.exec). -/
theorem outputRay_eq (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (q : δ.Port) :
    δ.outputRay u Lcut q = LocalisedStellar.freezeRay Lcut
      (Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2)) := by
  unfold outputRay solutionAt
  rw [SourceDualDescent.toSource_subst_fromTerm]

/-- **The port of the `j`-th ray of an output star** (support; ledger S0.exec). -/
def freePortAt (u : ScopedEquation.PrincipalFamilySolution δ.equation) (Lcut : StableSite → Prop)
    (j : Fin (δ.outputStar u Lcut).1) : δ.Port :=
  δ.freePorts[j.val]'(by
    have h := j.isLt
    simp only [outputStar, listStar, List.length_map] at h
    exact h)

/-- **The `j`-th ray of an output star is its port's output ray** (support; ledger S0.exec). -/
theorem outputStar_apply (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (j : Fin (δ.outputStar u Lcut).1) :
    (δ.outputStar u Lcut).2 j = δ.outputRay u Lcut (δ.freePortAt u Lcut j) := by
  show (δ.freePorts.map (δ.outputRay u Lcut))[j.val]'_ = _
  rw [List.getElem_map]
  rfl

theorem freePortAt_mem (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) (j : Fin (δ.outputStar u Lcut).1) :
    δ.freePortAt u Lcut j ∈ δ.freePorts :=
  List.getElem_mem _

/-- **Every free port is the port of a ray of the output star** (support; ledger S0.exec). -/
theorem exists_freePortAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    ∃ j, δ.freePortAt u Lcut j = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hq
  have ha' : a < (δ.outputStar u Lcut).1 := by
    simp only [outputStar, listStar, List.length_map]
    exact ha
  exact ⟨⟨a, ha'⟩, rfl⟩

/-- **Distinct rays of an output star have distinct ports** (support; ledger S0.exec). -/
theorem freePortAt_injective (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) {j j' : Fin (δ.outputStar u Lcut).1}
    (h : δ.freePortAt u Lcut j = δ.freePortAt u Lcut j') : j = j' :=
  Fin.ext ((List.Nodup.getElem_inj δ.nodup_freePorts).mp h)

end LinkDiagram

/-- **`E` is an execution of `X` under `R`, frozen at `Lcut`** (B21; ledger S0.exec): one star of
`E` for each diagram class of correct saturated `R`-diagrams, a variant of the frozen output of a
representative under a principal solution. Classes are by diagram isomorphism. -/
def IsExecution (R : LinkRelation) (Lcut : StableSite → Prop) (X E : RawConstellation signature) :
    Prop :=
  ∃ rep : E.Occurrence → LinkDiagram X R,
    (∀ o, (rep o).CorrectSaturated) ∧
    (∀ o o', (rep o).IsoRel (rep o') → o = o') ∧
    (∀ δ : LinkDiagram X R, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) ∧
    ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u Lcut)

/-- **The executed wired cut** (B21; ledger S0.exec): `E` executes the cut union `f ⊎ K ⊎ g` under
`D`, frozen at the cut sites. -/
def WiredCutExecution (A : Formula) (w w' : SequentVertex) (f g E : RawConstellation signature) :
    Prop :=
  IsExecution DualD (cutSites A w w') (cutUnion A w w' f g) E

/-- **Principal unifiers exist** (ledger L.hMGU): single equations have most general unifiers, in
every finite scope. A hypothesis, as in R00: Experiments may not import the bridge that proves it.
-/
def HMGU : Prop := ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)

/-! ## The supplied syntax (B22) -/

/-- **The copy `δ` at `i`**, `[+i(x), −o₀(x), −o₁(x)]` (B22; ledger S1.syntax): one star duplicating
its input; `x` takes the sort of the sites (DT report l. 56, `δ_B∘f`; synthesis 7240184179 §4).
-/
def copyStar (i o₀ o₁ : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true i X,
    LocalisedStellar.siteRay false o₀ X, LocalisedStellar.siteRay false o₁ X]]

/-- **The discard `ε` at `i`**, `[+i(w)]` (B22; ledger S1.syntax): the generic consumer (TFa record
7230024791 §1). -/
def discardStar (i : StableSite) : RawConstellation signature := consumer i X

/-- **The diagonal `Diag` from `i` to `o`**, `[+i(x), −o(pair(x, x))]` (B22; ledger S1.syntax): the
copy into the product `τ × τ` (VTb record 7230968090 l. 62: "X∘δ = Diag, whose image of the generic
point is pair(w₀, w₀)"; DT report l. 58). -/
def diagStar (i o : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true i X,
    LocalisedStellar.siteRay false o (pairTerm X X)]]

/-- **`f ⅋ f`** (B22; ledger S1.syntax): two copies of `f`, relocated by `ρ₀` and `ρ₁` (DT report
l. 57: in "(f⅋f)∘δ_A", "t̃_k has its fresh variables renamed apart"; each star keeps its own
variables). -/
noncomputable def parTwice (ρ₀ ρ₁ : SiteRelocation) (f : RawConstellation signature) :
    RawConstellation signature :=
  (ρ₀.relocate f).disjointUnion (ρ₁.relocate f)

/-! ## The supplied syntax of the `×` form (B22; plan §3, D-5) -/

/-- **The first projection `π₁` from `p` to `q`**, `[+p(pair(x, y)), −q(x)]` (B22; ledger
S1.syntax; TFb record 7230026267 §2, l. 59: "The constructions themselves (projections, pairing,
injections, copairing, !) are written down as syntax, so they are supplied"): from a product at `p`
to its first factor at `q`. `x` is `X` and `y` the variable `1`; each takes its factor's sort, sorts
being per star. -/
def projFirstStar (p q : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true p (pairTerm X (.var 1)),
    LocalisedStellar.siteRay false q X]]

/-- **The second projection `π₂` from `p` to `q`**, `[+p(pair(x, y)), −q(y)]` (B22; ledger
S1.syntax; TFb record 7230026267 §2, l. 59): from a product at `p` to its second factor at `q`. -/
def projSecondStar (p q : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true p (pairTerm X (.var 1)),
    LocalisedStellar.siteRay false q (.var 1)]]

/-- **The arrow star `[+i(π), −o(t)]`, up to pads** (support; ledger S1.syntax): one `+` ray at `i`
with the payload `π`, one `−` ray at `o` with the payload `t`, and every other ray plain, a pad.
The joint refinement reads its operands' stars this way: "the joint refinement needs one output per
star" (VDT report l. 220). -/
def IsArrowStar (i o : StableSite) (s : RawStar signature) (π t : Term signature) : Prop :=
  ∃ p q : Fin s.1, s.2 p = LocalisedStellar.siteRay true i π ∧
    s.2 q = LocalisedStellar.siteRay false o t ∧ ∀ j, j ≠ p → j ≠ q → PlainTerm (s.2 j)

/-- **The equation of two guards, their variables kept apart** (support; ledger S1.syntax): `π₁` in
the scope `0` and `π₂` in the scope `1`, as the stars of two constellations have their own
variables and as `Unifiable` keeps two payloads apart. -/
def guardEquation (π₁ π₂ : Term signature) : ScopedEquation signature (Fin 2) :=
  ⟨ScopedTerm.fromTerm 0 π₁, ScopedTerm.fromTerm 1 π₂⟩

/-- **A term of the scope `v` under a principal unifier of two guards** (support; ledger S1.syntax):
its image, its variables reified scope by scope (`ScopeCode.forFin 2`), as
`LinkDiagram.outputRay` reifies an output ray's. -/
def unifiedTerm {π₁ π₂ : Term signature}
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) (v : Fin 2)
    (t : Term signature) : Term signature :=
  ScopedTerm.toSource (ScopeCode.forFin 2)
    (ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v t))

/-- **The joint star of `[+i(π₁), −o₁(t₁)]` and `[+i(π₂), −o₂(t₂)]`**, `[+i(π₁θ), −o(pair(t₁θ,
t₂θ))]` (B22; ledger S1.syntax; TFb's R7, TFb report l. 168, "{[+p(φθ), −q(pair(tθ, uθ)))] :
θ = mgu(φ, γ)}", as DT report l. 273 and l. 391 use it): `θ` is the principal unifier `u` of
the two guards, their variables apart, so the guard is the guards' common refinement (TFb record
7230026267 l. 63: "π_i∘⟨f₁, f₂⟩ ≃_c f_i. This is ~ps only when f_i's guards are already the common
refinement"); `π₁θ` is also `π₂θ`, `u` solving the equation. The outputs are paired at `o`, the
first star's first; pads are dropped (DT's rule, as VDT report l. 201 reads it: "DT's f×f drops
it"). -/
def jointStar (i o : StableSite) {π₁ π₂ : Term signature}
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) (t₁ t₂ : Term signature) :
    RawStar signature :=
  listStar [LocalisedStellar.siteRay true i (unifiedTerm u 0 π₁),
    LocalisedStellar.siteRay false o (pairTerm (unifiedTerm u 0 t₁) (unifiedTerm u 1 t₂))]

/-- **`F` is the joint refinement `⟨g₁, g₂⟩`**, from the input `i` to `o` (B22; ledger S1.syntax;
TFb's R7, TFb report l. 168, the pairing that TFb's record lists among the supplied constructions,
7230026267 §2, l. 59; DT report l. 273, l. 391; IK report l. 330, "A × B is a product, with π_i
and ⟨f, g⟩ the joint refinement"): every star of `g₁` is an arrow star at `i → o₁` and every star
of `g₂` one at `i → o₂`, up to pads (VDT report l. 220: "the joint refinement needs one output per
star"); and the stars of `F` correspond one to one to the pairs of stars of `g₁` and `g₂` whose
guards unify, their variables apart, each a variant of their `jointStar` under a principal unifier
of the two guards. It is a relation, as `IsExecution` is, so no choice of unifier enters the
definition; that a joint refinement exists needs principal unifiers (`HMGU`, at the scope
`Fin 2`). -/
def IsJointRefinement (i o₁ o₂ o : StableSite) (g₁ g₂ F : RawConstellation signature) : Prop :=
  (∀ k : g₁.Occurrence, ∃ π t, IsArrowStar i o₁ (g₁.starAt k) π t) ∧
    (∀ k : g₂.Occurrence, ∃ π t, IsArrowStar i o₂ (g₂.starAt k) π t) ∧
    ∃ key : F.Occurrence → g₁.Occurrence × g₂.Occurrence,
      (∀ c c', key c = key c' → c = c') ∧
      (∀ k₁ k₂ π₁ t₁ π₂ t₂, IsArrowStar i o₁ (g₁.starAt k₁) π₁ t₁ →
        IsArrowStar i o₂ (g₂.starAt k₂) π₂ t₂ → LocalisedStellar.Unifiable π₁ π₂ →
        ∃ c, key c = (k₁, k₂)) ∧
      ∀ c, ∃ π₁ t₁ π₂ t₂, IsArrowStar i o₁ (g₁.starAt (key c).1) π₁ t₁ ∧
        IsArrowStar i o₂ (g₂.starAt (key c).2) π₂ t₂ ∧
        ∃ u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂),
          (F.starAt c).Variant (jointStar i o u t₁ t₂)

/-- **`F` is `f × f`** (B22; ledger S1.syntax; DT report l. 273: "f×f is the joint refinement of the
executed f∘π₁ and f∘π₂ (TFb R7), which is supplied"): a joint refinement, from `p` to `o'`, of an
execution of `f ∘ π₁` and one of `f ∘ π₂` (B21's wired cut, `WiredCutExecution`), each cutting the
projection's output `w`, where `A` sits, against `f`'s input `w'`, where `A^⊥` sits; `o` is `f`'s
output. With `f`'s stars `[+i(π_k), −o(t_k)]`, `F`'s are `[+p(pair(π_k, π'_l)), −o'(pair(t_k,
t'_l))]`, the primed copy's variables apart, and `(f × f) ∘ Diag_A` has the outputs
`pair(t_k, t̃_k)` (DT report l. 58). `f` keeps its sites in both executions, so no relocation is
needed, unlike `parTwice`: the joint refinement keeps the two copies apart by scopes. -/
def ProdTwice (A : Formula) (p : StableSite) (w w' : SequentVertex) (o o' : StableSite)
    (f F : RawConstellation signature) : Prop :=
  ∃ G₁ G₂, WiredCutExecution A w w' (projFirstStar p (.address w)) f G₁ ∧
    WiredCutExecution A w w' (projSecondStar p (.address w)) f G₂ ∧
    IsJointRefinement p o o o' G₁ G₂ F

end TranscendentalSyntax.MLL.CaseTyped
