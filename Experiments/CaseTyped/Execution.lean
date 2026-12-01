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
(below); Lemma A (the composite of admissible arrows, H's T3) is later.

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
syntax, as the synthesis's §4 supplies them (7240184179 §4; DT; VDT; H report l. 549). The joint
refinement `f×f` is TFb's R7, defined through the executed `f∘π₁` and `f∘π₂` (DT report l. 273);
it is left to the `×`-form of D4 (plan §3, D-5), whose spec PR adds it with the projections.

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
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That an execution exists, is unique up to presentation, or freezes
nothing on admissible arrows (H's T3), nor that `D = D_c` on cut unions (`dEqualsDc`): theorems
to come. Lemma A, the composite of admissible arrows, is wave 2.

**Ledger** (plan §4). Scope: base. Supplied here: S0.exec (B21; H report ll. 187–189, T3
ll. 257–289; VH report §1.2; vh ll. 474–520; rc ll. 496–515), S1.syntax (B22: δ, ε and f⅋f, written
as syntax; synthesis 7240184179 §4) and S1.wire (B21's wiring, R00's `cutWirePairs`). Lean-only:
L.hMGU (`HMGU`). Support, proved: the output-star lemmas above (S0.exec), with the rows they had in
`CaseTyped.CopyLaw`. Generated here: nothing.

**Imports.** `CaseTyped.Behaviours`, and through it `LinkDiagram.nodup_freePorts`
(`CaseTyped.Diagrams`), which `LinkDiagram.freePortAt_injective` uses;
`LocalisedStellar.CutWirings`, for R00's wires (`cutWirePairs`); `LocalisedStellar.Freezing`, for
`freezeRay`; `FinitePrincipalMGUExistence`, for `ScopedEquation.SingleEquationMGUExists`.
`ScopedEquation.PrincipalFamilySolution`, `ScopeCode` and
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

end TranscendentalSyntax.MLL.CaseTyped
