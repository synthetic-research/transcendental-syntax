import Experiments.CaseTyped.Shadows

/-!
# R_c⁺: grounding, correctness as a sorted ground solution (F1)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is F1, the first foundation lemma of the R_c⁺ Lean
plan (issuecomment-7284732686, §0 Finding 3 and §3, "F: foundations"): a diagram is correct exactly
when it has a sorted ground solution. RIT (F2) and the tree lemma (F3) build on it.

**What it defines.**
- *The unscoped reading of a diagram's equations* (`LinkDiagram.EdgeHolds`, `LinkDiagram.Solves`): a
  term substitution `ξ v` at each vertex `v`, each vertex's variables kept apart as in
  `LinkDiagram.equation`, under which the two uncoloured rays of every edge become equal.
- *Sorted ground solutions and ground correctness* (`LinkDiagram.SortedGroundAt`,
  `LinkDiagram.SortedGroundSolution`, `LinkDiagram.GroundCorrect`): at each vertex, a sort context
  `Γ` that types the vertex's star (`RayTyped`), with `ξ v` a closed sorted substitution for `Γ`
  (`ClosedSorted`: a variable of sort `τ` gets a closed value of `V_τ`) and a closed R00 payload
  (`R00Payload`: plain, with no generated constructor) for each R00 variable; and the edges hold.
- *Diagrams whose edges link site rays* (`LinkDiagram.SiteEdges`): every edge links two site rays
  at one site, with plain payloads. Every `D_c`-diagram does (`LinkDiagram.siteEdges_of_dualC`).
- *Sort oracles* (`SortOracle`): which sorts are inhabited, with a value of each inhabited one, and
  the base constructor with a given result sort and symbol. They are the constructive content of the
  proof: one exists for every sort signature by choice (`SortOracle.classical`), and without choice
  from a value of every base sort and a list of the constructors (`SortOracle.ofData`), so for
  `genSignature` (`SortOracle.gen`) and `b4Signature` (`SortOracle.b4`).
- *The sort projection* (`SortOracle.project`): it sends a term, at a sort, to a term of that sort,
  keeping every constructor that fits the sort and filling the rest with defaults. It commutes with
  substituting into the terms of `T_τ` (`SortOracle.project_subst`), and with values as defaults it
  lands in `V_τ` (`SortOracle.project_value`). At R00 positions, `r00Project` strips variables,
  colours and generated constructors.
- *Maps of diagrams over one constellation* (`LinkDiagram.Hom`): vertices to vertices keeping their
  stars, edges to edges keeping their ray ends; a subdiagram is an injective one.

**What it proves.**
- *F1* (`pairDiagram_correct_iff_groundCorrect`): for `M` and `T` typed at `L`, a diagram of
  `M ⊎ T` under `D_c` is correct iff it has a sorted ground solution; in particular for every pair
  in `𝒰_c` (`PairUniverse.correct_iff_groundCorrect`), so for every diagram that `P_sh` counts. It
  holds for every diagram over any link relation whose edges link site rays at one site and whose
  vertex stars are typed (`LinkDiagram.correct_iff_groundCorrect`), so for execution's `D` too,
  given those two facts. `pairDiagram_correct_iff_groundCorrect_of_oracle` is the same with an
  oracle and no choice.
- *(⇐), immediate* (`LinkDiagram.correct_of_groundCorrect`, `LinkDiagram.correct_of_solves`): any
  unscoped solution, sorted or not, ground or not, gives a solution of the scoped equations, through
  one scope. No hypothesis.
- *(⇒)* (`LinkDiagram.groundCorrect_of_correct`): a scoped solution reads as an unscoped one through
  an injective coding of the scoped variables (`LinkDiagram.solves_of_correct`), and the sort
  projection turns it, vertex by vertex, into a sorted ground solution
  (`LinkDiagram.groundCorrect_of_solves`). It uses no most general unifier.
- *VH's step-4 fact, closure under principal solutions* (`SortOracle.inTWith_of_principal`): a
  principal solution of a family of `T_τ`-equations (or R00 equations), sorted by one context with
  Z2, sends a variable of sort `τ` to a term of `T_τ`'s shape whose every variable sits at an
  inhabited sort. F1 does not use it.
- *The API for F2 and later modules.* The edge-wise reading (`LinkDiagram.edgeHolds_iff_payloads`:
  an edge holds iff its two rays' ground payloads are equal); restriction along a map, to a
  subdiagram in particular (`LinkDiagram.Solves.comap`, `LinkDiagram.SortedGroundSolution.comap`);
  and extension along a map, as along a new vertex (`LinkDiagram.Solves.extend`,
  `LinkDiagram.SortedGroundSolution.extend`).
- *Moved out*, in the layering follow-up after D4 (the review of #481, §4): four structural helpers
  that were proved here and that F3 used, so that F3 need not import F1. `payload_of_rayTyped` is
  in `CaseTyped.Constellations`, `typed_pairUnion` in `CaseTyped.Bundles`, and
  `LinkDiagram.endRay` with `LinkDiagram.rayRef_endPort` in `CaseTyped.Diagrams`, their lowest
  owners; this module uses them from there.
- *Moved in*, in the same follow-up (the review of #490: "Move the … grounding-preserves-values
  lemmas to their actual foundational owners"): *grounding keeps values*. A value is fixed by the
  sort projection at its sort (`SortOracle.project_of_isValue`), so the sorted grounding keeps a
  value that a substitution already sends a term to (`SortOracle.subst_sortedGrounding_of_isValue`),
  both from `CaseTyped.CopyLaw`; and a closed sorted substitution sends a term of `T_τ` to a value
  of `τ` (`isValue_subst_of_closedSorted`, from `CaseTyped.JointRelations`), through
  `InTWith.subst` (substituting terms of the right sorts keeps a term in its language), which moved
  here from `CaseTyped.RelationalInvariance` with it: its proof rests on this module's
  `subst_unitTerm`, `subst_pairTerm` and `subst_baseTerm`, and eight later modules use it.
- *Moved in*, after the review of #519 (item 7: "Move hasVar_pairTerm to Grounding/term support"):
  the variables of `pair(u, v)` are those of `u` and of `v` (`hasVar_pairTerm`), from
  `CaseTyped.ProductPairing`, its statement unchanged, beside `subst_pairTerm` and the variables of
  a constructor's arguments (`hasVar_argsTerm`, `exists_hasVar_of_argsTerm`). No choice.

**The hypotheses of each direction.**
- (⇐): none. No typing, sorting, Z2, `BasesInhabited` or `HMGU`.
- (⇒): the typing of every vertex's star at `L` (B3: `StarTyped`, for a pair `Typed S L M` and
  `Typed S L T`), whose `InT` clause is the sorting (`GTerm.SortedBy` on source terms, one context
  per star) with Z2 (`GTerm.VarsInhabited`), through `GTerm.inT_encode_iff`; and edges between site
  rays at one site, which `D_c` gives. Z2 is what the projection needs at each variable and below
  each constructor of a typed payload (`sortInhabited_of_rayTyped`, `sortInhabited_of_inTWith`).
  Not used: `BasesInhabited` and `HMGU`. VH's second fact, that every sort has a ground term, is
  needed only where the projection needs a value: at the sorts of the variables and below the
  constructors of typed payloads, which Z2 keeps inhabited.
- The closure lemma: the equations sorted by one context with Z2 (`InT`), and principality of the
  solution among all substitutions. One sort per variable of the image, which `T_τ` under one
  context also asks, is not proved: it needs two sorts to be told apart (decidable equality of the
  base sorts, or choice).

**Choice.** `SortOracle.classical` and the theorems through it,
`pairDiagram_correct_iff_groundCorrect` and `PairUniverse.correct_iff_groundCorrect`, use
`Classical.choice`: a general sort signature gives no way to decide which sorts are inhabited, to
pick a value of each, or to decode a base constructor from its symbol. Everything else uses none, so
F1 at `genSignature` and `b4Signature`, through `SortOracle.gen` and `SortOracle.b4`, uses none.

**Choices made here.**
- *An R00 variable gets a closed R00 payload*, plain and with no generated constructor
  (`R00Payload`), slightly more than a closed plain term, so that no ground instance puts a
  generated constructor at an R00 position (B3). The projection gives it at no cost; (⇐) does not
  read it.
- *A sort context per vertex*, existential as in `StarTyped`, and a closed sorted substitution for
  all of it (`ClosedSorted`), as `InstanceSet` reads it. (⇒) cuts each context down to the
  variables of its star (`restrictCtx`), which keeps the typing.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence` at
934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- Correctness, B13: "A diagram is correct when its problem P(δ) is solvable" (H report l. 119;
  ES2022 Defs 2.21–2.23); each vertex's variables apart (vh `scoped`, `equations`, ll. 81–84,
  335–340), solved by Robinson unification with an occurs check (vh `mgu`, ll. 109–128;
  `diagrams`, `prune`, l. 360).
- Step 4 of η-ref's proof: "If δ is correct, ψ(π) lies in T_τ. Ground it by γ" (H report l. 353,
  in ll. 349–355), with the two facts it uses: "T_τ is closed under mgus of T_τ-equations; every
  sort has a ground term" (VH report ll. 50–55, the facts at ll. 52–53; VH record 7228702956).
- The sorting: "a τ-variable occurs only at τ-positions, and an R00 variable only at R00 positions"
  (H report ll. 170–173; TFa brief ll. 69, 90–95), and Z2 (tfsorts `CONFIG`, l. 19; `in_T`,
  ll. 94–100).
- The plan's statement of F1 (§0 Finding 3, l. 46): "A diagram is correct iff it is ground-correct
  with a sorted solution."

**What is not claimed.** Anything about saturation, shadows or the pole: correctness is about the
equations alone, and F1 says nothing of which diagrams are saturated or how they are counted. That
two sorted ground solutions of one diagram are related, or that one is principal, is not claimed.
The closure lemma is the shape-and-inhabitedness part of "`T_τ` is closed under mgus"; one sort
per variable of the image is not proved.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, given S0.sorts, S0.pres,
S0.universe, S0.interface, S0.duality and S0.psh as each rests on them
(`docs/case-typed-ledger.tsv`; F1's theorems and the closure lemma cite VH's record 7228702956 and
the plan). Supplied here: nothing. Generated here: nothing; F1 is a foundation lemma, with no item
of its own in the synthesis's §4.

**Imports.** `CaseTyped.Shadows`, for `PairUniverse` (B12, the pairs whose diagrams the pole
counts); through it the diagram layer (`LinkDiagram`, `PairDiagram`, `LinkDiagram.equation`,
`LinkDiagram.Correct`, `LinkDiagram.endRay`), the typed duality `DualC` and `pairUnion` with
`typed_pairUnion`, the typing (`RayTyped`, `StarTyped`, `Typed`, `R00Payload`,
`payload_of_rayTyped`), the term languages and values (`InTWith`, `InT`, `IsValue`,
`ClosedSorted`, `SortInhabited`) and the encoding; and from the main library `ScopedTerm`,
`ScopeCode.forFin`, `SourceDualDescent.toSource_subst_fromTerm`, `Term.varList` and
`Term.Ground`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Sort oracles -/

/-- **A sort oracle** (support; ledger S0.sorts): which sorts are inhabited, with a value of each
inhabited one, and the base constructor with a given result sort and symbol. The constructive data
of the sort projection; `SortOracle.classical` gives one for every signature, by choice. -/
structure SortOracle (S : SortSignature) where
  /-- A value of each inhabited sort, and `none` for an uninhabited one. -/
  value : CaseSort S.Base → Option (Term signature)
  /-- The value given is a value of the sort. -/
  value_some : ∀ {τ : CaseSort S.Base} {v : Term signature}, value τ = some v → IsValue S τ v
  /-- No value is given for an inhabited sort. -/
  value_none : ∀ {τ : CaseSort S.Base}, value τ = none → ¬ SortInhabited S τ
  /-- The base constructor of result sort `b` with the symbol `f`, if any. -/
  decode : S.Base → Nat → Option S.Ctor
  /-- What it gives has that result sort and that symbol. -/
  decode_some : ∀ {b : S.Base} {f : Nat} {c : S.Ctor}, decode b f = some c →
    S.result c = b ∧ baseSymbol (S.code c) = f
  /-- It finds every constructor. -/
  decode_ctor : ∀ c : S.Ctor, decode (S.result c) (baseSymbol (S.code c)) = some c

namespace SortOracle

variable (O : SortOracle S)

/-- **The oracle gives a value exactly at the inhabited sorts** (support; ledger S0.sorts). -/
theorem isSome_value_iff {τ : CaseSort S.Base} :
    (O.value τ).isSome = true ↔ SortInhabited S τ := by
  constructor
  · intro h
    cases hv : O.value τ with
    | none => rw [hv] at h; cases h
    | some v => exact ⟨v, O.value_some hv⟩
  · intro h
    cases hv : O.value τ with
    | none => exact absurd h (O.value_none hv)
    | some _ => rfl

end SortOracle

open Classical in
/-- **A sort oracle for every sort signature, by choice** (support; ledger S0.sorts): it decides
inhabitedness and picks values and constructors classically. The one use of `Classical.choice` in
this module. -/
noncomputable def SortOracle.classical (S : SortSignature) : SortOracle S where
  value τ := if h : SortInhabited S τ then some (Classical.choose h) else none
  value_some {τ _} hv := by
    by_cases h : SortInhabited S τ
    · rw [dite_eq_left h] at hv
      cases hv
      exact Classical.choose_spec h
    · rw [dite_eq_right h] at hv
      cases hv
  value_none {τ} hv h := by
    rw [dite_eq_left h] at hv
    cases hv
  decode b f :=
    if h : ∃ c, S.result c = b ∧ baseSymbol (S.code c) = f then some (Classical.choose h) else none
  decode_some {b f _} hc := by
    by_cases h : ∃ c, S.result c = b ∧ baseSymbol (S.code c) = f
    · rw [dite_eq_left h] at hc
      cases hc
      exact Classical.choose_spec h
    · rw [dite_eq_right h] at hc
      cases hc
  decode_ctor c := by
    have h : ∃ c', S.result c' = S.result c ∧ baseSymbol (S.code c') = baseSymbol (S.code c) :=
      ⟨c, rfl, rfl⟩
    rw [dite_eq_left h]
    exact congrArg some (S.code_injective (baseSymbol_injective (Classical.choose_spec h).2))

/-- **A value of every sort, from a value of every base sort** (support; ledger S0.pres): `⋆`, the
left injection, the pair, and the given base values. -/
def caseValue (bv : S.Base → Term signature) : CaseSort S.Base → Term signature
  | .one => unitTerm
  | .sum a _ => inlTerm (caseValue bv a)
  | .prod a b => pairTerm (caseValue bv a) (caseValue bv b)
  | .base b => bv b

theorem isValue_caseValue {bv : S.Base → Term signature}
    (hbv : ∀ b, IsValue S (.base b) (bv b)) : ∀ τ, IsValue S τ (caseValue bv τ)
  | .one => InTWith.unit
  | .sum a _ => InTWith.inl (isValue_caseValue hbv a)
  | .prod a b => InTWith.pair (isValue_caseValue hbv a) (isValue_caseValue hbv b)
  | .base b => hbv b

/-- **A sort oracle without choice** (support; ledger S0.sorts), from a value of every base sort
(the data form of `BasesInhabited`), a list of all constructors (the data form of `FiniteCtors`) and
decidable equality of the base sorts. Every sort is then inhabited. -/
def SortOracle.ofData [DecidableEq S.Base] (bv : S.Base → Term signature)
    (hbv : ∀ b, IsValue S (.base b) (bv b)) (cs : List S.Ctor) (hcs : ∀ c, c ∈ cs) :
    SortOracle S where
  value τ := some (caseValue bv τ)
  value_some hv := by
    cases hv
    exact isValue_caseValue hbv _
  value_none hv := by cases hv
  decode b f := cs.find? fun c => decide (S.result c = b) && baseSymbol (S.code c) == f
  decode_some hc := by
    have h := List.find?_some hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  decode_ctor c := by
    cases h : cs.find? (fun c' => decide (S.result c' = S.result c) &&
        baseSymbol (S.code c') == baseSymbol (S.code c)) with
    | none =>
        have hpos : (decide (S.result c = S.result c) &&
            baseSymbol (S.code c) == baseSymbol (S.code c)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, Nat.beq_refl _⟩
        exact absurd hpos (List.find?_eq_none.mp h c (hcs c))
    | some c' =>
        have hc' := List.find?_some h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
        exact congrArg some (S.code_injective (baseSymbol_injective hc'.2))

/-- **The sort oracle of the generated types** (support; ledger S0.sorts): `genSignature` has no
base sort and no base constructor. No choice. -/
def SortOracle.gen : SortOracle genSignature :=
  @SortOracle.ofData genSignature (fun a => nomatch (a : Empty)) (fun b => nomatch (b : Empty))
    (fun b => nomatch (b : Empty)) [] (fun c => nomatch (c : Empty))

/-- **A value of each of B4's base sorts** (support; ledger S0.pres): `â`, `x̂`, `û` and `0`. -/
def b4BaseValue : B4Sort → Term signature
  | .B => baseTerm b4Signature B4Ctor.a fun i => i.elim0
  | .E => baseTerm b4Signature B4Ctor.x fun i => i.elim0
  | .U => baseTerm b4Signature B4Ctor.u fun i => i.elim0
  | .N => baseTerm b4Signature B4Ctor.zero fun i => i.elim0

theorem isValue_b4BaseValue : ∀ b : B4Sort, IsValue b4Signature (.base b) (b4BaseValue b)
  | .B => InTWith.base (S := b4Signature) (c := B4Ctor.a) fun i => i.elim0
  | .E => InTWith.base (S := b4Signature) (c := B4Ctor.x) fun i => i.elim0
  | .U => InTWith.base (S := b4Signature) (c := B4Ctor.u) fun i => i.elim0
  | .N => InTWith.base (S := b4Signature) (c := B4Ctor.zero) fun i => i.elim0

/-- **B4's constructors, listed** (support; ledger S0.sorts). -/
def b4Ctors : List B4Ctor :=
  [B4Ctor.a, B4Ctor.b, B4Ctor.x, B4Ctor.y, B4Ctor.z, B4Ctor.u, B4Ctor.zero, B4Ctor.succ]

theorem mem_b4Ctors : ∀ c : B4Ctor, c ∈ b4Ctors
  | .a => .head _
  | .b => .tail _ (.head _)
  | .x => .tail _ (.tail _ (.head _))
  | .y => .tail _ (.tail _ (.tail _ (.head _)))
  | .z => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .u => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | .zero => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | .succ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

/-- **The sort oracle of B4's signature** (support; ledger S0.sorts). No choice. -/
def SortOracle.b4 : SortOracle b4Signature :=
  @SortOracle.ofData b4Signature (inferInstanceAs (DecidableEq B4Sort)) b4BaseValue
    isValue_b4BaseValue b4Ctors mem_b4Ctors

/-! ## Shapes -/

/-- **The shape expected at a position** (support; ledger S0.sorts): a term of a sort, R00's `a·b`
of two shapes, or the constant `l`. The arguments of a pair and of a base constructor have
compound shapes (B2′'s `pair(a, b) := h_pair(a·b)` and `argsTerm`). -/
inductive SortShape (B : Type) where
  /-- A term of the sort `τ`. -/
  | sort (τ : CaseSort B)
  /-- `a·b`. -/
  | dot (a b : SortShape B)
  /-- The constant `l`. -/
  | leaf

namespace SortShape

variable {B : Type}

/-- **The shape of a constructor's arguments** (support; ledger S0.sorts), after `argsTerm`: `l`
for none, the sort for one, `a·(b·…)` for more. -/
def ofArgs : List (CaseSort B) → SortShape B
  | [] => .leaf
  | [a] => .sort a
  | a :: b :: rest => .dot (.sort a) (ofArgs (b :: rest))

/-- **A shape filled with defaults** (support; ledger S0.sorts): `d τ` at each sort. -/
def fill (d : CaseSort B → Term signature) : SortShape B → Term signature
  | .sort τ => d τ
  | .dot a b => MLL.dot (a.fill d) (b.fill d)
  | .leaf => branchTerm .left

/-- **A term of a shape** (support; ledger S0.sorts), its variables under the condition `V`: in
`InTWith S V τ` at a sort, a `dot` of terms of the two shapes, or `l`. -/
def Pattern (S : SortSignature) (V : Nat → CaseSort S.Base → Prop) :
    SortShape S.Base → Term signature → Prop
  | .sort τ, t => InTWith S V τ t
  | .dot a b, t => ∃ u v, t = MLL.dot u v ∧ Pattern S V a u ∧ Pattern S V b v
  | .leaf, t => t = branchTerm .left

/-- **A closed value of a shape** (support; ledger S0.pres): a pattern with no variable. -/
abbrev Value (S : SortSignature) : SortShape S.Base → Term signature → Prop :=
  Pattern S fun _ _ => False

end SortShape

/-- **The terms of a constructor's argument shape are its arguments** (support; ledger S0.sorts). -/
theorem pattern_ofArgs {V : Nat → CaseSort S.Base → Prop} :
    ∀ (l : List (CaseSort S.Base)) {w : Term signature},
      SortShape.Pattern S V (SortShape.ofArgs l) w →
        ∃ us : Fin l.length → Term signature, w = argsTerm l.length us ∧
          ∀ i, InTWith S V (l.get i) (us i)
  | [], _, h => ⟨Fin.elim0, h, fun i => i.elim0⟩
  | [_], w, h => ⟨fun _ => w, rfl, fun i => Fin.cases h (fun j => j.elim0) i⟩
  | _ :: b :: rest, _, ⟨v₁, _, rfl, h₁, h₂⟩ => by
      obtain ⟨us, rfl, hus⟩ := pattern_ofArgs (b :: rest) h₂
      refine ⟨Fin.cases v₁ us, rfl, fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact h₁
      | succ j => exact hus j

/-- **The symbol of a plain head** (support; ledger S0.sorts), `none` for a colour. -/
def plainHeadSymbol? : Head signature → Option Nat
  | .plain f => some f
  | .colour _ _ _ => none

theorem plainHeadSymbol?_eq_some {h : Head signature} {f : Nat} :
    plainHeadSymbol? h = some f ↔ h = .plain f := by
  cases h with
  | plain g =>
      constructor
      · intro e
        cases e
        rfl
      · intro e
        cases e
        rfl
  | colour _ _ _ =>
      constructor
      · intro e
        cases e
      · intro e
        cases e

/-- **A term has the `dot` and `l` structure of a shape** (support; ledger S0.sorts), down to its
sort positions, which any term fits. -/
def fitsShape {B : Type} : SortShape B → Term signature → Bool
  | .sort _, _ => true
  | .leaf, .var _ => false
  | .leaf, .app h _ => plainHeadSymbol? h == some 2
  | .dot _ _, .var _ => false
  | .dot a b, .app h args =>
      plainHeadSymbol? h == some 1 &&
        (if h0 : 0 < h.arity then fitsShape a (args ⟨0, h0⟩) else false) &&
        (if h1 : 1 < h.arity then fitsShape b (args ⟨1, h1⟩) else false)

theorem fitsShape_dot {B : Type} (u v : Term signature) (sa sb : SortShape B) :
    fitsShape (.dot sa sb) (dot u v) = (fitsShape sa u && fitsShape sb v) := rfl

theorem fitsShape_argsTerm {B : Type} :
    ∀ (l : List (CaseSort B)) (ws : Fin l.length → Term signature),
      fitsShape (SortShape.ofArgs l) (argsTerm l.length ws) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, ws => by
      show fitsShape (.dot (.sort a) (SortShape.ofArgs (b :: rest)))
        (dot (ws 0) (argsTerm (rest.length + 1) fun i => ws i.succ)) = true
      rw [fitsShape_dot]
      exact fitsShape_argsTerm (b :: rest) fun i => ws i.succ

/-- **The argument at a position** (support; ledger S0.sorts), or a variable past the arity. -/
def argAt (h : Head signature) (args : Fin h.arity → Term signature) (i : Nat) : Term signature :=
  if hi : i < h.arity then args ⟨i, hi⟩ else .var 0

theorem argAt_ctorTerm {f : Nat} (hf : 6 ≤ f) (u : Term signature) :
    argAt (.plain f) (fun _ => u) 0 = u := by
  have hpos : 0 < (Head.plain f : Head signature).arity := lt_arity_of_six_le hf
  exact dite_eq_left hpos

theorem fin_eq_zero_of_six_le {f : Nat} (hf : 6 ≤ f)
    (i : Fin (Head.plain f : Head signature).arity)
    (p0 : 0 < (Head.plain f : Head signature).arity) : i = ⟨0, p0⟩ := by
  have h1 : (Head.plain f : Head signature).arity = 1 := by
    show (if f = 1 then 2 else if f = 2 ∨ f = 3 ∨ f = 5 then 0 else 1) = 1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have := i.isLt
  exact Fin.ext (by omega)

/-! ## Typed terms -/

theorem subst_unitTerm (θ : Nat → Term signature) : Term.subst θ unitTerm = unitTerm := by
  unfold unitTerm
  rw [subst_ctorTerm, subst_branchTerm]

theorem subst_pairTerm (θ : Nat → Term signature) (u v : Term signature) :
    Term.subst θ (pairTerm u v) = pairTerm (Term.subst θ u) (Term.subst θ v) := by
  unfold pairTerm
  rw [subst_ctorTerm, subst_dot]

theorem subst_baseTerm (θ : Nat → Term signature) (c : S.Ctor)
    (us : Fin (S.args c).length → Term signature) :
    Term.subst θ (baseTerm S c us) = baseTerm S c fun i => Term.subst θ (us i) := by
  unfold baseTerm
  rw [subst_ctorTerm, subst_argsTerm]

/-- **A sort with a term whose variables have inhabited sorts is inhabited** (support; ledger
S0.sorts): with Z2, `T_τ` is empty at an uninhabited `τ`. -/
theorem sortInhabited_of_inTWith {V : Nat → CaseSort S.Base → Prop}
    (hV : ∀ x s, V x s → SortInhabited S s) {τ : CaseSort S.Base} {t : Term signature}
    (h : InTWith S V τ t) : SortInhabited S τ := by
  induction h with
  | var hv => exact hV _ _ hv
  | unit => exact ⟨_, InTWith.unit⟩
  | inl _ ih => obtain ⟨_, hv⟩ := ih; exact ⟨_, InTWith.inl hv⟩
  | inr _ ih => obtain ⟨_, hv⟩ := ih; exact ⟨_, InTWith.inr hv⟩
  | pair _ _ ih₁ ih₂ =>
      obtain ⟨_, h₁⟩ := ih₁
      obtain ⟨_, h₂⟩ := ih₂
      exact ⟨_, InTWith.pair h₁ h₂⟩
  | base _ ih =>
      obtain ⟨_, hvs⟩ := exists_fin_family ih
      exact ⟨_, InTWith.base hvs⟩

theorem sortInhabited_prod {a b : CaseSort S.Base} (h : SortInhabited S (.prod a b)) :
    SortInhabited S a ∧ SortInhabited S b := by
  obtain ⟨v, hv⟩ := h
  unfold IsValue at hv
  cases hv with
  | var hx => exact hx.elim
  | pair h₁ h₂ => exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

theorem hasVar_argsTerm {x : Nat} :
    ∀ (n : Nat) (us : Fin n → Term signature) (i : Fin n), (us i).HasVar x →
      (argsTerm n us).HasVar x
  | 0, _, i, _ => i.elim0
  | 1, _, ⟨0, _⟩, h => h
  | n + 2, us, i, h => by
      induction i using Fin.cases with
      | zero => exact ⟨⟨0, by decide⟩, h⟩
      | succ j => exact ⟨⟨1, by decide⟩, hasVar_argsTerm (n + 1) (fun k => us k.succ) j h⟩

theorem exists_hasVar_of_argsTerm {x : Nat} :
    ∀ (n : Nat) (us : Fin n → Term signature), (argsTerm n us).HasVar x →
      ∃ i, (us i).HasVar x
  | 0, _, ⟨i, _⟩ => i.elim0
  | 1, _, h => ⟨0, h⟩
  | _ + 2, _, ⟨⟨0, _⟩, h⟩ => ⟨0, h⟩
  | n + 2, us, ⟨⟨1, _⟩, h⟩ => by
      obtain ⟨i, hi⟩ := exists_hasVar_of_argsTerm (n + 1) (fun k => us k.succ) h
      exact ⟨i.succ, hi⟩
  | _ + 2, _, ⟨⟨k + 2, hk⟩, _⟩ => absurd (show k + 2 < 2 from hk) (by omega)

/-- **The variables of `pair(u, v)` are those of `u` and of `v`** (support; ledger L.encoding).
Moved here from `CaseTyped.ProductPairing`, its statement unchanged (the review of #519, item 7:
"Move hasVar_pairTerm to Grounding/term support"). -/
theorem hasVar_pairTerm {u v : Term signature} {x : Nat} :
    (pairTerm u v).HasVar x ↔ u.HasVar x ∨ v.HasVar x := by
  constructor
  · rintro ⟨-, j, hj⟩
    by_cases h0 : j.val = 0
    · exact .inl (by simpa [h0] using hj)
    · exact .inr (by simpa [h0] using hj)
  · rintro (h | h)
    · exact ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .pair)⟩, ⟨0, by decide⟩, h⟩
    · exact ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .pair)⟩, ⟨1, by decide⟩, h⟩

/-- **Every variable of a term of `T_τ` meets the variable condition** (support; ledger S0.sorts).
-/
theorem InTWith.exists_of_hasVar {V : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) {x : Nat} (hx : t.HasVar x) : ∃ s, V x s := by
  induction h with
  | var hv => exact ⟨_, hx ▸ hv⟩
  | unit => obtain ⟨_, j, _⟩ := hx; exact j.elim0
  | inl _ ih => obtain ⟨_, hx⟩ := hx; exact ih hx
  | inr _ ih => obtain ⟨_, hx⟩ := hx; exact ih hx
  | @pair a b u v _ _ ih₁ ih₂ =>
      obtain ⟨_, ⟨j, hj⟩, hx⟩ := hx
      by_cases h0 : j = 0
      · subst h0
        exact ih₁ hx
      · have hj1 : (if j = 0 then u else v) = v := ite_eq_right h0
        exact ih₂ (by rw [← hj1]; exact hx)
  | @base c us _ ih =>
      obtain ⟨_, hx⟩ := hx
      obtain ⟨i, hi⟩ := exists_hasVar_of_argsTerm _ us hx
      exact ih i hi

/-- **The variable condition matters only at the variables of the term** (support; ledger
S0.sorts). -/
theorem InTWith.congr_vars {V V' : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) :
    (∀ x s, t.HasVar x → V x s → V' x s) → InTWith S V' τ t := by
  induction h with
  | var hv => exact fun hV => .var (hV _ _ rfl hv)
  | unit => exact fun _ => .unit
  | inl _ ih => exact fun hV => .inl (ih fun x s hx => hV x s ⟨⟨0, by decide⟩, hx⟩)
  | inr _ ih => exact fun hV => .inr (ih fun x s hx => hV x s ⟨⟨0, by decide⟩, hx⟩)
  | pair _ _ ih₁ ih₂ =>
      exact fun hV => .pair (ih₁ fun x s hx => hV x s ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hx⟩)
        (ih₂ fun x s hx => hV x s ⟨⟨0, by decide⟩, ⟨1, by decide⟩, hx⟩)
  | @base c us _ ih =>
      exact fun hV => .base fun i => ih i fun x s hx =>
        hV x s ⟨⟨0, lt_arity_of_six_le (six_le_baseSymbol _)⟩, hasVar_argsTerm _ us i hx⟩

/-- **Substituting terms of the right sorts keeps a term in its language** (support; ledger
S0.sorts): if `ζ` sends each variable allowed by `V` at sort `s` into `T_s` under `V'`, then `ζ`
sends `T_τ` under `V` into `T_τ` under `V'`. -/
theorem InTWith.subst {V V' : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) {ζ : Nat → Term signature}
    (hζ : ∀ x s, V x s → InTWith S V' s (ζ x)) : InTWith S V' τ (Term.subst ζ t) := by
  induction h with
  | var hv => exact hζ _ _ hv
  | unit => rw [subst_unitTerm]; exact .unit
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | pair _ _ ih₁ ih₂ => rw [subst_pairTerm]; exact .pair ih₁ ih₂
  | base _ ih => rw [subst_baseTerm]; exact .base ih

/-- **Values are closed** (support; ledger S0.pres). -/
theorem ground_of_isValue {τ : CaseSort S.Base} {v : Term signature} (h : IsValue S τ v) :
    Term.Ground v :=
  Term.ground_iff_forall_not_hasVar.mpr fun _ hx => (InTWith.exists_of_hasVar h hx).elim
    fun _ h => h

/-! ## The sort projection -/

namespace SortOracle

variable (O : SortOracle S)

/-- **Whether a shape is inhabited** (support; ledger S0.sorts), by the oracle. -/
def inhabitedB : SortShape S.Base → Bool
  | .sort τ => (O.value τ).isSome
  | .dot a b => inhabitedB a && inhabitedB b
  | .leaf => true

/-- **The value defaults** (support; ledger S0.pres): the oracle's value of each inhabited sort. -/
def dflt (τ : CaseSort S.Base) : Term signature := (O.value τ).getD (branchTerm .left)

/-- **The shape expected of the `i`-th argument of a head at a shape** (support; ledger S0.sorts),
when the head fits the shape. -/
def childShape (h : Head signature) (sh : SortShape S.Base) (i : Nat) : SortShape S.Base :=
  match sh with
  | .dot a b => if i = 0 then a else b
  | .sort (.sum a b) => if plainHeadSymbol? h = some GenCtor.inl.symbol then .sort a else .sort b
  | .sort (.prod a b) => .dot (.sort a) (.sort b)
  | .sort (.base b) =>
      match plainHeadSymbol? h with
      | some f =>
          match O.decode b f with
          | some c => .ofArgs (S.args c)
          | none => .leaf
      | none => .leaf
  | _ => .leaf

/-- **One step of the projection** (support; ledger S0.sorts): from the head, the shape, the
arguments `a` and their projections `r`, the constructor kept when it fits the shape and its
argument sorts are inhabited, and the default `d` otherwise. -/
def build (d : CaseSort S.Base → Term signature) (h : Head signature) (sh : SortShape S.Base)
    (a r : Nat → Term signature) : Term signature :=
  match sh with
  | .leaf => branchTerm .left
  | .dot sa sb =>
      if plainHeadSymbol? h = some 1 then dot (r 0) (r 1) else (SortShape.dot sa sb).fill d
  | .sort .one =>
      if plainHeadSymbol? h = some GenCtor.unit.symbol ∧
          fitsShape (SortShape.leaf : SortShape S.Base) (a 0) = true
      then unitTerm else d .one
  | .sort (.sum τa τb) =>
      if plainHeadSymbol? h = some GenCtor.inl.symbol ∧ (O.value τa).isSome = true then
        inlTerm (r 0)
      else if plainHeadSymbol? h = some GenCtor.inr.symbol ∧ (O.value τb).isSome = true then
        inrTerm (r 0)
      else d (.sum τa τb)
  | .sort (.prod τa τb) =>
      if plainHeadSymbol? h = some GenCtor.pair.symbol ∧
          fitsShape (SortShape.dot (.sort τa) (.sort τb)) (a 0) = true
      then ctorTerm GenCtor.pair.symbol (r 0) else d (.prod τa τb)
  | .sort (.base b) =>
      match plainHeadSymbol? h with
      | some f =>
          match O.decode b f with
          | some c =>
              if O.inhabitedB (.ofArgs (S.args c)) = true ∧
                  fitsShape (SortShape.ofArgs (S.args c)) (a 0) = true
              then ctorTerm f (r 0) else d (.base b)
          | none => d (.base b)
      | none => d (.base b)

/-- **The sort projection** (support; ledger S0.sorts): a term, at a shape, to a term of the shape,
keeping each constructor that fits and filling the rest with the defaults `d`. With the value
defaults it lands in the values (`project_value`); with any defaults it commutes with substituting
into the terms of `T_τ` (`project_subst`). -/
def project (d : CaseSort S.Base → Term signature) :
    Term signature → SortShape S.Base → Term signature
  | .var _, sh => sh.fill d
  | .app h args, sh => O.build d h sh (argAt h args) fun i =>
      if hi : i < h.arity then project d (args ⟨i, hi⟩) (O.childShape h sh i) else branchTerm .left

theorem project_dot (d : CaseSort S.Base → Term signature) (u v : Term signature)
    (sa sb : SortShape S.Base) :
    O.project d (dot u v) (.dot sa sb) = dot (O.project d u sa) (O.project d v sb) := rfl

theorem project_unit (d : CaseSort S.Base → Term signature) :
    O.project d unitTerm (.sort .one) = unitTerm := rfl

theorem project_inl (d : CaseSort S.Base → Term signature) {a b : CaseSort S.Base}
    (ha : (O.value a).isSome = true) (u : Term signature) :
    O.project d (inlTerm u) (.sort (.sum a b)) = inlTerm (O.project d u (.sort a)) := by
  show O.build d _ _ _ _ = _
  simp only [build, plainHeadSymbol?, ha, and_self, ↓reduceIte]
  rfl

theorem project_inr (d : CaseSort S.Base → Term signature) {a b : CaseSort S.Base}
    (hb : (O.value b).isSome = true) (u : Term signature) :
    O.project d (inrTerm u) (.sort (.sum a b)) = inrTerm (O.project d u (.sort b)) := by
  show O.build d _ _ _ _ = _
  simp only [build, plainHeadSymbol?, hb, and_self, ↓reduceIte, GenCtor.symbol,
    Option.some.injEq, show (10 : Nat) ≠ 8 by decide, false_and]
  rfl

theorem project_pair (d : CaseSort S.Base → Term signature) {a b : CaseSort S.Base}
    (u v : Term signature) :
    O.project d (pairTerm u v) (.sort (.prod a b)) =
      pairTerm (O.project d u (.sort a)) (O.project d v (.sort b)) := by
  show O.build d _ _ _ _ = _
  simp only [build]
  rw [ite_eq_left ⟨rfl, rfl⟩]
  rfl

theorem project_argsTerm (d : CaseSort S.Base → Term signature) :
    ∀ (l : List (CaseSort S.Base)) (ws : Fin l.length → Term signature),
      O.project d (argsTerm l.length ws) (SortShape.ofArgs l) =
        argsTerm l.length fun i => O.project d (ws i) (.sort (l.get i))
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, ws => by
      show O.project d (dot (ws 0) (argsTerm (List.length (b :: rest)) fun i => ws i.succ))
        (.dot (.sort a) (SortShape.ofArgs (b :: rest))) = _
      rw [project_dot, project_argsTerm d (b :: rest)]
      rfl

theorem project_base (d : CaseSort S.Base → Term signature) (c : S.Ctor)
    (hc : O.inhabitedB (SortShape.ofArgs (S.args c)) = true)
    (us : Fin (S.args c).length → Term signature) :
    O.project d (baseTerm S c us) (.sort (.base (S.result c))) =
      baseTerm S c fun i => O.project d (us i) (.sort ((S.args c).get i)) := by
  have hf : 6 ≤ baseSymbol (S.code c) := six_le_baseSymbol _
  have hpos : 0 < (Head.plain (baseSymbol (S.code c)) : Head signature).arity :=
    lt_arity_of_six_le hf
  show O.build d _ _ _ _ = _
  simp only [build, plainHeadSymbol?, O.decode_ctor c]
  rw [argAt_ctorTerm hf, ite_eq_left ⟨hc, fitsShape_argsTerm _ us⟩, dite_eq_left hpos]
  simp only [childShape, plainHeadSymbol?, O.decode_ctor c]
  rw [project_argsTerm]
  rfl

theorem dflt_value {τ : CaseSort S.Base} (h : (O.value τ).isSome = true) :
    IsValue S τ (O.dflt τ) := by
  unfold dflt
  cases hv : O.value τ with
  | none => rw [hv] at h; cases h
  | some v => exact O.value_some hv

theorem fill_value : ∀ (sh : SortShape S.Base), O.inhabitedB sh = true →
    SortShape.Value S sh (sh.fill O.dflt)
  | .sort _, h => O.dflt_value h
  | .dot a b, h => by
      have h' : O.inhabitedB a = true ∧ O.inhabitedB b = true := Bool.and_eq_true_iff.mp h
      exact ⟨_, _, rfl, fill_value a h'.1, fill_value b h'.2⟩
  | .leaf, _ => rfl

theorem inhabitedB_ofArgs : ∀ (l : List (CaseSort S.Base)), (∀ i, SortInhabited S (l.get i)) →
    O.inhabitedB (SortShape.ofArgs l) = true
  | [], _ => rfl
  | [_], h => O.isSome_value_iff.mpr (h ⟨0, Nat.zero_lt_one⟩)
  | a :: b :: rest, h => by
      have ha : SortInhabited S a := h ⟨0, Nat.zero_lt_succ _⟩
      show ((O.value a).isSome && O.inhabitedB (SortShape.ofArgs (b :: rest))) = true
      rw [O.isSome_value_iff.mpr ha, inhabitedB_ofArgs (b :: rest) fun i => h i.succ]
      rfl

/-- **With the value defaults, the projection at an inhabited shape is a value of it** (support;
ledger S0.pres). -/
theorem project_value (t : Term signature) : ∀ (sh : SortShape S.Base), O.inhabitedB sh = true →
    SortShape.Value S sh (O.project O.dflt t sh) := by
  induction t with
  | var _ => exact fun sh h => O.fill_value sh h
  | app hd args ih =>
      intro sh h
      show SortShape.Value S sh (O.build O.dflt hd sh (argAt hd args) _)
      cases sh with
      | leaf => rfl
      | dot sa sb =>
          have hab : O.inhabitedB sa = true ∧ O.inhabitedB sb = true := Bool.and_eq_true_iff.mp h
          simp only [build]
          split
          · rename_i h1
            obtain rfl := plainHeadSymbol?_eq_some.mp h1
            rw [dite_eq_left (show 0 < (Head.plain 1 : Head signature).arity by decide),
              dite_eq_left (show 1 < (Head.plain 1 : Head signature).arity by decide)]
            exact ⟨_, _, rfl, ih _ sa hab.1, ih _ sb hab.2⟩
          · exact O.fill_value (.dot sa sb) h
      | sort τ =>
          cases τ with
          | one =>
              simp only [build]
              split
              · exact InTWith.unit
              · exact O.dflt_value h
          | sum a b =>
              simp only [build]
              split
              · rename_i hc
                obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                have p0 : 0 < (Head.plain GenCtor.inl.symbol : Head signature).arity :=
                  lt_arity_of_six_le (GenCtor.six_le_symbol .inl)
                rw [dite_eq_left p0]
                exact InTWith.inl (ih _ (.sort a) hc.2)
              · split
                · rename_i hc
                  obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                  have p0 : 0 < (Head.plain GenCtor.inr.symbol : Head signature).arity :=
                    lt_arity_of_six_le (GenCtor.six_le_symbol .inr)
                  rw [dite_eq_left p0]
                  exact InTWith.inr (ih _ (.sort b) hc.2)
                · exact O.dflt_value h
          | prod a b =>
              simp only [build]
              split
              · rename_i hc
                obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                have hpos : 0 < (Head.plain GenCtor.pair.symbol : Head signature).arity :=
                  lt_arity_of_six_le (GenCtor.six_le_symbol .pair)
                rw [dite_eq_left hpos]
                obtain ⟨ha, hb⟩ := sortInhabited_prod (O.isSome_value_iff.mp h)
                have hdot : O.inhabitedB (.dot (.sort a) (.sort b)) = true := by
                  show ((O.value a).isSome && (O.value b).isSome) = true
                  rw [O.isSome_value_iff.mpr ha, O.isSome_value_iff.mpr hb]
                  rfl
                obtain ⟨v₁, v₂, hv, h₁, h₂⟩ := ih ⟨0, hpos⟩ (.dot (.sort a) (.sort b)) hdot
                change SortShape.Value S _ (ctorTerm GenCtor.pair.symbol
                  (O.project O.dflt (args ⟨0, hpos⟩) (.dot (.sort a) (.sort b))))
                rw [hv]
                exact InTWith.pair h₁ h₂
              · exact O.dflt_value h
          | base b =>
              simp only [build]
              split
              · rename_i f hf
                split
                · rename_i c hc
                  split
                  · rename_i hcond
                    obtain ⟨hres, hsym⟩ := O.decode_some hc
                    obtain rfl := plainHeadSymbol?_eq_some.mp hf
                    subst hsym hres
                    have hpos : 0 < (Head.plain (baseSymbol (S.code c)) : Head signature).arity :=
                      lt_arity_of_six_le (six_le_baseSymbol _)
                    rw [dite_eq_left hpos]
                    have hcs : O.childShape (.plain (baseSymbol (S.code c)))
                        (.sort (.base (S.result c))) 0 = .ofArgs (S.args c) := by
                      simp only [childShape, plainHeadSymbol?, hc]
                    rw [hcs]
                    obtain ⟨us, hus, hv⟩ := pattern_ofArgs _ (ih ⟨0, hpos⟩ _ hcond.1)
                    rw [hus]
                    exact InTWith.base hv
                  · exact O.dflt_value h
                · exact O.dflt_value h
              · exact O.dflt_value h

/-- **The projection commutes with substitution into `T_τ`** (support; ledger S0.sorts), for any
defaults: if `ζ` sends each variable of sort `s` to the projection at `s` of its image under `θ`,
then `ζ` sends a term of `T_τ` to the projection at `τ` of its image under `θ`. Z2 keeps every sort
below a constructor of the term inhabited, so the projection keeps the constructor. -/
theorem project_subst (d : CaseSort S.Base → Term signature) {Γ : SortCtx S}
    {θ ζ : Nat → Term signature} (hζ : ∀ x s, Γ x = some s → ζ x = O.project d (θ x) (.sort s))
    {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    Term.subst ζ t = O.project d (Term.subst θ t) (.sort τ) := by
  unfold InT at ht
  induction ht with
  | var hv => exact hζ _ _ hv.1
  | unit => rw [subst_unitTerm, subst_unitTerm]; rfl
  | inl hu ih =>
      have ha := O.isSome_value_iff.mpr (sortInhabited_of_inTWith (fun _ _ h => h.2) hu)
      show inlTerm (Term.subst ζ _) = O.project d (inlTerm (Term.subst θ _)) _
      rw [ih, O.project_inl d ha]
  | inr hu ih =>
      have hb := O.isSome_value_iff.mpr (sortInhabited_of_inTWith (fun _ _ h => h.2) hu)
      show inrTerm (Term.subst ζ _) = O.project d (inrTerm (Term.subst θ _)) _
      rw [ih, O.project_inr d hb]
  | pair _ _ ih₁ ih₂ =>
      rw [subst_pairTerm, subst_pairTerm, ih₁, ih₂, O.project_pair]
  | @base c us hus ih =>
      have hc : O.inhabitedB (SortShape.ofArgs (S.args c)) = true :=
        O.inhabitedB_ofArgs _ fun i => sortInhabited_of_inTWith (fun _ _ h => h.2) (hus i)
      rw [subst_baseTerm, subst_baseTerm, O.project_base d c hc]
      exact congrArg (baseTerm S c) (funext ih)

end SortOracle

/-! ## R00 positions -/

/-- **A generated constructor's symbol, decided** (support; ledger S0.universe). -/
def genSymbolB (f : Nat) : Bool := f == 6 || f == 8 || f == 10 || f == 12

theorem genSymbolB_iff {f : Nat} : genSymbolB f = true ↔ IsGenSymbol f := by
  constructor
  · intro h
    simp only [genSymbolB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl
    · exact ⟨.unit, rfl⟩
    · exact ⟨.inl, rfl⟩
    · exact ⟨.inr, rfl⟩
    · exact ⟨.pair, rfl⟩
  · rintro ⟨g, rfl⟩
    cases g <;> rfl

/-- **The projection at R00 positions** (support; ledger S0.universe): variables, colours and
generated constructors become `l`, and every other plain symbol is kept. -/
def r00Project : Term signature → Term signature
  | .var _ => branchTerm .left
  | .app (.plain f) args =>
      if genSymbolB f then branchTerm .left else .app (.plain f) fun i => r00Project (args i)
  | .app (.colour _ _ _) _ => branchTerm .left

theorem ground_branchTerm (b : Branch) : Term.Ground (branchTerm b) := by
  cases b <;> exact fun i => i.elim0

theorem noGenCtor_branchTerm (b : Branch) : NoGenCtor (branchTerm b) := by
  cases b
  · exact ⟨fun ⟨g, hg⟩ => absurd hg (by cases g <;> decide), fun i => i.elim0⟩
  · exact ⟨fun ⟨g, hg⟩ => absurd hg (by cases g <;> decide), fun i => i.elim0⟩

theorem r00Project_ground : ∀ t : Term signature, Term.Ground (r00Project t)
  | .var _ => ground_branchTerm _
  | .app (.plain f) args => by
      unfold r00Project
      split
      · exact ground_branchTerm _
      · exact fun i => r00Project_ground (args i)
  | .app (.colour _ _ _) _ => ground_branchTerm _

theorem r00Project_plain : ∀ t : Term signature, PlainTerm (r00Project t)
  | .var _ => plainTerm_branchTerm _
  | .app (.plain f) args => by
      unfold r00Project
      split
      · exact plainTerm_branchTerm _
      · exact .app f _ fun i => r00Project_plain (args i)
  | .app (.colour _ _ _) _ => plainTerm_branchTerm _

theorem r00Project_noGenCtor : ∀ t : Term signature, NoGenCtor (r00Project t)
  | .var _ => noGenCtor_branchTerm _
  | .app (.plain f) args => by
      unfold r00Project
      split
      · exact noGenCtor_branchTerm _
      · rename_i hf
        exact ⟨fun h => hf (genSymbolB_iff.mpr h), fun i => r00Project_noGenCtor (args i)⟩
  | .app (.colour _ _ _) _ => noGenCtor_branchTerm _

/-- **The R00 projection commutes with substitution into R00 payloads** (support; ledger
S0.universe). -/
theorem r00Project_subst {θ ζ : Nat → Term signature} {t : Term signature} (hp : PlainTerm t)
    (hn : NoGenCtor t) (hζ : ∀ x, t.HasVar x → ζ x = r00Project (θ x)) :
    Term.subst ζ t = r00Project (Term.subst θ t) := by
  induction hp with
  | var x => exact hζ x rfl
  | app f args _ ih =>
      have hf : genSymbolB f = false := by
        cases h : genSymbolB f with
        | false => rfl
        | true => exact absurd (genSymbolB_iff.mp h) hn.1
      show Term.app (.plain f) (fun i => Term.subst ζ (args i)) =
        r00Project (Term.app (.plain f) fun i => Term.subst θ (args i))
      unfold r00Project
      rw [hf]
      exact congrArg (Term.app (.plain f)) (funext fun i =>
        ih i (hn.2 i) fun x hx => hζ x ⟨i, hx⟩)

/-! ## Typed rays, variable by variable -/

theorem hasVar_siteRay {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat}
    (h : t.HasVar x) : (LocalisedStellar.siteRay b ℓ t).HasVar x :=
  ⟨⟨0, LocalisedStellar.arity_site ℓ⟩, h⟩

/-- **The typing of a ray depends on the sort context at its variables only** (support; ledger
S0.universe). -/
theorem RayTyped.congr_ctx {L : Location S} {Γ Γ' : SortCtx S} {r : Term signature}
    (h : RayTyped S L Γ r) (hΓ : ∀ x, r.HasVar x → Γ' x = Γ x) : RayTyped S L Γ' r := by
  have hR : ∀ {t : Term signature}, (∀ x, t.HasVar x → Γ' x = Γ x) → R00Payload S Γ t →
      R00Payload S Γ' t := fun hv ⟨hp, hn, hg⟩ => ⟨hp, fun x hx => (hv x hx).trans (hn x hx), hg⟩
  rcases h with ⟨b, ℓ, t, rfl, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · refine .inl ⟨b, ℓ, t, rfl, hℓ, .inl ⟨τ, hτ, InTWith.congr_vars ht fun x s hx hs => ?_⟩⟩
    exact ⟨(hΓ x (hasVar_siteRay hx)).trans hs.1, hs.2⟩
  · exact .inl ⟨b, ℓ, t, rfl, hℓ, .inr ⟨hτ, hR (fun x hx => hΓ x (hasVar_siteRay hx)) ht⟩⟩
  · exact .inr (hR hΓ hpad)

/-- **A sorted variable of a typed ray has an inhabited sort** (support; ledger S0.universe): Z2 at
a case-typed site; an R00 position has no sorted variable. -/
theorem sortInhabited_of_rayTyped {L : Location S} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S L Γ r) {x : Nat} (hx : r.HasVar x) {s : CaseSort S.Base}
    (hs : Γ x = some s) : SortInhabited S s := by
  rcases h with ⟨b, ℓ, t, he, -, ⟨τ, -, ht⟩ | ⟨-, ht⟩⟩ | hpad
  · rw [he] at hx
    obtain ⟨_, hx'⟩ := hx
    obtain ⟨s', hs', hinh⟩ := InTWith.exists_of_hasVar ht hx'
    rw [hs] at hs'
    cases hs'
    exact hinh
  · rw [he] at hx
    obtain ⟨_, hx'⟩ := hx
    rw [ht.2.1 x hx'] at hs
    cases hs
  · rw [hpad.2.1 x hx] at hs
    cases hs

/-- **The variables of a star** (support; ledger S0.universe). -/
def starVars (s : RawStar signature) : List Nat :=
  (List.finRange s.1).flatMap fun i => (s.2 i).varList

theorem mem_starVars {s : RawStar signature} {x : Nat} :
    x ∈ starVars s ↔ ∃ i, (s.2 i).HasVar x := by
  unfold starVars
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    exact ⟨i, Term.hasVar_of_mem_varList hi⟩
  · rintro ⟨i, hi⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, Term.mem_varList hi⟩

/-- **A sort context cut down to the variables of a star** (support; ledger S0.universe): `none`
elsewhere. -/
def restrictCtx (Γ : SortCtx S) (s : RawStar signature) : SortCtx S :=
  fun x => if x ∈ starVars s then Γ x else none

theorem RayTyped.restrictCtx {L : Location S} {Γ : SortCtx S} {s : RawStar signature}
    (h : ∀ i, RayTyped S L Γ (s.2 i)) (i : Fin s.1) :
    RayTyped S L (CaseTyped.restrictCtx Γ s) (s.2 i) :=
  (h i).congr_ctx fun _ hx => ite_eq_left (mem_starVars.mpr ⟨i, hx⟩)

/-- **In the context of a typed star cut down to its variables, every sort is inhabited** (support;
ledger S0.universe), by Z2. -/
theorem sortInhabited_of_restrictCtx {L : Location S} {Γ : SortCtx S} {s : RawStar signature}
    (h : ∀ i, RayTyped S L Γ (s.2 i)) {x : Nat} {τ : CaseSort S.Base}
    (hx : restrictCtx Γ s x = some τ) : SortInhabited S τ := by
  unfold restrictCtx at hx
  split at hx
  · rename_i hmem
    obtain ⟨i, hi⟩ := mem_starVars.mp hmem
    exact sortInhabited_of_rayTyped (h i) hi hx
  · cases hx

/-! ## The sorted grounding of a substitution -/

namespace SortOracle

variable (O : SortOracle S)

/-- **The sorted grounding of `ξ` under `Γ`** (support; ledger S0.pres): a variable of sort `s`
goes to the projection at `s` of its image, an R00 variable to the R00 projection of its image. -/
def sortedGrounding (Γ : SortCtx S) (ξ : Nat → Term signature) : Nat → Term signature :=
  fun x => match Γ x with
    | some s => O.project O.dflt (ξ x) (.sort s)
    | none => r00Project (ξ x)

theorem subst_sortedGrounding_of_inT {Γ : SortCtx S} {ξ : Nat → Term signature}
    {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    Term.subst (O.sortedGrounding Γ ξ) t = O.project O.dflt (Term.subst ξ t) (.sort τ) :=
  O.project_subst O.dflt (fun x s hx => by simp only [sortedGrounding, hx]) ht

theorem subst_sortedGrounding_of_r00 {Γ : SortCtx S} {ξ : Nat → Term signature}
    {t : Term signature} (ht : R00Payload S Γ t) :
    Term.subst (O.sortedGrounding Γ ξ) t = r00Project (Term.subst ξ t) :=
  r00Project_subst ht.1 ht.2.2 fun x hx => by simp only [sortedGrounding, ht.2.1 x hx]

/-- **The sorted grounding is a closed sorted substitution** (support; ledger S0.pres), when every
sort of the context is inhabited. -/
theorem closedSorted_sortedGrounding {Γ : SortCtx S}
    (hΓ : ∀ x s, Γ x = some s → SortInhabited S s) (ξ : Nat → Term signature) :
    ClosedSorted S Γ (O.sortedGrounding Γ ξ) := fun x s hx => by
  have h := O.project_value (ξ x) (.sort s) (O.isSome_value_iff.mpr (hΓ x s hx))
  simp only [sortedGrounding, hx]
  exact h

/-- **The sorted grounding gives each R00 variable a closed R00 payload** (support; ledger
S0.universe). -/
theorem r00_sortedGrounding {Γ : SortCtx S} (ξ : Nat → Term signature) {x : Nat}
    (hx : Γ x = none) :
    Term.Ground (O.sortedGrounding Γ ξ x) ∧ R00Payload S Γ (O.sortedGrounding Γ ξ x) := by
  simp only [sortedGrounding, hx]
  exact ⟨r00Project_ground _, r00Project_plain _,
    fun y hy => absurd hy (Term.ground_iff_forall_not_hasVar.mp (r00Project_ground _) y),
    r00Project_noGenCtor _⟩

/-- **Linked payloads stay equal under the sorted grounding** (support; ledger S0.duality): two
typed site rays at one site carry payloads of one sort, or two R00 payloads, and the projection at
that sort, or the R00 projection, keeps their equality. -/
theorem sortedGrounding_link {L : Location S} {Γ₁ Γ₂ : SortCtx S} {ξ₁ ξ₂ : Nat → Term signature}
    {b b' : Bool} {ℓ : StableSite} {t u : Term signature}
    (h₁ : RayTyped S L Γ₁ (LocalisedStellar.siteRay b ℓ t))
    (h₂ : RayTyped S L Γ₂ (LocalisedStellar.siteRay b' ℓ u))
    (he : Term.subst ξ₁ t = Term.subst ξ₂ u) :
    Term.subst (O.sortedGrounding Γ₁ ξ₁) t = Term.subst (O.sortedGrounding Γ₂ ξ₂) u := by
  rcases payload_of_rayTyped h₁ with ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩ <;>
    rcases payload_of_rayTyped h₂ with ⟨τ', hτ', hu⟩ | ⟨hτ', hu⟩
  · rw [hτ] at hτ'
    cases hτ'
    rw [O.subst_sortedGrounding_of_inT ht, O.subst_sortedGrounding_of_inT hu, he]
  · rw [hτ] at hτ'
    cases hτ'
  · rw [hτ] at hτ'
    cases hτ'
  · rw [O.subst_sortedGrounding_of_r00 ht, O.subst_sortedGrounding_of_r00 hu, he]

/-! ## VH's first fact of step 4: closure under principal solutions -/

/-- **Under a principal solution, a term fitting its shape is a term of it** (support; ledger
S0.sorts): if the projection with variable defaults is an instance of the term itself, the term is
a term of the shape, each variable at an inhabited sort. -/
theorem project_pattern {μ : Nat → Term signature} (t : Term signature) :
    ∀ sh : SortShape S.Base, O.inhabitedB sh = true → fitsShape sh t = true →
      O.project (fun _ => .var 0) t sh = Term.subst μ t →
        SortShape.Pattern S (fun _ s => SortInhabited S s) sh t := by
  induction t with
  | var z =>
      intro sh h hfit _
      cases sh with
      | sort τ => exact InTWith.var (O.isSome_value_iff.mp h)
      | dot _ _ => cases hfit
      | leaf => cases hfit
  | app hd args ih =>
      intro sh h hfit hμ
      change O.build _ hd sh (argAt hd args) _ = Term.app hd fun i => Term.subst μ (args i) at hμ
      cases sh with
      | leaf =>
          have h2 : plainHeadSymbol? hd = some 2 := beq_iff_eq.mp hfit
          obtain rfl := plainHeadSymbol?_eq_some.mp h2
          show Term.app (.plain 2) args = Term.app (.plain 2) Fin.elim0
          exact congrArg (Term.app (.plain 2)) (funext fun i => i.elim0)
      | dot sa sb =>
          have hab : O.inhabitedB sa = true ∧ O.inhabitedB sb = true := Bool.and_eq_true_iff.mp h
          simp only [fitsShape, Bool.and_eq_true, beq_iff_eq] at hfit
          obtain ⟨⟨h1, hf0⟩, hf1⟩ := hfit
          obtain rfl := plainHeadSymbol?_eq_some.mp h1
          have p0 : 0 < (Head.plain 1 : Head signature).arity := by decide
          have p1 : 1 < (Head.plain 1 : Head signature).arity := by decide
          rw [dite_eq_left p0] at hf0
          rw [dite_eq_left p1] at hf1
          simp only [build, plainHeadSymbol?, ↓reduceIte] at hμ
          rw [dite_eq_left p0, dite_eq_left p1] at hμ
          injection hμ with _ hargs
          have e0 := congrFun hargs ⟨0, p0⟩
          have e1 := congrFun hargs ⟨1, p1⟩
          refine ⟨args ⟨0, p0⟩, args ⟨1, p1⟩, ?_, ih _ sa hab.1 hf0 ?_, ih _ sb hab.2 hf1 ?_⟩
          · exact congrArg (Term.app (.plain 1)) (funext fun i =>
              match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => rfl)
          · exact e0
          · exact e1
      | sort τ =>
          cases τ with
          | one =>
              simp only [build] at hμ
              split at hμ
              · rename_i hc
                obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                have p0 : 0 < (Head.plain GenCtor.unit.symbol : Head signature).arity :=
                  lt_arity_of_six_le (GenCtor.six_le_symbol .unit)
                have hl := hc.2
                simp only [argAt, dite_eq_left p0] at hl
                cases ha : args ⟨0, p0⟩ with
                | var _ => rw [ha] at hl; cases hl
                | app h' args' =>
                    rw [ha] at hl
                    obtain rfl := plainHeadSymbol?_eq_some.mp (beq_iff_eq.mp hl)
                    have hl' : args ⟨0, p0⟩ = branchTerm .left := by
                      rw [ha]
                      exact congrArg (Term.app (.plain 2)) (funext fun i => i.elim0)
                    have ht : Term.app (.plain GenCtor.unit.symbol) args = unitTerm :=
                      congrArg (Term.app (.plain GenCtor.unit.symbol)) (funext fun i =>
                        match i with
                        | ⟨0, _⟩ => hl')
                    rw [ht]
                    exact InTWith.unit
              · cases hμ
          | sum a b =>
              simp only [build] at hμ
              split at hμ
              · rename_i hc
                obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                have p0 : 0 < (Head.plain GenCtor.inl.symbol : Head signature).arity :=
                  lt_arity_of_six_le (GenCtor.six_le_symbol .inl)
                rw [dite_eq_left p0] at hμ
                injection hμ with _ hargs
                have e0 : O.project (fun _ => .var 0) (args ⟨0, p0⟩) (.sort a) =
                    Term.subst μ (args ⟨0, p0⟩) := congrFun hargs ⟨0, p0⟩
                have ha := ih ⟨0, p0⟩ (.sort a) hc.2 rfl e0
                have ht : Term.app (.plain GenCtor.inl.symbol) args = inlTerm (args ⟨0, p0⟩) :=
                  congrArg _ (funext fun i => match i with | ⟨0, _⟩ => rfl)
                rw [ht]
                exact InTWith.inl ha
              · split at hμ
                · rename_i hc
                  obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                  have p0 : 0 < (Head.plain GenCtor.inr.symbol : Head signature).arity :=
                    lt_arity_of_six_le (GenCtor.six_le_symbol .inr)
                  rw [dite_eq_left p0] at hμ
                  injection hμ with _ hargs
                  have e0 : O.project (fun _ => .var 0) (args ⟨0, p0⟩) (.sort b) =
                      Term.subst μ (args ⟨0, p0⟩) := congrFun hargs ⟨0, p0⟩
                  have hb := ih ⟨0, p0⟩ (.sort b) hc.2 rfl e0
                  have ht : Term.app (.plain GenCtor.inr.symbol) args = inrTerm (args ⟨0, p0⟩) :=
                    congrArg _ (funext fun i => match i with | ⟨0, _⟩ => rfl)
                  rw [ht]
                  exact InTWith.inr hb
                · cases hμ
          | prod a b =>
              simp only [build] at hμ
              split at hμ
              · rename_i hc
                obtain rfl := plainHeadSymbol?_eq_some.mp hc.1
                have p0 : 0 < (Head.plain GenCtor.pair.symbol : Head signature).arity :=
                  lt_arity_of_six_le (GenCtor.six_le_symbol .pair)
                have hf := hc.2
                simp only [argAt, dite_eq_left p0] at hf
                rw [dite_eq_left p0] at hμ
                injection hμ with _ hargs
                have e0 : O.project (fun _ => .var 0) (args ⟨0, p0⟩) (.dot (.sort a) (.sort b)) =
                    Term.subst μ (args ⟨0, p0⟩) := congrFun hargs ⟨0, p0⟩
                obtain ⟨ha, hb⟩ := sortInhabited_prod (O.isSome_value_iff.mp h)
                have hdot : O.inhabitedB (.dot (.sort a) (.sort b)) = true := by
                  show ((O.value a).isSome && (O.value b).isSome) = true
                  rw [O.isSome_value_iff.mpr ha, O.isSome_value_iff.mpr hb]
                  rfl
                obtain ⟨u, v, huv, hu, hv⟩ := ih ⟨0, p0⟩ _ hdot hf e0
                have ht : Term.app (.plain GenCtor.pair.symbol) args =
                    ctorTerm GenCtor.pair.symbol (args ⟨0, p0⟩) :=
                  congrArg _ (funext fun i => match i with | ⟨0, _⟩ => rfl)
                rw [ht, huv]
                exact InTWith.pair hu hv
              · cases hμ
          | base b =>
              simp only [build] at hμ
              split at hμ
              · rename_i f hf
                split at hμ
                · rename_i c hc
                  split at hμ
                  · rename_i hcond
                    obtain ⟨hres, hsym⟩ := O.decode_some hc
                    obtain rfl := plainHeadSymbol?_eq_some.mp hf
                    subst hsym hres
                    have p0 : 0 < (Head.plain (baseSymbol (S.code c)) : Head signature).arity :=
                      lt_arity_of_six_le (six_le_baseSymbol _)
                    have hfit' := hcond.2
                    simp only [argAt, dite_eq_left p0] at hfit'
                    rw [dite_eq_left p0] at hμ
                    injection hμ with _ hargs
                    have e0 := congrFun hargs ⟨0, p0⟩
                    have hcs : O.childShape (.plain (baseSymbol (S.code c)))
                        (.sort (.base (S.result c))) 0 = .ofArgs (S.args c) := by
                      simp only [childShape, plainHeadSymbol?, hc]
                    rw [hcs] at e0
                    obtain ⟨us, hus, hv⟩ := pattern_ofArgs _ (ih ⟨0, p0⟩ _ hcond.1 hfit' e0)
                    have ht : Term.app (.plain (baseSymbol (S.code c))) args =
                        ctorTerm (baseSymbol (S.code c)) (args ⟨0, p0⟩) :=
                      congrArg _ (funext fun i => by
                        obtain rfl := fin_eq_zero_of_six_le (six_le_baseSymbol _) i p0
                        rfl)
                    rw [ht, hus]
                    exact InTWith.base hv
                  · cases hμ
                · cases hμ
              · cases hμ

/-- **VH's first fact of step 4: a principal solution keeps `T_τ`'s shape** (support; ledger
S0.sorts; VH report ll. 52–53). Let `σ` solve a family of equations, each between two terms of one
`T_τ` or between two R00 payloads, all sorted by one context `Γ` with Z2, and let every solution be
an instance of `σ`. Then `σ` sends each variable of an inhabited sort `τ` to a term of `T_τ`'s shape
whose every variable sits at an inhabited sort. One sort per variable of the image, which `T_τ`
under one context also asks, is not claimed. The oracle is constructive data only; no most general
unifier is assumed to exist. -/
theorem inTWith_of_principal (O : SortOracle S) {Γ : SortCtx S} {κ : Type}
    (E : κ → Term signature × Term signature)
    (hE : ∀ e, (∃ τ, InT S Γ τ (E e).1 ∧ InT S Γ τ (E e).2) ∨
      (R00Payload S Γ (E e).1 ∧ R00Payload S Γ (E e).2))
    {σ : Nat → Term signature} (hσ : ∀ e, Term.subst σ (E e).1 = Term.subst σ (E e).2)
    (hprin : ∀ ρ : Nat → Term signature, (∀ e, Term.subst ρ (E e).1 = Term.subst ρ (E e).2) →
      ∃ μ : Nat → Term signature, ∀ x, ρ x = Term.subst μ (σ x))
    {x : Nat} {τ : CaseSort S.Base} (hx : Γ x = some τ) (hτ : SortInhabited S τ) :
    InTWith S (fun _ s => SortInhabited S s) τ (σ x) := by
  let ρ : Nat → Term signature := fun y => match Γ y with
    | some s => O.project (fun _ => .var 0) (σ y) (.sort s)
    | none => σ y
  have k₁ : ∀ y s, Γ y = some s → ρ y = O.project (fun _ => .var 0) (σ y) (.sort s) :=
    fun y s hy => by simp only [ρ, hy]
  have k₂ : ∀ {t : Term signature}, R00Payload S Γ t → Term.subst ρ t = Term.subst σ t :=
    fun ht => Term.subst_congr_hasVar _ _ fun y hy => by simp only [ρ, ht.2.1 y hy]
  have hρ : ∀ e, Term.subst ρ (E e).1 = Term.subst ρ (E e).2 := by
    intro e
    rcases hE e with ⟨_, h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [O.project_subst _ k₁ h₁, O.project_subst _ k₁ h₂, hσ e]
    · rw [k₂ h₁, k₂ h₂, hσ e]
  obtain ⟨μ, hμ⟩ := hprin ρ hρ
  have hx' : O.project (fun _ => .var 0) (σ x) (.sort τ) = Term.subst μ (σ x) := by
    rw [← hμ x, k₁ x τ hx]
  exact O.project_pattern (σ x) (.sort τ) (O.isSome_value_iff.mpr hτ) rfl hx'

end SortOracle

/-! ## Grounding keeps values

A value is fixed by the sort projection at its sort (`SortOracle.project_of_isValue`), so the sorted
grounding of a substitution keeps a value it already sends a term to
(`SortOracle.subst_sortedGrounding_of_isValue`); and a closed sorted substitution sends a term of
`T_τ` to a value of `τ` (`isValue_subst_of_closedSorted`, through `InTWith.subst`). Proved in
`CaseTyped.CopyLaw` and `CaseTyped.JointRelations`, and moved here, beside the projection and the
sorted grounding, in the layering follow-up after D4 (the review of #490). -/

/-- **A value is fixed by the sort projection at its sort** (support; ledger S0.pres). -/
theorem SortOracle.project_of_isValue (O : SortOracle S) (d : CaseSort S.Base → Term signature)
    {τ : CaseSort S.Base} {v : Term signature} (h : IsValue S τ v) :
    O.project d v (.sort τ) = v := by
  have e := O.project_subst d (Γ := fun _ => none) (θ := Term.var) (ζ := Term.var)
    (fun _ _ hx => by cases hx) (isValue_iff_inT_none.mp h)
  rw [Term.subst_var] at e
  exact e.symm

/-- **The sorted grounding of a substitution keeps a value it sends a term to** (support; ledger
S0.pres): for `t ∈ T_τ` under `Γ`, if `ξ t` is a value of `τ`, the sorted grounding sends `t` to
it. -/
theorem SortOracle.subst_sortedGrounding_of_isValue (O : SortOracle S) {Γ : SortCtx S}
    {ξ : Nat → Term signature} {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t)
    (hv : IsValue S τ (Term.subst ξ t)) :
    Term.subst (O.sortedGrounding Γ ξ) t = Term.subst ξ t := by
  rw [O.subst_sortedGrounding_of_inT ht, O.project_of_isValue O.dflt hv]

/-- **A closed sorted substitution sends a term of `T_τ` to a value of `τ`** (support; ledger
S0.pres). -/
theorem isValue_subst_of_closedSorted {Γ : SortCtx S} {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    IsValue S τ (Term.subst σ t) :=
  InTWith.subst ht fun z s' hz => hσ z s' hz.1

/-! ## Diagrams: correctness as a sorted ground solution -/

/-- **Substituting closed-off unscoped images into a scoped copy** (support; ledger S0.psh): every
variable of each image is put in the one scope `r w`. -/
theorem scopedSubst_fromTerm_tagged {ι : Type} (r : ι → ι) (ξ : ι → Nat → Term signature)
    (w : ι) : ∀ t : Term signature,
      ScopedTerm.subst (fun v x => ScopedTerm.fromTerm (r v) (ξ v x)) (ScopedTerm.fromTerm w t) =
        ScopedTerm.fromTerm (r w) (Term.subst (ξ w) t)
  | .var _ => rfl
  | .app h args => congrArg (ScopedTerm.app h)
      (funext fun i => scopedSubst_fromTerm_tagged r ξ w (args i))

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **An edge holds under an assignment of a substitution to each vertex** (support; ledger
S0.psh): the edge's two uncoloured rays, each under its vertex's substitution, are equal. The
unscoped reading of `LinkDiagram.equation`. -/
def EdgeHolds (ξ : Fin δ.graph.vertexCount → Nat → Term signature) (e : Fin δ.graph.edgeCount) :
    Prop :=
  Term.subst (ξ (δ.graph.source e)) (Term.underlying (δ.map.edge e).left.value) =
    Term.subst (ξ (δ.graph.target e)) (Term.underlying (δ.map.edge e).right.value)

/-- **An unscoped solution of a diagram's equations** (support; ledger S0.psh): every edge holds.
-/
def Solves (ξ : Fin δ.graph.vertexCount → Nat → Term signature) : Prop := ∀ e, δ.EdgeHolds ξ e

/-- **A scoped solution reads as an unscoped one** (support; ledger S0.psh), through the injective
coding `ScopeCode.forFin` of the scoped variables. -/
theorem solves_of_correct (h : δ.Correct) : ∃ ξ, δ.Solves ξ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun v x => (θ v x).toSource (ScopeCode.forFin δ.graph.vertexCount), fun e => ?_⟩
  have h := congrArg (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)) (hθ e)
  change ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) =
    ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) at h
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm] at h
  exact h

/-- **An unscoped solution gives a correct diagram** (support; ledger S0.psh): every image goes to
one scope, the first vertex's. No hypothesis: the substitutions need be neither sorted nor ground.
-/
theorem correct_of_solves {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (h : δ.Solves ξ) : δ.Correct := by
  let r : Fin δ.graph.vertexCount → Fin δ.graph.vertexCount :=
    fun v => ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩
  refine ⟨fun v x => ScopedTerm.fromTerm (r v) (ξ v x), fun e => ?_⟩
  show ScopedTerm.subst _ (ScopedTerm.fromTerm _ _) = ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)
  rw [scopedSubst_fromTerm_tagged, scopedSubst_fromTerm_tagged,
    show r (δ.graph.source e) = r (δ.graph.target e) from Fin.ext rfl, h e]

/-- **Correctness is the unscoped reading** (support; ledger S0.psh). -/
theorem correct_iff_solves : δ.Correct ↔ ∃ ξ, δ.Solves ξ :=
  ⟨δ.solves_of_correct, fun ⟨_, h⟩ => δ.correct_of_solves h⟩

/-- **A sorted ground substitution for the star at a vertex** (support; ledger S0.pres): a sort
context `Γ` typing the star at `L`, a closed value of sort `τ` for each variable of sort `τ`
(`ClosedSorted`), and a closed R00 payload for each R00 variable. -/
def SortedGroundAt (L : Location S) (v : Fin δ.graph.vertexCount) (ζ : Nat → Term signature) :
    Prop :=
  ∃ Γ : SortCtx S, (∀ i, RayTyped S L Γ ((δ.starAt v).2 i)) ∧ ClosedSorted S Γ ζ ∧
    ∀ x, Γ x = none → Term.Ground (ζ x) ∧ R00Payload S Γ (ζ x)

/-- **A sorted ground solution of a diagram's equations** (support; ledger S0.psh): a sorted ground
substitution at each vertex, each vertex's variables apart, under which every edge holds. -/
structure SortedGroundSolution (L : Location S)
    (ξ : Fin δ.graph.vertexCount → Nat → Term signature) : Prop where
  /-- Sorted and ground at each vertex. -/
  sorted : ∀ v, δ.SortedGroundAt L v (ξ v)
  /-- Every edge holds. -/
  solves : δ.Solves ξ

/-- **Ground correctness** (support; ledger S0.psh): a sorted ground solution exists. -/
def GroundCorrect (L : Location S) : Prop := ∃ ξ, δ.SortedGroundSolution L ξ

/-- **Every edge links two site rays at one site** (support; ledger S0.duality), with plain
payloads. -/
def SiteEdges : Prop :=
  ∀ e, ∃ (b b' : Bool) (ℓ : StableSite) (t u : Term signature),
    (δ.map.edge e).left.value = LocalisedStellar.siteRay b ℓ t ∧
      (δ.map.edge e).right.value = LocalisedStellar.siteRay b' ℓ u ∧ PlainTerm t ∧ PlainTerm u

/-- **The edge-wise reading** (support; ledger S0.psh): an edge between two site rays holds iff
their payloads, each under its vertex's substitution, are equal; under a sorted ground solution,
iff their ground payloads are. -/
theorem edgeHolds_iff_payloads {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    {e : Fin δ.graph.edgeCount} {b b' : Bool} {ℓ : StableSite} {t u : Term signature}
    (hl : (δ.map.edge e).left.value = LocalisedStellar.siteRay b ℓ t)
    (hr : (δ.map.edge e).right.value = LocalisedStellar.siteRay b' ℓ u) (ht : PlainTerm t)
    (hu : PlainTerm u) :
    δ.EdgeHolds ξ e ↔
      Term.subst (ξ (δ.graph.source e)) t = Term.subst (ξ (δ.graph.target e)) u := by
  unfold EdgeHolds
  rw [hl, hr, LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
    LocalisedStellar.subst_underlying_siteRay _ _ _ hu]
  constructor
  · intro h
    injection h with _ h'
    exact congrFun h' ⟨0, LocalisedStellar.arity_site ℓ⟩
  · intro h
    rw [h]

/-- **A diagram under the typed duality links site rays at one site** (support; ledger
S0.duality). -/
theorem siteEdges_of_dualC {L : Location S} (δ : LinkDiagram X (DualC L)) : δ.SiteEdges :=
  fun e => by
    obtain ⟨b, ℓ, t, u, hx, hy, ht, hu, -⟩ := (δ.map.edge e).link
    exact ⟨b, !b, ℓ, t, u, hx, hy, ht, hu⟩

/-- **A ray of an edge is a ray of its vertex's star** (support; ledger S0.psh). -/
theorem exists_ray_eq {v : Fin δ.graph.vertexCount} {k : Nat} (hk : k = δ.map.vertex v)
    (r : IndexedRay X k) : ∃ i, r.value = (δ.starAt v).2 i := by
  subst hk
  have hs : δ.starAt v = ⟨r.count, r.star⟩ := Option.get_of_eq_some _ r.found
  rw [hs]
  exact ⟨r.index, rfl⟩

/-- **The stars of a diagram of a typed constellation are typed** (support; ledger S0.universe). -/
theorem starTyped_of_typed {L : Location S} (hX : Typed S L X) (v : Fin δ.graph.vertexCount) :
    StarTyped S L (δ.starAt v) :=
  hX _ _ (Option.some_get (δ.map.vertexDefined v)).symm

/-- **F1, (⇒), from an unscoped solution** (support; ledger S0.psh): if the vertex stars are typed
at `L` and the edges link site rays at one site, an unscoped solution gives a sorted ground one,
the sorted grounding of each vertex's substitution under its context cut down to its star. -/
theorem groundCorrect_of_solves (O : SortOracle S) {L : Location S}
    (hX : ∀ v, StarTyped S L (δ.starAt v)) (hE : δ.SiteEdges)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.Solves ξ) :
    δ.GroundCorrect L := by
  obtain ⟨Γ₀, hΓ₀⟩ := exists_fin_family hX
  let Γ : Fin δ.graph.vertexCount → SortCtx S := fun v => restrictCtx (Γ₀ v) (δ.starAt v)
  have hΓ : ∀ v i, RayTyped S L (Γ v) ((δ.starAt v).2 i) := fun v => RayTyped.restrictCtx (hΓ₀ v)
  have hinh : ∀ v x s, Γ v x = some s → SortInhabited S s :=
    fun v _ _ hx => sortInhabited_of_restrictCtx (hΓ₀ v) hx
  refine ⟨fun v => O.sortedGrounding (Γ v) (ξ v), fun v => ⟨Γ v, hΓ v,
    O.closedSorted_sortedGrounding (hinh v) _, fun x hx => O.r00_sortedGrounding _ hx⟩,
    fun e => ?_⟩
  obtain ⟨b, b', ℓ, t, u, hl, hr, ht, hu⟩ := hE e
  obtain ⟨i, hi⟩ := δ.exists_ray_eq (δ.map.preservesSource e) (δ.map.edge e).left
  obtain ⟨j, hj⟩ := δ.exists_ray_eq (δ.map.preservesTarget e) (δ.map.edge e).right
  have h₁ : RayTyped S L (Γ (δ.graph.source e)) (LocalisedStellar.siteRay b ℓ t) := by
    rw [← hl, hi]
    exact hΓ _ i
  have h₂ : RayTyped S L (Γ (δ.graph.target e)) (LocalisedStellar.siteRay b' ℓ u) := by
    rw [← hr, hj]
    exact hΓ _ j
  exact (δ.edgeHolds_iff_payloads hl hr ht hu).mpr
    (O.sortedGrounding_link h₁ h₂ ((δ.edgeHolds_iff_payloads hl hr ht hu).mp (hξ e)))

/-- **F1, (⇒)** (support; ledger S0.psh): a correct diagram with typed vertex stars and edges
between site rays at one site has a sorted ground solution. -/
theorem groundCorrect_of_correct (O : SortOracle S) {L : Location S}
    (hX : ∀ v, StarTyped S L (δ.starAt v)) (hE : δ.SiteEdges) (h : δ.Correct) :
    δ.GroundCorrect L :=
  let ⟨_, hξ⟩ := δ.solves_of_correct h
  δ.groundCorrect_of_solves O hX hE hξ

/-- **F1, (⇐)** (support; ledger S0.psh): a diagram with a sorted ground solution is correct. No
hypothesis. -/
theorem correct_of_groundCorrect {L : Location S} (h : δ.GroundCorrect L) : δ.Correct :=
  let ⟨_, hξ⟩ := h
  δ.correct_of_solves hξ.solves

/-- **F1 for a diagram over any link relation** (support; ledger S0.psh): with typed vertex stars
and edges between site rays at one site, correct iff ground-correct. -/
theorem correct_iff_groundCorrect (O : SortOracle S) {L : Location S}
    (hX : ∀ v, StarTyped S L (δ.starAt v)) (hE : δ.SiteEdges) :
    δ.Correct ↔ δ.GroundCorrect L :=
  ⟨δ.groundCorrect_of_correct O hX hE, δ.correct_of_groundCorrect⟩

/-! ### Maps of diagrams: restriction and extension -/

/-- **The uncoloured ray at an end, under its vertex's substitution** (support; ledger S0.psh). The
ray is `LinkDiagram.endRay`, which moved to `CaseTyped.Diagrams` with `LinkDiagram.rayRef_endPort`.
-/
def endTerm (ξ : Fin δ.graph.vertexCount → Nat → Term signature) (e : Fin δ.graph.edgeCount)
    (b : Bool) : Term signature :=
  Term.subst (ξ (δ.map.endPort e b).vertex) (Term.underlying (δ.endRay e b))

theorem edgeHolds_iff_endTerm {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    {e : Fin δ.graph.edgeCount} : δ.EdgeHolds ξ e ↔ δ.endTerm ξ e false = δ.endTerm ξ e true :=
  Iff.rfl

/-- **Two vertices at one star index carry one star** (support; ledger S0.psh). -/
theorem starAt_eq_of_vertex {δ' : LinkDiagram X R} {v' : Fin δ'.graph.vertexCount}
    {v : Fin δ.graph.vertexCount} (h : δ'.map.vertex v' = δ.map.vertex v) :
    δ'.starAt v' = δ.starAt v :=
  Option.get_of_eq_some _ ((congrArg X h).trans (Option.some_get (δ.map.vertexDefined v)).symm)

/-- **A map of diagrams over one constellation** (support; ledger S0.psh): vertices to vertices
keeping their star indices, and edges to edges, each end of an edge to an end of its image with the
same vertex image and ray position, in one orientation. A subdiagram is the image of an injective
one. -/
structure Hom (δ' δ : LinkDiagram X R) where
  /-- The vertex map. -/
  vertex : Fin δ'.graph.vertexCount → Fin δ.graph.vertexCount
  /-- The edge map. -/
  edge : Fin δ'.graph.edgeCount → Fin δ.graph.edgeCount
  /-- Star indices are kept. -/
  starLabel : ∀ v, δ'.map.vertex v = δ.map.vertex (vertex v)
  /-- Each edge's ends go to its image's ends, in one orientation `c`. -/
  ends : ∀ e, ∃ c : Bool, ∀ b : Bool,
    vertex (δ'.map.endPort e b).vertex = (δ.map.endPort (edge e) (b ^^ c)).vertex ∧
      (δ'.map.endPort e b).position = (δ.map.endPort (edge e) (b ^^ c)).position

variable {δ}

/-- **An edge holds iff its image does** (support; ledger S0.psh), under the substitutions pulled
back along the map. -/
theorem Hom.edgeHolds_iff {δ' : LinkDiagram X R} (h : Hom δ' δ)
    (ξ : Fin δ.graph.vertexCount → Nat → Term signature) (e : Fin δ'.graph.edgeCount) :
    δ'.EdgeHolds (fun v => ξ (h.vertex v)) e ↔ δ.EdgeHolds ξ (h.edge e) := by
  obtain ⟨c, hc⟩ := h.ends e
  have key : ∀ b, δ'.endTerm (fun v => ξ (h.vertex v)) e b = δ.endTerm ξ (h.edge e) (b ^^ c) := by
    intro b
    obtain ⟨hv, hp⟩ := hc b
    have h1 := δ'.rayRef_endPort e b
    rw [h.starLabel, hv, hp, δ.rayRef_endPort] at h1
    unfold endTerm
    rw [Option.some.inj h1.symm]
    dsimp only
    rw [hv]
  rw [edgeHolds_iff_endTerm, edgeHolds_iff_endTerm, key false, key true]
  cases c
  · exact Iff.rfl
  · exact eq_comm

/-- **Restriction of a solution along a map** (support; ledger S0.psh), to a subdiagram in
particular. -/
theorem Solves.comap {δ' : LinkDiagram X R} (h : Hom δ' δ)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.Solves ξ) :
    δ'.Solves fun v => ξ (h.vertex v) :=
  fun e => (h.edgeHolds_iff ξ e).mpr (hξ (h.edge e))

theorem SortedGroundAt.comap {δ' : LinkDiagram X R} (h : Hom δ' δ) {L : Location S}
    {v : Fin δ'.graph.vertexCount} {ζ : Nat → Term signature}
    (hv : δ.SortedGroundAt L (h.vertex v) ζ) : δ'.SortedGroundAt L v ζ := by
  obtain ⟨Γ, hΓ, h1, h2⟩ := hv
  refine ⟨Γ, ?_, h1, h2⟩
  rw [δ.starAt_eq_of_vertex (h.starLabel v)]
  exact hΓ

/-- **Restriction of a sorted ground solution along a map** (support; ledger S0.psh), to a
subdiagram in particular. -/
theorem SortedGroundSolution.comap {δ' : LinkDiagram X R} (h : Hom δ' δ) {L : Location S}
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.SortedGroundSolution L ξ) :
    δ'.SortedGroundSolution L fun v => ξ (h.vertex v) :=
  ⟨fun v => SortedGroundAt.comap h (hξ.sorted (h.vertex v)), hξ.solves.comap h⟩

/-- **Extension of a solution along a map** (support; ledger S0.psh), as along a new vertex: an
assignment that agrees with a solution of `δ'` on its image solves `δ` when every edge outside the
image holds. -/
theorem Solves.extend {δ' : LinkDiagram X R} (h : Hom δ' δ)
    {ξ' : Fin δ'.graph.vertexCount → Nat → Term signature} (hξ' : δ'.Solves ξ')
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hag : ∀ v, ξ (h.vertex v) = ξ' v)
    (hnew : ∀ e, (∃ e₀, h.edge e₀ = e) ∨ δ.EdgeHolds ξ e) : δ.Solves ξ := by
  intro e
  rcases hnew e with ⟨e₀, rfl⟩ | he
  · apply (h.edgeHolds_iff ξ e₀).mp
    rw [show (fun v => ξ (h.vertex v)) = ξ' from funext hag]
    exact hξ' e₀
  · exact he

/-- **Extension of a sorted ground solution along a map** (support; ledger S0.psh): the vertices
outside the image need a sorted ground substitution of their own, the edges outside it must hold.
-/
theorem SortedGroundSolution.extend {δ' : LinkDiagram X R} (h : Hom δ' δ) {L : Location S}
    {ξ' : Fin δ'.graph.vertexCount → Nat → Term signature} (hξ' : δ'.SortedGroundSolution L ξ')
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hag : ∀ v, ξ (h.vertex v) = ξ' v)
    (hvert : ∀ v, (∃ v₀, h.vertex v₀ = v) ∨ δ.SortedGroundAt L v (ξ v))
    (hnew : ∀ e, (∃ e₀, h.edge e₀ = e) ∨ δ.EdgeHolds ξ e) : δ.SortedGroundSolution L ξ := by
  refine ⟨fun v => ?_, hξ'.solves.extend h hag hnew⟩
  rcases hvert v with ⟨v₀, rfl⟩ | hv
  · obtain ⟨Γ, hΓ, h1, h2⟩ := hξ'.sorted v₀
    refine ⟨Γ, ?_, hag v₀ ▸ h1, hag v₀ ▸ h2⟩
    rw [← δ.starAt_eq_of_vertex (h.starLabel v₀)]
    exact hΓ
  · exact hv

end LinkDiagram

/-! ## F1 at the pairs that the pole counts -/

/-- **F1, choice-free** (support; ledger S0.psh): for `M` and `T` typed at `L`, a diagram of
`M ⊎ T` under `D_c` is correct iff it has a sorted ground solution, given a sort oracle
(`SortOracle.gen` and `SortOracle.b4` are choice-free). -/
theorem pairDiagram_correct_iff_groundCorrect_of_oracle (O : SortOracle S) {L : Location S}
    {M T : RawConstellation signature} (hM : Typed S L M) (hT : Typed S L T)
    (δ : PairDiagram L M T) : δ.Correct ↔ δ.GroundCorrect L :=
  δ.correct_iff_groundCorrect O (δ.starTyped_of_typed (typed_pairUnion hM hT))
    (LinkDiagram.siteEdges_of_dualC δ)

/-- **F1, grounding** (support; ledger S0.psh; plan §0, Finding 3): for `M` and `T` typed at `L`, a
diagram of `M ⊎ T` under `D_c` is correct iff it has a sorted ground solution. Through
`SortOracle.classical`, so with `Classical.choice`. -/
theorem pairDiagram_correct_iff_groundCorrect {L : Location S} {M T : RawConstellation signature}
    (hM : Typed S L M) (hT : Typed S L T) (δ : PairDiagram L M T) :
    δ.Correct ↔ δ.GroundCorrect L :=
  pairDiagram_correct_iff_groundCorrect_of_oracle (SortOracle.classical S) hM hT δ

/-- **F1 on `𝒰_c`** (support; ledger S0.psh): for a pair in the universe (B12), so for every diagram
that `P_sh` counts, correct iff ground-correct. With `Classical.choice`, through
`pairDiagram_correct_iff_groundCorrect`. -/
theorem PairUniverse.correct_iff_groundCorrect {L : Location S} {M T : RawConstellation signature}
    (hU : PairUniverse L M T) (δ : PairDiagram L M T) : δ.Correct ↔ δ.GroundCorrect L :=
  pairDiagram_correct_iff_groundCorrect hU.core.member.1 hU.core.test.1 δ

end TranscendentalSyntax.MLL.CaseTyped
