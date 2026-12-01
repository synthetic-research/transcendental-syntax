import Experiments.CaseTyped.RelationalInvariance
import Experiments.CaseTyped.Execution

/-!
# R_c⁺: the executions of site-chain cut unions, and full principal-solution typing

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the general half of `copyLawExecutions`, which
the plan puts before `copyLaw` (issuecomment-7284732686, §3: "`copyLawExecutions` before `copyLaw`,
for every admissible representation of `IsExecution`"): the executions, under ES2022's `D`, of the
cut unions whose links form a chain of sites, as the copy law's three cuts do
(`CaseTyped.CopyLawExecutions`), and the typing of every output star under every principal solution,
the "full principal-solution typing" that the reviews of #479 and #480 keep as an obligation of its
own and that F1 left open.

**What it defines.**
- *Codes of the sorts* (`SortCode`): a term for each sort and its reading back, under which no
  variable reads as a sort; `SortCode.gen` for the generated types (`genSortCode`), without choice.
- *Site chains* (`SiteChain`): the stars of `X` in slots `0, …, n − 1`; between slots `i` and
  `i + 1` one boundary site, where each star of slot `i` has one ray of one sign (its right port,
  `SiteChain.RPort`) and each star of slot `i + 1` one of the other (its left port,
  `SiteChain.LPort`); elsewhere no two rays of opposite signs share a site; every ray a site ray
  with a plain payload, or plain; and facing ports with unifiable payloads.
- *Joining edges* (`SiteChain.Joins`), *agreement slot by slot* (`SiteChain.SameSlots`), *choices*
  of a star per slot (`SiteChain.Choice`), their *chain solutions* (`SiteChain.ChainSolves`), and
  diagram classes *keyed by the first slot* (`SiteChain.KeyedBy`).
- *Sorted site chains* (`SiteChain.Sorted`): a sort per boundary and a context per star, under which
  its ports' payloads have the boundary's sort and its other rays are typed at the output location,
  off the cut sites.
- *The unscoped reading of a scoped substitution* (`unscopedSubst`, with `liftTerm` its inverse on
  variables), through `ScopeCode.forFin`, and the payload of a ray (`rayPayload`).

**What it proves.**
- *Full principal-solution typing* (`SortOracle.principal_typing`): a principal solution of
  equations each between two terms of one `T_τ`, under one sort context `Γ` with Z2, has one sort
  per variable of its image. One context `Γ'` puts the image of every variable of an inhabited sort
  `τ` in `T_τ`, and sends every variable that `Γ` leaves unsorted to a variable that `Γ'` leaves
  unsorted. Hypotheses: the equations so sorted, principality among all substitutions, a sort oracle
  and a code of the sorts; no most general unifier is assumed to exist. Proof: the sort projection
  with the sorts' codes as defaults is a solution (`SortOracle.project_subst`), so an instance of
  the principal one, and the instantiating substitution sends each variable of the image to the code
  of the sort it sits at (`SortOracle.inTWith_defaults`), with the shape from F1's
  `SortOracle.inTWith_of_principal`. No choice.
- *The diagrams of a site chain.* A saturated diagram is one path through the slots, one vertex in
  each (`SiteChain.exists_line`, `SiteChain.eq_line`, `SiteChain.vertex_eq_of_slot`); two saturated
  diagrams are isomorphic iff they carry the same star in each slot
  (`SiteChain.isoRel_of_sameSlots`, `SiteChain.sameSlots_of_isoRel`); a choice with a chain solution
  is the class of a correct saturated diagram (`SiteChain.exists_chainDiagram`), and a correct
  saturated diagram has a chain solution (`SiteChain.exists_chainSolves`). No choice.
- *Principal solutions read unscoped* (`principal_unscoped`): a principal solution of scoped
  equations, read through `ScopeCode.forFin`, is a principal solution of the reified equations.
  Vertex by vertex (`LinkDiagram.solutionAt`, in `CaseTyped.Execution`), it solves the diagram's
  equations (`LinkDiagram.solves_solutionAt`) and every solution factors through it
  (`LinkDiagram.exists_eq_subst_solutionAt`).
- *The free ports of a saturated diagram of a site chain* (`SiteChain.portUsed_iff`,
  `SiteChain.mem_freePorts_iff`): the used ports are the chain's ports. A solution slot by slot
  solves such a diagram (`SiteChain.solves_of_joins`), and a solution equates facing ports
  (`SiteChain.eq_of_solves`).
- *Every output star is typed* (`SiteChain.outputStar_starTyped`), for a sorted site chain, every
  correct saturated diagram and every principal solution of its equations; typing is kept by
  variants (`StarTyped.variant`).
- *Executions* (`SiteChain.exists_execution`, `SiteChain.memberUniverse_of_execution`): when the
  classes are keyed by the first slot, an execution exists under `HMGU`, and every execution, for
  every choice of representatives and of principal solutions that `IsExecution` admits, has finite
  support (`SiteChain.supportBelow_of_execution`) and, for a sorted chain, is typed
  (`SiteChain.typed_of_execution`).
- *Executions whose classes are indexed by choices* (`SiteChain.exists_execution_of_choices`,
  `SiteChain.supportBelow_of_choices`): the same existence and finiteness when the classes are
  indexed by a family of choices, one per valid index, rather than keyed by the first slot, as a
  composite's are (`CaseTyped.Composition`). Moved here from `CaseTyped.Composition` after the
  review of #496, so that nothing imports that module for chain infrastructure.

**In the layering follow-up after D4** (the review of #486). The generated types' inhabitedness,
which the chain executions at `genSignature` ask, was proved here as `genSortInhabited` and in
`CaseTyped.CoPoints` as `sortInhabited_gen`, the same statement; one definition remains,
`sortInhabited_gen`, in `CaseTyped.Sorts`, the owner of `genSignature`, with this module's
choice-free proof, and this module does not import `CaseTyped.CoPoints`. `SortCode` and
`SortOracle.principal_typing` stay here: the review moves them to F1's `CaseTyped.Grounding` only
for a consumer outside this module's import closure, and every module that uses them
(`CaseTyped.CopyLawExecutions`, `CaseTyped.CopyLaw`) imports this one.

**And after the review of #490**, which moves "the generic free-port, scoped solution factorisation
and grounding-preserves-values lemmas to their actual foundational owners": the factorisation of
a diagram's solutions through its principal one (`LinkDiagram.solves_solutionAt`,
`LinkDiagram.exists_eq_subst_solutionAt`) and the free ports of a site chain's diagrams
(`SiteChain.portUsed_iff` and its kin) moved here from `CaseTyped.CopyLaw`, beside
`principal_unscoped` and `SiteChain`; the lemmas they rest on that are about lower notions went
lower: `LinkDiagram.solutionAt` and the output star's ports to `CaseTyped.Execution`, the free ports
of any diagram to `CaseTyped.Diagrams`, with this module's
`LinkDiagram.not_portUsed_of_mem_freePorts`, the half of `LinkDiagram.mem_freePorts` that it
proved.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence` at
934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- B21, composition (plan §1.1): R00's wiring, then ES2022 execution under `D`, classes by diagram
  isomorphism, actualisation by mgu, leftovers frozen (H report ll. 187–189; VH report §1.2; vh
  `wired_cut`, ll. 474–520; rc `wcut`, ll. 496–515).
- The shape of the diagrams: "every saturated diagram is a chain `f_k–K–δ`" (DT report l. 273);
  "A g-star has one linkable ray and a K-star two, so every diagram is a tree with at most one
  f-star" (VH report §1.2 (a), on H's T3, H report ll. 257–289).
- VH's first fact of step 4: "`T_τ` is closed under mgus of `T_τ`-equations" (VH report ll. 52–53;
  VH record 7228702956), which `SortOracle.principal_typing` proves with one sort per variable.

**What is not claimed.** That every cut union is a site chain, or that `D = D_c` on cut unions
(`dEqualsDc`, a target): the executions here are under `D`, and `D_c` is not used. That executions
are unique up to presentation. Anything about cut unions whose diagrams branch, as cuts of arrows
with several outputs do. The typing lemma is for equations between terms of `T_τ`; equations between
R00 payloads, which a cut at an R00 site would bring, are not covered.

**Choices made here.**
- *Slots and ports are given by sites and signs* (`SiteChain`), not as abstract graphs: that is how
  the copy law's cut unions are linked, and it makes `D` decidable on them by sites alone.
- *The classes are keyed by the first slot* (`SiteChain.KeyedBy`): an execution is indexed by the
  stars of `X` in the first slot, each with the path it keys. The copy law's three cuts are so
  keyed. Where they are not, as in a composite, whose one star of `f` may face several stars of
  `g`, the classes are indexed by any family of choices (`SiteChain.exists_execution_of_choices`).
- *The sorts are read back from codes* (`SortCode`), so that `Γ'` is a function without choice.

**Choice.** `Classical.choice` is used by `supportBelow_of_keys` (by cases on whether each key is
taken: a set of naturals with at most one element has no bound without excluded middle), so by
`SiteChain.supportBelow_of_execution` and `SiteChain.supportBelow_of_choices`; and every statement
about an output star or an execution mentions `LocalisedStellar.freezeRay`, which decides by
excluded middle, so `SiteChain.outputStar_starTyped`, `SiteChain.exists_execution`,
`SiteChain.exists_execution_of_choices` (by cases on validity too), `SiteChain.typed_of_execution`
and `SiteChain.memberUniverse_of_execution` use it. `SortOracle.principal_typing`, the site-chain
lemmas up to `SiteChain.exists_chainDiagram`, `principal_unscoped`, and the lemmas moved here from
`CaseTyped.CopyLaw` (the factorisation and the site chain's free ports) use none.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here, given the supplied ids
it rests on (`docs/case-typed-ledger.tsv`): S0.sorts and S0.pres for the typing lemma, S0.psh and
S0.exec for the site chains and executions, S0.universe for typing, L.hMGU for existence. Supplied
here: nothing. Generated here: nothing; `copyLawExecutions_holds` (G1.D4) is in
`CaseTyped.CopyLawExecutions`.

**Imports.** `CaseTyped.RelationalInvariance`, for the substitution lemmas on terms
(`plainTerm_subst`, `noGenCtor_subst`, `exists_hasVar_of_hasVar_subst`,
`subst_eq_of_underlying_siteRay`, `rayRef_eq_rayAt`, `starRayAt_val`), and through it F1's
`CaseTyped.Grounding` (`SortOracle`, `SortOracle.project`, `SortOracle.inTWith_of_principal`,
`InTWith.subst`, `LinkDiagram.Solves`, `LinkDiagram.solves_of_correct`,
`LinkDiagram.edgeHolds_iff_endTerm`); `CaseTyped.Execution`, for `IsExecution`, `HMGU`, the output
stars and `LinkDiagram.solutionAt`, with `ScopedEquation.PrincipalFamilySolution` and
`FinitePrincipalMGUExistence` in its import closure; through both `CaseTyped.Diagrams`'
`LinkDiagram.mem_freePorts`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Principal solutions keep one sort per variable -/

/-- **A code of the sorts by terms, with its decoding** (support; ledger S0.sorts): a term `code s`
for each sort, read back by `decode`, which reads no variable as a sort. It lets the sort
projection tell two sorts apart, which "one sort per variable of the image" needs (the closure
lemma `SortOracle.inTWith_of_principal` leaves it out for that reason). -/
structure SortCode (S : SortSignature) where
  /-- The term of a sort. -/
  code : CaseSort S.Base → Term signature
  /-- Its reading. -/
  decode : Term signature → Option (CaseSort S.Base)
  /-- Every code reads back as its sort. -/
  decode_code : ∀ s, decode (code s) = some s
  /-- No variable reads as a sort. -/
  decode_var : ∀ w, decode (.var w) = none

/-- **The code of a generated type** (support; ledger S0.sorts): `l` for `1`, and `h_8(a·b)`,
`h_10(a·b)` for `a + b`, `a × b`. -/
def genSortCode : CaseSort genSignature.Base → Term signature
  | .one => branchTerm .left
  | .sum a b => ctorTerm 8 (dot (genSortCode a) (genSortCode b))
  | .prod a b => ctorTerm 10 (dot (genSortCode a) (genSortCode b))
  | .base b => nomatch b

mutual

/-- **The reading of a generated type's code** (support; ledger S0.sorts). -/
def genSortDecode : Term signature → Option (CaseSort genSignature.Base)
  | .app (.plain 2) _ => some .one
  | .app (.plain 8) args => (genSortPairDecode (args ⟨0, by decide⟩)).map fun p => .sum p.1 p.2
  | .app (.plain 10) args => (genSortPairDecode (args ⟨0, by decide⟩)).map fun p => .prod p.1 p.2
  | _ => none

/-- **The reading of the code of two generated types** `a·b` (support; ledger S0.sorts). -/
def genSortPairDecode :
    Term signature → Option (CaseSort genSignature.Base × CaseSort genSignature.Base)
  | .app (.plain 1) args =>
      (genSortDecode (args ⟨0, by decide⟩)).bind fun a =>
        (genSortDecode (args ⟨1, by decide⟩)).map fun b => (a, b)
  | _ => none

end

theorem genSortDecode_code : ∀ s, genSortDecode (genSortCode s) = some s
  | .one => rfl
  | .sum a b => by
      have key : genSortDecode (genSortCode (.sum a b)) =
          ((genSortDecode (genSortCode a)).bind fun a' =>
            (genSortDecode (genSortCode b)).map fun b' => (a', b')).map
              fun p => CaseSort.sum p.1 p.2 := rfl
      rw [key, genSortDecode_code a, genSortDecode_code b]
      rfl
  | .prod a b => by
      have key : genSortDecode (genSortCode (.prod a b)) =
          ((genSortDecode (genSortCode a)).bind fun a' =>
            (genSortDecode (genSortCode b)).map fun b' => (a', b')).map
              fun p => CaseSort.prod p.1 p.2 := rfl
      rw [key, genSortDecode_code a, genSortDecode_code b]
      rfl
  | .base b => nomatch b

/-- **The code of the generated types** (support; ledger S0.sorts), without choice. -/
def SortCode.gen : SortCode genSignature where
  code := genSortCode
  decode := genSortDecode
  decode_code := genSortDecode_code
  decode_var _ := rfl

namespace SortOracle

variable (O : SortOracle S)

/-- **Under a principal solution, the projection with coded defaults reads each variable's sort**
(support; ledger S0.sorts): if a term of `T_τ`'s shape, its variables at inhabited sorts, projects
at `τ` with the defaults `d` onto its own image under `μ`, then `μ` sends each of its variables to
the default `d s` of the sort `s` at which it sits. -/
theorem inTWith_defaults (d : CaseSort S.Base → Term signature) {μ : Nat → Term signature} :
    ∀ {τ : CaseSort S.Base} {t : Term signature},
      InTWith S (fun _ s => SortInhabited S s) τ t → O.project d t (.sort τ) = Term.subst μ t →
        InTWith S (fun z s => SortInhabited S s ∧ μ z = d s) τ t := by
  intro τ t h
  induction h with
  | var hv => exact fun e => .var ⟨hv, e.symm⟩
  | unit => exact fun _ => .unit
  | @inl a b u hu ih =>
      intro e
      have ha : (O.value a).isSome = true :=
        O.isSome_value_iff.mpr (sortInhabited_of_inTWith (fun _ _ h => h) hu)
      rw [O.project_inl d ha] at e
      exact .inl (ih (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).2)
  | @inr a b u hu ih =>
      intro e
      have hb : (O.value b).isSome = true :=
        O.isSome_value_iff.mpr (sortInhabited_of_inTWith (fun _ _ h => h) hu)
      rw [O.project_inr d hb] at e
      exact .inr (ih (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2)
  | @pair a b u v _ _ ih₁ ih₂ =>
      intro e
      rw [O.project_pair, subst_pairTerm] at e
      obtain ⟨-, e'⟩ := ctorTerm_inj (GenCtor.six_le_symbol .pair) e
      obtain ⟨e₁, e₂⟩ := dot_inj e'
      exact .pair (ih₁ e₁) (ih₂ e₂)
  | @base c us hus ih =>
      intro e
      have hc : O.inhabitedB (SortShape.ofArgs (S.args c)) = true :=
        O.inhabitedB_ofArgs _ fun i => sortInhabited_of_inTWith (fun _ _ h => h) (hus i)
      rw [O.project_base d c hc, subst_baseTerm] at e
      obtain ⟨-, e'⟩ := ctorTerm_inj (six_le_baseSymbol _) e
      have e'' := argsTerm_injective _ e'
      exact .base fun i => ih i (congrFun e'' i)

/-- **Full principal-solution typing** (support; ledger S0.sorts; VH report ll. 52–53, the first
fact of step 4, completed). Let a family of equations, each between two terms of one `T_τ` under
one sort context `Γ` (with Z2, built into `InT`), have the solution `σ`, of which every solution is
an instance. Then one sort context `Γ'` types the whole image: `σ` sends each variable of an
inhabited sort `τ` into `T_τ` under `Γ'`, and each variable that `Γ` leaves unsorted, which occurs
in no equation, to a variable that `Γ'` leaves unsorted. So the image has one sort per variable.

The hypotheses: the equations sorted by one context (`hE`); `σ` a solution (`hσ`) that is principal
among all substitutions (`hprin`); a sort oracle and a code of the sorts, constructive data. No
most general unifier is assumed to exist. The proof projects `σ` with the sorts' codes as defaults:
the projection is a solution (`project_subst`), so an instance of `σ` under some `μ`, and `μ` sends
each variable of the image to the code of the sort it sits at (`inTWith_defaults`), so two sorts of
one variable would have equal codes. -/
theorem principal_typing (O : SortOracle S) (C : SortCode S) {Γ : SortCtx S} {κ : Type}
    (E : κ → Term signature × Term signature)
    (hE : ∀ e, ∃ τ, InT S Γ τ (E e).1 ∧ InT S Γ τ (E e).2)
    {σ : Nat → Term signature} (hσ : ∀ e, Term.subst σ (E e).1 = Term.subst σ (E e).2)
    (hprin : ∀ ρ : Nat → Term signature, (∀ e, Term.subst ρ (E e).1 = Term.subst ρ (E e).2) →
      ∃ μ : Nat → Term signature, ∀ x, ρ x = Term.subst μ (σ x)) :
    ∃ Γ' : SortCtx S, (∀ x τ, Γ x = some τ → SortInhabited S τ → InT S Γ' τ (σ x)) ∧
      ∀ x, Γ x = none → ∃ w, σ x = .var w ∧ Γ' w = none := by
  let ρ : Nat → Term signature := fun y => match Γ y with
    | some s => O.project C.code (σ y) (.sort s)
    | none => σ y
  have k₁ : ∀ y s, Γ y = some s → ρ y = O.project C.code (σ y) (.sort s) :=
    fun y s hy => by simp only [ρ, hy]
  have k₂ : ∀ y, Γ y = none → ρ y = σ y := fun y hy => by simp only [ρ, hy]
  have hρ : ∀ e, Term.subst ρ (E e).1 = Term.subst ρ (E e).2 := by
    intro e
    obtain ⟨τ, h₁, h₂⟩ := hE e
    rw [O.project_subst _ k₁ h₁, O.project_subst _ k₁ h₂, hσ e]
  obtain ⟨μ, hμ⟩ := hprin ρ hρ
  refine ⟨fun z => C.decode (μ z), fun x τ hx hτ => ?_, fun x hx => ?_⟩
  · have hshape := O.inTWith_of_principal E (fun e => .inl (hE e)) hσ hprin hx hτ
    have hcodes := O.inTWith_defaults C.code hshape (by rw [← hμ x, k₁ x τ hx])
    exact InTWith.mono (fun z s h => ⟨by show C.decode (μ z) = some s; rw [h.2, C.decode_code],
      h.1⟩) hcodes
  · have hnot : ∀ (e : κ) (b : Bool), ¬ (cond b (E e).1 (E e).2).HasVar x := by
      intro e b hv
      obtain ⟨τ, h₁, h₂⟩ := hE e
      have h : InT S Γ τ (cond b (E e).1 (E e).2) := by cases b <;> assumption
      obtain ⟨s, hs, -⟩ := InTWith.exists_of_hasVar h hv
      rw [hx] at hs
      cases hs
    let η : Nat → Term signature := fun y => if y = x then .var x else σ y
    have hη : ∀ e, Term.subst η (E e).1 = Term.subst η (E e).2 := by
      intro e
      have k : ∀ b : Bool, Term.subst η (cond b (E e).1 (E e).2) =
          Term.subst σ (cond b (E e).1 (E e).2) := fun b =>
        Term.subst_congr_hasVar _ _ fun y hy => by
          have hyx : y ≠ x := fun h => hnot e b (h ▸ hy)
          simp only [η, hyx, ite_false]
      exact (k true).trans ((hσ e).trans (k false).symm)
    obtain ⟨ν, hν⟩ := hprin η hη
    have hvx : (Term.var x : Term signature) = Term.subst ν (σ x) := by
      rw [← hν x]
      simp only [η, ite_true]
    cases hσx : σ x with
    | var w =>
        refine ⟨w, rfl, ?_⟩
        have hw : μ w = .var w := by
          have h := hμ x
          rw [k₂ x hx, hσx] at h
          exact h.symm
        show C.decode (μ w) = none
        rw [hw, C.decode_var]
    | app h args =>
        rw [hσx] at hvx
        cases hvx

end SortOracle

/-! ## Typed rays under substitutions and renamings -/

/-- **An R00 payload stays one under a substitution of unsorted variables** (support; ledger
S0.universe). -/
theorem R00Payload.subst_vars {Γ Γ' : SortCtx S} {t : Term signature} (h : R00Payload S Γ t)
    {θ : Nat → Term signature}
    (hn : ∀ y, t.HasVar y → Γ y = none → ∃ w, θ y = .var w ∧ Γ' w = none) :
    R00Payload S Γ' (Term.subst θ t) := by
  obtain ⟨hp, hv, hg⟩ := h
  refine ⟨plainTerm_subst hp fun x hx => ?_, fun x hx => ?_, noGenCtor_subst hg fun x hx => ?_⟩
  · obtain ⟨w, hw, -⟩ := hn x hx (hv x hx)
    rw [hw]
    exact .var w
  · obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
    obtain ⟨w, hw, hw'⟩ := hn y hy (hv y hy)
    rw [hw] at hxy
    cases hxy
    exact hw'
  · obtain ⟨w, hw, -⟩ := hn x hx (hv x hx)
    rw [hw]
    trivial

/-- **A typed ray stays typed under a substitution** (support; ledger S0.universe) that sends each
of its sorted variables into the terms of its sort under the new context, and each unsorted one to
a variable that the new context leaves unsorted. -/
theorem RayTyped.subst {L : Location S} {Γ Γ' : SortCtx S} {r : Term signature}
    (h : RayTyped S L Γ r) {θ : Nat → Term signature}
    (hs : ∀ y s, r.HasVar y → Γ y = some s → InT S Γ' s (θ y))
    (hn : ∀ y, r.HasVar y → Γ y = none → ∃ w, θ y = .var w ∧ Γ' w = none) :
    RayTyped S L Γ' (Term.subst θ r) := by
  rcases h with ⟨b, ℓ, t, rfl, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · rw [LocalisedStellar.subst_siteRay]
    refine .inl ⟨b, ℓ, _, rfl, hℓ, .inl ⟨τ, hτ, ?_⟩⟩
    have ht' : InTWith S (fun x s => Z2Var S Γ x s ∧ t.HasVar x) τ t :=
      InTWith.congr_vars ht fun x s hx hs => ⟨hs, hx⟩
    exact InTWith.subst ht' fun x s ⟨hxs, hx⟩ => hs x s (hasVar_siteRay hx) hxs.1
  · rw [LocalisedStellar.subst_siteRay]
    exact .inl ⟨b, ℓ, _, rfl, hℓ, .inr ⟨hτ, ht.subst_vars fun y hy => hn y (hasVar_siteRay hy)⟩⟩
  · exact .inr (hpad.subst_vars hn)

/-- **Typing is kept by variants** (support; ledger S0.universe): a reindexing of the rays and a
permutation of the variables, the context renamed with them. -/
theorem StarTyped.variant {L : Location S} {s s' : RawStar signature} (h : StarTyped S L s)
    (hv : s.Variant s') : StarTyped S L s' := by
  obtain ⟨π, ρ, hρ⟩ := hv
  obtain ⟨Γ, hΓ⟩ := h
  refine ⟨fun x => Γ (ρ.backward x), fun j => ?_⟩
  have hj : s'.2 j = Term.rename ρ.forward (s.2 (π.backward j)) := by
    rw [hρ, π.rightInv]
  rw [hj, Term.rename_eq_subst]
  have hr := hΓ (π.backward j)
  refine hr.subst (fun y τ hy hyτ => ?_) (fun y _ hy => ⟨ρ.forward y, rfl, ?_⟩)
  · refine .var ⟨?_, sortInhabited_of_rayTyped hr hy hyτ⟩
    show Γ (ρ.backward (ρ.forward y)) = some τ
    rw [ρ.leftInv]
    exact hyτ
  · show Γ (ρ.backward (ρ.forward y)) = none
    rw [ρ.leftInv]
    exact hy

/-! ## Site chains -/

/-- **A site chain** (support; ledger S0.exec): the stars of `X` sit in slots `0, …, n − 1`, and
`D` links only stars of neighbouring slots, at one site per boundary. Between slots `i` and `i + 1`
the boundary site is `site i`: each star of slot `i` has exactly one ray there, of sign `sgn i`, its
right port, and each star of slot `i + 1` exactly one, of the opposite sign, its left port; no other
star has a ray there. Elsewhere no two rays of opposite signs share a site. Every ray is a site ray
with a plain payload, or plain. Every two ports facing each other have unifiable payloads. The cut
unions of the copy law are such chains (`CaseTyped.CopyLawExecutions`): `f — K — δ` and
`f — K — ε`, and `f — K — δ — K — f` for `(f ⅋ f) ∘ δ`. -/
structure SiteChain (X : RawConstellation signature) where
  /-- The number of slots. -/
  n : Nat
  /-- The slot of each star. -/
  slot : Nat → Nat
  /-- The site of the boundary between slots `i` and `i + 1`. -/
  site : Nat → StableSite
  /-- The sign of the slot-`i` side of that boundary. -/
  sgn : Nat → Bool
  /-- Every star is in a slot. -/
  slot_lt : ∀ k, (X k).isSome → slot k < n
  /-- Every slot holds a star. -/
  nonempty : ∀ i, i < n → ∃ k, (X k).isSome ∧ slot k = i
  /-- Distinct boundaries have distinct sites. -/
  site_inj : ∀ i j, i + 1 < n → j + 1 < n → site i = site j → i = j
  /-- Every ray is a site ray with a plain payload, or plain. -/
  shape : ∀ k p x, X.rayRef k p = some x →
    PlainTerm x ∨ ∃ b ℓ t, x = LocalisedStellar.siteRay b ℓ t ∧ PlainTerm t
  /-- The rays at a boundary site are the two sides' ports. -/
  boundary : ∀ k p b i t, i + 1 < n →
    X.rayRef k p = some (LocalisedStellar.siteRay b (site i) t) →
      (slot k = i ∧ b = sgn i) ∨ (slot k = i + 1 ∧ b = !sgn i)
  /-- Two rays of opposite signs at one site are at a boundary site. -/
  opposite : ∀ k p b ℓ t k' p' t', X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
    X.rayRef k' p' = some (LocalisedStellar.siteRay (!b) ℓ t') → ∃ i, i + 1 < n ∧ ℓ = site i
  /-- A star has at most one ray of a sign at a boundary site. -/
  unique : ∀ k p p' b i t t', i + 1 < n →
    X.rayRef k p = some (LocalisedStellar.siteRay b (site i) t) →
      X.rayRef k p' = some (LocalisedStellar.siteRay b (site i) t') → p = p'
  /-- A star below the last slot has its right port. -/
  right : ∀ k, (X k).isSome → slot k + 1 < n →
    ∃ p t, X.rayRef k p = some (LocalisedStellar.siteRay (sgn (slot k)) (site (slot k)) t)
  /-- A star above the first slot has its left port. -/
  left : ∀ k, (X k).isSome → 0 < slot k →
    ∃ p t, X.rayRef k p =
      some (LocalisedStellar.siteRay (!sgn (slot k - 1)) (site (slot k - 1)) t)
  /-- Facing ports have unifiable payloads. -/
  unify : ∀ k j p q t u, slot j = slot k + 1 → slot j < n →
    X.rayRef k p = some (LocalisedStellar.siteRay (sgn (slot k)) (site (slot k)) t) →
      X.rayRef j q = some (LocalisedStellar.siteRay (!sgn (slot k)) (site (slot k)) u) →
        LocalisedStellar.Unifiable t u

namespace SiteChain

variable {X : RawConstellation signature} (C : SiteChain X)

/-- **The right port of star `k`, at position `p`, with payload `t`** (support; ledger S0.exec). -/
def RPort (k p : Nat) (t : Term signature) : Prop :=
  C.slot k + 1 < C.n ∧
    X.rayRef k p = some (LocalisedStellar.siteRay (C.sgn (C.slot k)) (C.site (C.slot k)) t)

/-- **The left port of star `k`, at position `p`, with payload `t`** (support; ledger S0.exec). -/
def LPort (k p : Nat) (t : Term signature) : Prop :=
  0 < C.slot k ∧
    X.rayRef k p = some (LocalisedStellar.siteRay (!C.sgn (C.slot k - 1)) (C.site (C.slot k - 1)) t)

variable {C}

theorem plain_of_rayRef (C : SiteChain X) {k p : Nat} {b : Bool} {ℓ : StableSite}
    {t : Term signature}
    (h : X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) : PlainTerm t := by
  rcases C.shape k p _ h with hp | ⟨b', ℓ', t', he, ht'⟩
  · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ht'

theorem RPort.unique {k p p' : Nat} {t t' : Term signature} (h : C.RPort k p t)
    (h' : C.RPort k p' t') : p = p' ∧ t = t' := by
  obtain rfl := C.unique k p p' _ _ t t' h.1 h.2 h'.2
  exact ⟨rfl, (LocalisedStellar.siteRay_inj (Option.some.inj (h.2.symm.trans h'.2))).2.2⟩

theorem LPort.unique {k p p' : Nat} {t t' : Term signature} (h : C.LPort k p t)
    (h' : C.LPort k p' t') : p = p' ∧ t = t' := by
  have hlt : C.slot k - 1 + 1 < C.n := by
    have := C.slot_lt k (RawConstellation.isSome_of_rayRef h.2)
    have := h.1
    omega
  obtain rfl := C.unique k p p' _ _ t t' hlt h.2 h'.2
  exact ⟨rfl, (LocalisedStellar.siteRay_inj (Option.some.inj (h.2.symm.trans h'.2))).2.2⟩

/-- **No position is both ports of its star** (support; ledger S0.exec): the two boundary sites of
a slot differ. -/
theorem not_rPort_lPort {k p : Nat} {t u : Term signature} (h : C.RPort k p t)
    (h' : C.LPort k p u) : False := by
  obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj (h.2.symm.trans h'.2))
  have := C.site_inj _ _ h.1 (by have := h.1; omega) hs
  have := h'.1
  omega

/-- **Every link of `X` under `D` joins a right port to the next slot's left port** (support;
ledger S0.exec), in one orientation or the other. -/
theorem link_cases (d : LinkEdge X DualD) :
    (C.slot d.target = C.slot d.source + 1 ∧ (∃ t, C.RPort d.source d.left.index.val t) ∧
        ∃ u, C.LPort d.target d.right.index.val u) ∨
      (C.slot d.source = C.slot d.target + 1 ∧ (∃ t, C.LPort d.source d.left.index.val t) ∧
        ∃ u, C.RPort d.target d.right.index.val u) := by
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  have hd := d.link
  rcases C.shape _ _ _ hl with hp | ⟨b, ℓ, t, hx, ht⟩
  · exact absurd hd (LocalisedStellar.not_dual_plain_left hp)
  rcases C.shape _ _ _ hr with hp | ⟨b', ℓ', u, hy, hu⟩
  · exact absurd hd (LocalisedStellar.not_dual_plain_right hp)
  rw [hx, hy] at hd
  obtain ⟨hb, rfl, -⟩ := (LocalisedStellar.dual_siteRay_iff ht hu).mp hd
  subst hb
  rw [hx] at hl
  rw [hy] at hr
  obtain ⟨i, hi, rfl⟩ := C.opposite _ _ b' ℓ u _ _ t hr hl
  rcases C.boundary _ _ _ i t hi hl with ⟨hs₁, hb₁⟩ | ⟨hs₁, hb₁⟩ <;>
    rcases C.boundary _ _ _ i u hi hr with ⟨hs₂, hb₂⟩ | ⟨hs₂, hb₂⟩
  · exact absurd (hb₁.trans hb₂.symm) (by cases b' <;> decide)
  · refine .inl ⟨by omega, ⟨t, by omega, ?_⟩, ⟨u, by omega, ?_⟩⟩
    · rw [hs₁, ← hb₁]
      exact hl
    · rw [hs₂, show i + 1 - 1 = i by omega, ← hb₂]
      exact hr
  · refine .inr ⟨by omega, ⟨t, by omega, ?_⟩, ⟨u, by omega, ?_⟩⟩
    · rw [hs₁, show i + 1 - 1 = i by omega, ← hb₁]
      exact hl
    · rw [hs₂, ← hb₂]
      exact hr
  · have h := hb₁.trans hb₂.symm
    cases b' <;> simp at h

/-- **A right port is linkable** (support; ledger S0.exec): the next slot holds a star, whose left
port faces it. -/
theorem linkable_rPort (δ : LinkDiagram X DualD) {v : Fin δ.graph.vertexCount} {p : Nat}
    {t : Term signature} (h : C.RPort (δ.map.vertex v) p t) : δ.Linkable ⟨v, p⟩ := by
  obtain ⟨j, hj, hjs⟩ := C.nonempty (C.slot (δ.map.vertex v) + 1) h.1
  obtain ⟨q, u, hq⟩ := C.left j hj (by omega)
  rw [show C.slot j - 1 = C.slot (δ.map.vertex v) by omega] at hq
  have hunif := C.unify _ j p q t u hjs (C.slot_lt j hj) h.2 hq
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef h.2
  obtain ⟨r₂, -, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hq
  have hd : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff (C.plain_of_rayRef h.2)
      (C.plain_of_rayRef hq)).mpr ⟨by simp, rfl, hunif⟩
  exact ⟨true, ⟨_, _, r₁, r₂, hd⟩, rfl, hr₁⟩

/-- **A left port is linkable** (support; ledger S0.exec). -/
theorem linkable_lPort (δ : LinkDiagram X DualD) {v : Fin δ.graph.vertexCount} {p : Nat}
    {u : Term signature} (h : C.LPort (δ.map.vertex v) p u) : δ.Linkable ⟨v, p⟩ := by
  have hlt := C.slot_lt _ (δ.map.vertexDefined v)
  obtain ⟨j, hj, hjs⟩ := C.nonempty (C.slot (δ.map.vertex v) - 1) (by omega)
  obtain ⟨q, t, hq⟩ := C.right j hj (by have := h.1; omega)
  have hp := h.2
  rw [← hjs] at hp
  have hunif := C.unify j _ q p t u (by have := h.1; omega) hlt hq hp
  obtain ⟨r₁, -, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hq
  obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hp
  have hd : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff (C.plain_of_rayRef hq)
      (C.plain_of_rayRef hp)).mpr ⟨by simp, rfl, hunif⟩
  exact ⟨false, ⟨_, _, r₁, r₂, hd⟩, rfl, hr₂⟩

/-- **Edge `e` joins `u`'s right port to `w`'s left port** (support; ledger S0.exec), in one
orientation or the other. -/
def Joins (δ : LinkDiagram X DualD) (e : Fin δ.graph.edgeCount) (u w : Fin δ.graph.vertexCount) :
    Prop :=
  C.slot (δ.map.vertex w) = C.slot (δ.map.vertex u) + 1 ∧
    ∃ (b : Bool) (p q : Nat), δ.map.endPort e b = ⟨u, p⟩ ∧ δ.map.endPort e (!b) = ⟨w, q⟩ ∧
      (∃ t, C.RPort (δ.map.vertex u) p t) ∧ ∃ t, C.LPort (δ.map.vertex w) q t

/-- **Every edge joins a right port to the next slot's left port** (support; ledger S0.exec). -/
theorem exists_joins (δ : LinkDiagram X DualD) (e : Fin δ.graph.edgeCount) :
    ∃ u w, C.Joins δ e u w := by
  have hs := δ.map.preservesSource e
  have ht := δ.map.preservesTarget e
  rcases C.link_cases (δ.map.edge e) with ⟨hsl, ⟨t, hR⟩, ⟨u, hL⟩⟩ | ⟨hsl, ⟨t, hL⟩, ⟨u, hR⟩⟩
  · refine ⟨δ.graph.source e, δ.graph.target e, ?_, false, (δ.map.edge e).left.index.val,
      (δ.map.edge e).right.index.val, rfl, rfl, ⟨t, ?_⟩, ⟨u, ?_⟩⟩
    · rw [← hs, ← ht]
      exact hsl
    · rw [← hs]
      exact hR
    · rw [← ht]
      exact hL
  · refine ⟨δ.graph.target e, δ.graph.source e, ?_, true, (δ.map.edge e).right.index.val,
      (δ.map.edge e).left.index.val, rfl, rfl, ⟨u, ?_⟩, ⟨t, ?_⟩⟩
    · rw [← hs, ← ht]
      exact hsl
    · rw [← ht]
      exact hR
    · rw [← hs]
      exact hL

/-- **One edge at a right port** (support; ledger S0.exec), by ray-injectivity. -/
theorem joins_right_unique {δ : LinkDiagram X DualD} {e e' : Fin δ.graph.edgeCount}
    {u w w' : Fin δ.graph.vertexCount} (h : C.Joins δ e u w) (h' : C.Joins δ e' u w') :
    e = e' ∧ w = w' := by
  obtain ⟨-, b, p, q, h₁, h₂, ⟨t, hR⟩, -⟩ := h
  obtain ⟨-, b', p', q', h₁', h₂', ⟨t', hR'⟩, -⟩ := h'
  obtain ⟨rfl, -⟩ := hR.unique hR'
  obtain ⟨rfl, rfl⟩ := δ.rayInjective e e' b b' (h₁.trans h₁'.symm)
  rw [h₂] at h₂'
  exact ⟨rfl, (RayPort.mk.inj h₂').1⟩

/-- **One edge at a left port** (support; ledger S0.exec), by ray-injectivity. -/
theorem joins_left_unique {δ : LinkDiagram X DualD} {e e' : Fin δ.graph.edgeCount}
    {u u' w : Fin δ.graph.vertexCount} (h : C.Joins δ e u w) (h' : C.Joins δ e' u' w) :
    e = e' ∧ u = u' := by
  obtain ⟨-, b, p, q, h₁, h₂, -, ⟨t, hL⟩⟩ := h
  obtain ⟨-, b', p', q', h₁', h₂', -, ⟨t', hL'⟩⟩ := h'
  obtain ⟨rfl, -⟩ := hL.unique hL'
  have hb := δ.rayInjective e e' (!b) (!b') (h₂.trans h₂'.symm)
  obtain ⟨rfl, hbb⟩ := hb
  have hbb' : b = b' := by cases b <;> cases b' <;> simp_all
  subst hbb'
  rw [h₁] at h₁'
  exact ⟨rfl, (RayPort.mk.inj h₁').1⟩

/-- **A saturated diagram uses the right port of each vertex below the last slot** (support;
ledger S0.exec). -/
theorem exists_joins_right {δ : LinkDiagram X DualD} (hsat : δ.Saturated)
    {u : Fin δ.graph.vertexCount} (hu : C.slot (δ.map.vertex u) + 1 < C.n) :
    ∃ e w, C.Joins δ e u w := by
  obtain ⟨p, t, hp⟩ := C.right _ (δ.map.vertexDefined u) hu
  have hR : C.RPort (δ.map.vertex u) p t := ⟨hu, hp⟩
  obtain ⟨e, b, he⟩ := hsat ⟨u, p⟩ (C.linkable_rPort δ hR)
  obtain ⟨u', w', hJ⟩ := C.exists_joins δ e
  have hJ' := hJ
  obtain ⟨hsl, b', p', q', h₁, h₂, ⟨t₁, hR'⟩, ⟨t₂, hL'⟩⟩ := hJ'
  by_cases hb : b = b'
  · subst hb
    rw [he] at h₁
    obtain ⟨rfl, rfl⟩ := RayPort.mk.inj h₁
    exact ⟨e, w', hJ⟩
  · have hb' : b = !b' := by cases b <;> cases b' <;> simp_all
    rw [hb', h₂] at he
    obtain ⟨rfl, rfl⟩ := RayPort.mk.inj he
    exact (not_rPort_lPort hR hL').elim

/-- **A saturated diagram uses the left port of each vertex above the first slot** (support;
ledger S0.exec). -/
theorem exists_joins_left {δ : LinkDiagram X DualD} (hsat : δ.Saturated)
    {w : Fin δ.graph.vertexCount} (hw : 0 < C.slot (δ.map.vertex w)) :
    ∃ e u, C.Joins δ e u w := by
  obtain ⟨q, t, hq⟩ := C.left _ (δ.map.vertexDefined w) hw
  have hL : C.LPort (δ.map.vertex w) q t := ⟨hw, hq⟩
  obtain ⟨e, b, he⟩ := hsat ⟨w, q⟩ (C.linkable_lPort δ hL)
  obtain ⟨u', w', hJ⟩ := C.exists_joins δ e
  have hJ' := hJ
  obtain ⟨hsl, b', p', q', h₁, h₂, ⟨t₁, hR'⟩, ⟨t₂, hL'⟩⟩ := hJ'
  by_cases hb : b = !b'
  · rw [hb, h₂] at he
    obtain ⟨rfl, rfl⟩ := RayPort.mk.inj he
    exact ⟨e, u', hJ⟩
  · have hb' : b = b' := by cases b <;> cases b' <;> simp_all
    rw [hb', h₁] at he
    obtain ⟨rfl, rfl⟩ := RayPort.mk.inj he
    exact (not_rPort_lPort hR' hL).elim

/-- **A saturated diagram has a vertex in the first slot** (support; ledger S0.exec). -/
theorem exists_slot_zero {δ : LinkDiagram X DualD} (hsat : δ.Saturated) :
    ∃ v, C.slot (δ.map.vertex v) = 0 := by
  have key : ∀ m (v : Fin δ.graph.vertexCount), C.slot (δ.map.vertex v) = m →
      ∃ v', C.slot (δ.map.vertex v') = 0 := by
    intro m
    induction m with
    | zero => exact fun v hv => ⟨v, hv⟩
    | succ m ih =>
        intro v hv
        obtain ⟨e, u, hu, -⟩ := C.exists_joins_left hsat (w := v) (by omega)
        exact ih u (by omega)
  exact key _ ⟨0, δ.connected.1⟩ rfl

/-- **The line of a saturated diagram** (support; ledger S0.exec): one vertex in each slot, each
joined to the next. -/
theorem exists_line {δ : LinkDiagram X DualD} (hsat : δ.Saturated) :
    ∃ line : Nat → Fin δ.graph.vertexCount,
      (∀ i, i < C.n → C.slot (δ.map.vertex (line i)) = i) ∧
        ∀ i, i + 1 < C.n → ∃ e, C.Joins δ e (line i) (line (i + 1)) := by
  obtain ⟨v₀, hv₀⟩ := C.exists_slot_zero hsat
  have key : ∀ m, m < C.n → ∃ line : Nat → Fin δ.graph.vertexCount,
      (∀ i, i ≤ m → C.slot (δ.map.vertex (line i)) = i) ∧
        ∀ i, i < m → ∃ e, C.Joins δ e (line i) (line (i + 1)) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨fun _ => v₀, fun i hi => by rw [show i = 0 by omega]; exact hv₀,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
        intro hm
        obtain ⟨line, h₁, h₂⟩ := ih (by omega)
        obtain ⟨e, w, hJ⟩ :=
          C.exists_joins_right hsat (u := line m) (by rw [h₁ m (Nat.le_refl m)]; exact hm)
        have hw : C.slot (δ.map.vertex w) = m + 1 := by rw [hJ.1, h₁ m (Nat.le_refl m)]
        refine ⟨fun i => if i ≤ m then line i else w, fun i hi => ?_, fun i hi => ?_⟩
        · by_cases him : i ≤ m
          · simp only [him, ite_true]
            exact h₁ i him
          · simp only [him, ite_false]
            rw [hw]
            omega
        · by_cases him : i < m
          · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ite_true]
            exact h₂ i him
          · rw [show i = m by omega]
            refine ⟨e, ?_⟩
            show C.Joins δ e (if m ≤ m then line m else w) (if m + 1 ≤ m then line (m + 1) else w)
            have e₁ : (if m ≤ m then line m else w) = line m := by simp
            have e₂ : (if m + 1 ≤ m then line (m + 1) else w) = w :=
              ite_eq_right_iff.mpr fun h => absurd h (by omega)
            rw [e₁, e₂]
            exact hJ
  have hn : 0 < C.n := by
    have := C.slot_lt _ (δ.map.vertexDefined v₀)
    omega
  obtain ⟨line, h₁, h₂⟩ := key (C.n - 1) (by omega)
  exact ⟨line, fun i hi => h₁ i (by omega), fun i hi => h₂ i (by omega)⟩

/-- **Every vertex of a diagram is on a line of it** (support; ledger S0.exec): a line is closed
under the edges, and the diagram is connected. -/
theorem eq_line {δ : LinkDiagram X DualD} {line : Nat → Fin δ.graph.vertexCount}
    (h₁ : ∀ i, i < C.n → C.slot (δ.map.vertex (line i)) = i)
    (h₂ : ∀ i, i + 1 < C.n → ∃ e, C.Joins δ e (line i) (line (i + 1)))
    (v : Fin δ.graph.vertexCount) : v = line (C.slot (δ.map.vertex v)) := by
  have hn : 0 < C.n := by
    have := C.slot_lt _ (δ.map.vertexDefined v)
    omega
  have step : ∀ (e : Fin δ.graph.edgeCount) (a a' : Fin δ.graph.vertexCount),
      ((a = δ.graph.source e ∧ a' = δ.graph.target e) ∨
        (a = δ.graph.target e ∧ a' = δ.graph.source e)) →
      a = line (C.slot (δ.map.vertex a)) → a' = line (C.slot (δ.map.vertex a')) := by
    intro e a a' hadj ha
    obtain ⟨u, w, hJ⟩ := C.exists_joins δ e
    have hJ' := hJ
    obtain ⟨hsl, b, p, q, hb₁, hb₂, -, -⟩ := hJ'
    have hu : u = (δ.map.endPort e b).vertex := by rw [hb₁]
    have hw : w = (δ.map.endPort e (!b)).vertex := by rw [hb₂]
    have hcases : (a = u ∧ a' = w) ∨ (a = w ∧ a' = u) := by
      cases b <;> rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨hu.symm, hw.symm⟩
      · exact .inr ⟨hw.symm, hu.symm⟩
      · exact .inr ⟨hw.symm, hu.symm⟩
      · exact .inl ⟨hu.symm, hw.symm⟩
    have hwlt := C.slot_lt _ (δ.map.vertexDefined w)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨e', hJ''⟩ := h₂ (C.slot (δ.map.vertex a)) (by omega)
      rw [← ha] at hJ''
      obtain ⟨-, hw'⟩ := joins_right_unique hJ hJ''
      rw [hw', h₁ _ (by omega)]
    · obtain ⟨e', hJ''⟩ := h₂ (C.slot (δ.map.vertex a')) (by omega)
      rw [← hsl, ← ha] at hJ''
      obtain ⟨-, hu'⟩ := joins_left_unique hJ hJ''
      rw [hu', h₁ _ (by omega)]
  have hwalk : ∀ {a b : Fin δ.graph.vertexCount}, FiniteMultigraph.Walk δ.graph a b →
      a = line (C.slot (δ.map.vertex a)) → b = line (C.slot (δ.map.vertex b)) := by
    intro a b hab
    induction hab with
    | refl _ => exact id
    | step e hadj _ ih => exact fun ha => ih (step e _ _ hadj ha)
  have h0 : line 0 = line (C.slot (δ.map.vertex (line 0))) := by rw [h₁ 0 hn]
  exact hwalk (δ.connected.2 (line 0) v) h0

/-- **One vertex per slot** (support; ledger S0.exec): in a saturated diagram, two vertices in one
slot are one. -/
theorem vertex_eq_of_slot {δ : LinkDiagram X DualD} (hsat : δ.Saturated)
    {v w : Fin δ.graph.vertexCount} (h : C.slot (δ.map.vertex v) = C.slot (δ.map.vertex w)) :
    v = w := by
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  calc v = line (C.slot (δ.map.vertex v)) := eq_line h₁ h₂ v
    _ = line (C.slot (δ.map.vertex w)) := by rw [h]
    _ = w := (eq_line h₁ h₂ w).symm

/-- **The vertices of a joining edge** (support; ledger S0.exec): its lower slot is its right-port
end's. -/
theorem min_slot_of_joins {δ : LinkDiagram X DualD} {e : Fin δ.graph.edgeCount}
    {u w : Fin δ.graph.vertexCount} (h : C.Joins δ e u w) :
    min (C.slot (δ.map.vertex (δ.graph.source e))) (C.slot (δ.map.vertex (δ.graph.target e))) =
      C.slot (δ.map.vertex u) := by
  obtain ⟨hsl, b, p, q, h₁, h₂, -, -⟩ := h
  have hv₁ := congrArg RayPort.vertex h₁
  have hv₂ := congrArg RayPort.vertex h₂
  cases b
  · change δ.graph.source e = u at hv₁
    change δ.graph.target e = w at hv₂
    rw [hv₁, hv₂, hsl]
    omega
  · change δ.graph.target e = u at hv₁
    change δ.graph.source e = w at hv₂
    rw [hv₁, hv₂, hsl]
    omega

/-- **The equation of a joining edge is that of its two ports' payloads** (support; ledger
S0.exec), whichever way the edge is oriented. -/
theorem Joins.edgeHolds_iff {δ : LinkDiagram X DualD} {e : Fin δ.graph.edgeCount}
    {u w : Fin δ.graph.vertexCount} (hJ : C.Joins δ e u w) {p q : Nat} {t t' : Term signature}
    (hR : C.RPort (δ.map.vertex u) p t) (hL : C.LPort (δ.map.vertex w) q t')
    (ξ : Fin δ.graph.vertexCount → Nat → Term signature) :
    δ.EdgeHolds ξ e ↔ Term.subst (ξ u) t = Term.subst (ξ w) t' := by
  obtain ⟨hsl, b, p₀, q₀, h₁, h₂, ⟨t₀, hR₀⟩, ⟨t₀', hL₀⟩⟩ := hJ
  obtain ⟨rfl, rfl⟩ := hR₀.unique hR
  obtain ⟨rfl, rfl⟩ := hL₀.unique hL
  have hsw : C.slot (δ.map.vertex w) - 1 = C.slot (δ.map.vertex u) := by omega
  have e₁ : δ.endRay e b = LocalisedStellar.siteRay (C.sgn (C.slot (δ.map.vertex u)))
      (C.site (C.slot (δ.map.vertex u))) t₀ := by
    have h := δ.rayRef_endPort e b
    rw [h₁] at h
    exact Option.some.inj (h.symm.trans hR.2)
  have e₂ : δ.endRay e (!b) = LocalisedStellar.siteRay (!C.sgn (C.slot (δ.map.vertex u)))
      (C.site (C.slot (δ.map.vertex u))) t₀' := by
    have h := δ.rayRef_endPort e (!b)
    rw [h₂] at h
    have h' := hL.2
    rw [hsw] at h'
    exact Option.some.inj (h.symm.trans h')
  have hpt := C.plain_of_rayRef hR.2
  have hpu := C.plain_of_rayRef hL.2
  have key : δ.endTerm ξ e b = δ.endTerm ξ e (!b) ↔ Term.subst (ξ u) t₀ = Term.subst (ξ w) t₀' := by
    unfold LinkDiagram.endTerm
    rw [h₁, h₂, e₁, e₂]
    constructor
    · exact subst_eq_of_underlying_siteRay hpt hpu
    · intro h
      rw [LocalisedStellar.subst_underlying_siteRay _ _ _ hpt,
        LocalisedStellar.subst_underlying_siteRay _ _ _ hpu, h]
  rw [LinkDiagram.edgeHolds_iff_endTerm]
  cases b
  · exact key
  · exact Iff.trans eq_comm key

/-- **The stars of two diagrams agree slot by slot** (support; ledger S0.exec). -/
def SameSlots (δ δ' : LinkDiagram X DualD) : Prop :=
  ∀ v v', C.slot (δ.map.vertex v) = C.slot (δ'.map.vertex v') →
    δ.map.vertex v = δ'.map.vertex v'

/-- **Isomorphic diagrams have the same stars in each slot** (support; ledger S0.exec). -/
theorem sameSlots_of_isoRel {δ δ' : LinkDiagram X DualD} (hsat' : δ'.Saturated)
    (h : δ.IsoRel δ') : C.SameSlots δ δ' := by
  obtain ⟨i⟩ := h
  intro v v' hvv'
  have hl := i.starLabel v
  rw [hl] at hvv' ⊢
  rw [C.vertex_eq_of_slot hsat' hvv']

/-- **Saturated diagrams with the same stars in each slot are isomorphic** (support; ledger
S0.exec): the vertex bijection matches the lines, the edge bijection the edges between them. So a
diagram class of a site chain is its choice of a star in each slot. -/
theorem isoRel_of_sameSlots {δ δ' : LinkDiagram X DualD} (hsat : δ.Saturated)
    (hsat' : δ'.Saturated) (h : C.SameSlots δ δ') : δ.IsoRel δ' := by
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  obtain ⟨line', h₁', h₂'⟩ := C.exists_line hsat'
  have hon := eq_line h₁ h₂
  have hon' := eq_line h₁' h₂'
  have hslt : ∀ v, C.slot (δ.map.vertex v) < C.n := fun v => C.slot_lt _ (δ.map.vertexDefined v)
  have hslt' : ∀ v, C.slot (δ'.map.vertex v) < C.n :=
    fun v => C.slot_lt _ (δ'.map.vertexDefined v)
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin δ'.graph.vertexCount) :=
    { forward := fun v => line' (C.slot (δ.map.vertex v))
      backward := fun v' => line (C.slot (δ'.map.vertex v'))
      leftInv := fun v => by
        show line (C.slot (δ'.map.vertex (line' (C.slot (δ.map.vertex v))))) = v
        rw [h₁' _ (hslt v)]
        exact (hon v).symm
      rightInv := fun v' => by
        show line' (C.slot (δ.map.vertex (line (C.slot (δ'.map.vertex v'))))) = v'
        rw [h₁ _ (hslt' v')]
        exact (hon' v').symm }
  obtain ⟨eline, heline⟩ := exists_fin_family (n := C.n - 1)
    (P := fun i e => C.Joins δ e (line i.val) (line (i.val + 1))) fun i => h₂ i.val (by omega)
  obtain ⟨eline', heline'⟩ := exists_fin_family (n := C.n - 1)
    (P := fun i e => C.Joins δ' e (line' i.val) (line' (i.val + 1))) fun i => h₂' i.val (by omega)
  let low : Fin δ.graph.edgeCount → Nat := fun e =>
    min (C.slot (δ.map.vertex (δ.graph.source e))) (C.slot (δ.map.vertex (δ.graph.target e)))
  let low' : Fin δ'.graph.edgeCount → Nat := fun e =>
    min (C.slot (δ'.map.vertex (δ'.graph.source e))) (C.slot (δ'.map.vertex (δ'.graph.target e)))
  have hlow : ∀ e, low e + 1 < C.n ∧ C.Joins δ e (line (low e)) (line (low e + 1)) := by
    intro e
    obtain ⟨u, w, hJ⟩ := C.exists_joins δ e
    have hm : low e = C.slot (δ.map.vertex u) := C.min_slot_of_joins hJ
    refine ⟨by rw [hm, ← hJ.1]; exact hslt w, ?_⟩
    rw [hm, ← hon u, ← hJ.1, ← hon w]
    exact hJ
  have hlow' : ∀ e, low' e + 1 < C.n ∧ C.Joins δ' e (line' (low' e)) (line' (low' e + 1)) := by
    intro e
    obtain ⟨u, w, hJ⟩ := C.exists_joins δ' e
    have hm : low' e = C.slot (δ'.map.vertex u) := C.min_slot_of_joins hJ
    refine ⟨by rw [hm, ← hJ.1]; exact hslt' w, ?_⟩
    rw [hm, ← hon' u, ← hJ.1, ← hon' w]
    exact hJ
  have hlow_eline : ∀ i : Fin (C.n - 1), low (eline i) = i.val := fun i =>
    (C.min_slot_of_joins (heline i)).trans (h₁ _ (by omega))
  have hlow_eline' : ∀ i : Fin (C.n - 1), low' (eline' i) = i.val := fun i =>
    (C.min_slot_of_joins (heline' i)).trans (h₁' _ (by omega))
  have heq_eline : ∀ e, ∀ i : Fin (C.n - 1), i.val = low e → eline i = e := fun e i hi => by
    have h := heline i
    rw [hi] at h
    exact (joins_right_unique h (hlow e).2).1
  have heq_eline' : ∀ e, ∀ i : Fin (C.n - 1), i.val = low' e → eline' i = e := fun e i hi => by
    have h := heline' i
    rw [hi] at h
    exact (joins_right_unique h (hlow' e).2).1
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin δ'.graph.edgeCount) :=
    { forward := fun e => eline' ⟨low e, by have := (hlow e).1; omega⟩
      backward := fun e' => eline ⟨low' e', by have := (hlow' e').1; omega⟩
      leftInv := fun e => heq_eline e _ (by
        show low' (eline' ⟨low e, _⟩) = low e
        rw [hlow_eline'])
      rightInv := fun e' => heq_eline' e' _ (by
        show low (eline ⟨low' e', _⟩) = low' e'
        rw [hlow_eline]) }
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun e => ?_ }⟩
  · exact h v _ (h₁' _ (hslt v)).symm
  · have hi := (hlow e).1
    obtain ⟨-, b, p, q, hb₁, hb₂, ⟨t, hR⟩, ⟨u, hL⟩⟩ := (hlow e).2
    have hJ' := heline' ⟨low e, by omega⟩
    obtain ⟨-, b', p', q', hb₁', hb₂', ⟨t', hR'⟩, ⟨u', hL'⟩⟩ := hJ'
    have hs₁ : δ'.map.vertex (line' (low e)) = δ.map.vertex (line (low e)) :=
      (h _ _ (by rw [h₁ _ (by omega), h₁' _ (by omega)])).symm
    have hs₂ : δ'.map.vertex (line' (low e + 1)) = δ.map.vertex (line (low e + 1)) :=
      (h _ _ (by rw [h₁ _ hi, h₁' _ hi])).symm
    rw [hs₁] at hR'
    rw [hs₂] at hL'
    obtain ⟨rfl, -⟩ := hR.unique hR'
    obtain ⟨rfl, -⟩ := hL.unique hL'
    have hm₁ : mapRayPort V ⟨line (low e), p⟩ = ⟨line' (low e), p⟩ := by
      show (⟨line' (C.slot (δ.map.vertex (line (low e)))), p⟩ : RayPort δ'.graph) = _
      rw [h₁ _ (by omega)]
    have hm₂ : mapRayPort V ⟨line (low e + 1), q⟩ = ⟨line' (low e + 1), q⟩ := by
      show (⟨line' (C.slot (δ.map.vertex (line (low e + 1)))), q⟩ : RayPort δ'.graph) = _
      rw [h₁ _ hi]
    show SameUndirectedLink (mapRayPort V (δ.map.endPort e false))
      (mapRayPort V (δ.map.endPort e true))
      (δ'.map.endPort (eline' ⟨low e, _⟩) false) (δ'.map.endPort (eline' ⟨low e, _⟩) true)
    cases b <;> cases b' <;> simp only [Bool.not_false, Bool.not_true] at hb₂ hb₂' <;>
      rw [hb₁, hb₂, hb₁', hb₂', hm₁, hm₂]
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩

/-- **A choice of a star in each slot** (support; ledger S0.exec). -/
def Choice (c : Nat → Nat) : Prop := ∀ i, i < C.n → (X (c i)).isSome ∧ C.slot (c i) = i

/-- **A chain solution of a choice** (support; ledger S0.exec): a substitution for each slot, under
which every two facing ports have equal payloads. -/
def ChainSolves (θ : Nat → Nat → Term signature) (c : Nat → Nat) : Prop :=
  ∀ i, i + 1 < C.n → ∀ p t q u, C.RPort (c i) p t → C.LPort (c (i + 1)) q u →
    Term.subst (θ i) t = Term.subst (θ (i + 1)) u

/-- **A correct saturated diagram solves its chain** (support; ledger S0.exec): a solution of its
equations, slot by slot, equates every two facing ports' payloads. -/
theorem exists_chainSolves {δ : LinkDiagram X DualD} (hsat : δ.Saturated) (hc : δ.Correct) :
    ∃ θ : Nat → Nat → Term signature, ∀ v w,
      C.slot (δ.map.vertex w) = C.slot (δ.map.vertex v) + 1 →
        ∀ p t q u, C.RPort (δ.map.vertex v) p t → C.LPort (δ.map.vertex w) q u →
          Term.subst (θ (C.slot (δ.map.vertex v))) t =
            Term.subst (θ (C.slot (δ.map.vertex w))) u := by
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hc
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  have hon := eq_line h₁ h₂
  refine ⟨fun i => ξ (line i), fun v w hvw p t q u hR hL => ?_⟩
  obtain ⟨e, w', hJ⟩ := C.exists_joins_right hsat (u := v)
    (by rw [← hvw]; exact C.slot_lt _ (δ.map.vertexDefined w))
  obtain rfl : w' = w := C.vertex_eq_of_slot hsat (by rw [hJ.1, hvw])
  show Term.subst (ξ (line (C.slot (δ.map.vertex v)))) t =
    Term.subst (ξ (line (C.slot (δ.map.vertex w')))) u
  rw [← hon v, ← hon w']
  exact (hJ.edgeHolds_iff hR hL ξ).mp (hξ e)

/-- **A solvable choice is the class of a correct saturated diagram** (support; ledger S0.exec): the
path through the chosen stars, one edge between each two neighbouring slots. -/
theorem exists_chainDiagram (hn : 0 < C.n) {c : Nat → Nat} (hc : C.Choice c)
    {θ : Nat → Nat → Term signature} (hθ : C.ChainSolves θ c) :
    ∃ δ : LinkDiagram X DualD, δ.CorrectSaturated ∧
      ∀ v, δ.map.vertex v = c (C.slot (δ.map.vertex v)) := by
  have hedge : ∀ i : Fin (C.n - 1), ∃ d : LinkEdge X DualD, d.source = c i.val ∧
      d.target = c (i.val + 1) ∧ (∃ t, C.RPort (c i.val) d.left.index.val t) ∧
        ∃ u, C.LPort (c (i.val + 1)) d.right.index.val u := by
    intro i
    have hi : i.val + 1 < C.n := by omega
    obtain ⟨hk, hks⟩ := hc i.val (by omega)
    obtain ⟨hj, hjs⟩ := hc (i.val + 1) hi
    obtain ⟨p, t, hp⟩ := C.right (c i.val) hk (by omega)
    obtain ⟨q, u, hq⟩ := C.left (c (i.val + 1)) hj (by omega)
    have hsl : C.slot (c (i.val + 1)) - 1 = C.slot (c i.val) := by omega
    rw [hsl] at hq
    have hunif := C.unify (c i.val) (c (i.val + 1)) p q t u (by omega) (by omega) hp hq
    obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hp
    obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hq
    have hd : DualD r₁.value r₂.value := by
      rw [hv₁, hv₂]
      exact (LocalisedStellar.dual_siteRay_iff (C.plain_of_rayRef hp)
        (C.plain_of_rayRef hq)).mpr ⟨by simp, rfl, hunif⟩
    refine ⟨⟨_, _, r₁, r₂, hd⟩, rfl, rfl, ⟨t, by omega, by rw [hr₁]; exact hp⟩,
      ⟨u, by omega, ?_⟩⟩
    rw [hr₂, hsl]
    exact hq
  obtain ⟨D, hD⟩ := exists_fin_family hedge
  let g : FiniteMultigraph :=
    { vertexCount := C.n, edgeCount := C.n - 1,
      source := fun e => ⟨e.val, by omega⟩, target := fun e => ⟨e.val + 1, by omega⟩ }
  let m : LinkHom X DualD g :=
    { vertex := fun v => c v.val
      vertexDefined := fun v => (hc v.val v.isLt).1
      edge := D
      preservesSource := fun e => (hD e).1
      preservesTarget := fun e => (hD e).2.1 }
  have hwalk0 : ∀ (i : Nat) (hi : i < C.n), FiniteMultigraph.Walk g ⟨0, hn⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact .refl _
    | succ i ih =>
        intro hi
        exact (ih (by omega)).trans
          (.step (⟨i, by show i < C.n - 1; omega⟩ : Fin (C.n - 1)) (.inl ⟨rfl, rfl⟩) (.refl _))
  have hslot : ∀ v : Fin C.n, C.slot (c v.val) = v.val := fun v => (hc v.val v.isLt).2
  let δ : LinkDiagram X DualD :=
    { graph := g, map := m,
      connected := ⟨hn, fun u v => (hwalk0 u.val u.isLt).symm.trans (hwalk0 v.val v.isLt)⟩
      rayInjective := fun e f b b' h => by
        have hv := congrArg (fun r => r.vertex.val) h
        have hp := congrArg RayPort.position h
        obtain ⟨-, -, ⟨t, hR⟩, ⟨u, hL⟩⟩ := hD e
        obtain ⟨-, -, ⟨t', hR'⟩, ⟨u', hL'⟩⟩ := hD f
        cases b <;> cases b'
        · exact ⟨Fin.ext hv, rfl⟩
        · change e.val = f.val + 1 at hv
          change (D e).left.index.val = (D f).right.index.val at hp
          rw [hp] at hR
          rw [← hv] at hL'
          exact (not_rPort_lPort hR hL').elim
        · change e.val + 1 = f.val at hv
          change (D e).right.index.val = (D f).left.index.val at hp
          rw [hp, hv] at hL
          exact (not_rPort_lPort hR' hL).elim
        · exact ⟨Fin.ext (by change e.val + 1 = f.val + 1 at hv; omega), rfl⟩ }
  have usedR : ∀ (v : Fin C.n) (pos : Nat) (t : Term signature), C.RPort (c v.val) pos t →
      δ.PortUsed v pos := by
    intro v pos t hR
    have hv : v.val < C.n - 1 := by have := hR.1; rw [hslot v] at this; omega
    obtain ⟨-, -, ⟨t', hR'⟩, -⟩ := hD ⟨v.val, hv⟩
    obtain ⟨hpos, -⟩ := hR'.unique hR
    exact ⟨⟨v.val, hv⟩, false, by
      show (⟨⟨v.val, _⟩, (D ⟨v.val, hv⟩).left.index.val⟩ : RayPort g) = ⟨v, pos⟩
      rw [hpos]⟩
  have usedL : ∀ (v : Fin C.n) (pos : Nat) (u : Term signature), C.LPort (c v.val) pos u →
      δ.PortUsed v pos := by
    intro v pos u hL
    have hv0 : 0 < v.val := by have := hL.1; rw [hslot v] at this; exact this
    have hv : v.val - 1 < C.n - 1 := by omega
    obtain ⟨-, -, -, ⟨u', hL'⟩⟩ := hD ⟨v.val - 1, hv⟩
    rw [show v.val - 1 + 1 = v.val by omega] at hL'
    obtain ⟨hpos, -⟩ := hL'.unique hL
    exact ⟨⟨v.val - 1, hv⟩, true, by
      show (⟨⟨v.val - 1 + 1, _⟩, (D ⟨v.val - 1, hv⟩).right.index.val⟩ : RayPort g) = ⟨v, pos⟩
      rw [hpos]
      exact congrArg (fun w => (⟨w, pos⟩ : RayPort g)) (Fin.ext (by simp; omega))⟩
  have hsat : δ.Saturated := by
    intro p hlk
    obtain ⟨out, d, hsrc, hpos⟩ := hlk
    have key : ∀ (k pos : Nat), k = c p.vertex.val → pos = p.position →
        ((∃ t, C.RPort k pos t) ∨ ∃ u, C.LPort k pos u) → δ.PortUsed p.vertex p.position := by
      rintro k pos rfl rfl (⟨t, hR⟩ | ⟨u, hL⟩)
      · exact usedR _ _ _ hR
      · exact usedL _ _ _ hL
    rcases C.link_cases d with ⟨-, ⟨t, hR⟩, ⟨u, hL⟩⟩ | ⟨-, ⟨t, hL⟩, ⟨u, hR⟩⟩ <;> cases out
    · exact key _ _ hsrc hpos (.inr ⟨u, hL⟩)
    · exact key _ _ hsrc hpos (.inl ⟨t, hR⟩)
    · exact key _ _ hsrc hpos (.inl ⟨u, hR⟩)
    · exact key _ _ hsrc hpos (.inr ⟨t, hL⟩)
  have hcorr : δ.Correct := by
    refine δ.correct_of_solves (ξ := fun v => θ v.val) fun e => ?_
    have he : e.val < C.n - 1 := e.isLt
    obtain ⟨-, -, ⟨t, hR⟩, ⟨u, hL⟩⟩ := hD e
    have hJ : C.Joins δ e ⟨e.val, by show e.val < C.n; omega⟩
        ⟨e.val + 1, by show e.val + 1 < C.n; omega⟩ :=
      ⟨by show C.slot (c (e.val + 1)) = C.slot (c e.val) + 1
          rw [hslot ⟨e.val + 1, by omega⟩, hslot ⟨e.val, by omega⟩],
        false, (D e).left.index.val, (D e).right.index.val, rfl, rfl, ⟨t, hR⟩, ⟨u, hL⟩⟩
    exact (hJ.edgeHolds_iff hR hL _).mpr (hθ e.val (by omega) _ _ _ _ hR hL)
  exact ⟨δ, ⟨hcorr, hsat⟩, fun v => by
    show c v.val = c (C.slot (c v.val))
    rw [hslot v]⟩

end SiteChain

/-! ## The free ports of a saturated diagram of a site chain

Its used ports are the chain's ports (`SiteChain.portUsed_iff`), so its free ports are the other
ports (`SiteChain.mem_freePorts_iff`); a solution slot by slot solves it
(`SiteChain.solves_of_joins`), and a solution equates facing ports (`SiteChain.eq_of_solves`).
Proved in `CaseTyped.CopyLaw` and moved here, beside `SiteChain`, in the layering follow-up after D4
(the review of #490). -/

namespace SiteChain

variable {X : RawConstellation signature} {C : SiteChain X}

/-- **In a saturated diagram of a site chain, the used ports are the chain's ports** (support;
ledger S0.exec): every edge joins a right port to a left port (`link_cases`), and saturation uses
every port (`linkable_rPort`, `linkable_lPort`). -/
theorem portUsed_iff {δ : LinkDiagram X DualD} (hsat : δ.Saturated)
    {v : Fin δ.graph.vertexCount} {p : Nat} :
    δ.PortUsed v p ↔ (∃ t, C.RPort (δ.map.vertex v) p t) ∨ ∃ t, C.LPort (δ.map.vertex v) p t := by
  constructor
  · rintro ⟨e, b, he⟩
    obtain ⟨u, w, hsl, b', p', q', h₁, h₂, hR, hL⟩ := C.exists_joins δ e
    by_cases hb : b = b'
    · subst hb
      rw [he] at h₁
      obtain ⟨rfl, rfl⟩ := RayPort.mk.inj h₁
      exact .inl hR
    · have hb' : b = !b' := by cases b <;> cases b' <;> simp_all
      rw [hb'] at he
      rw [he] at h₂
      obtain ⟨rfl, rfl⟩ := RayPort.mk.inj h₂
      exact .inr hL
  · rintro (⟨t, hR⟩ | ⟨t, hL⟩)
    · exact hsat _ (C.linkable_rPort δ hR)
    · exact hsat _ (C.linkable_lPort δ hL)

/-- **A free port of a saturated diagram of a site chain is no chain port** (support; ledger
S0.exec). -/
theorem mem_freePorts_iff {δ : LinkDiagram X DualD} (hsat : δ.Saturated) {q : δ.Port} :
    q ∈ δ.freePorts ↔ (∀ t, ¬ C.RPort (δ.map.vertex q.1) q.2.val t) ∧
      ∀ t, ¬ C.LPort (δ.map.vertex q.1) q.2.val t := by
  rw [δ.mem_freePorts, portUsed_iff hsat]
  constructor
  · intro h
    exact ⟨fun t ht => h (.inl ⟨t, ht⟩), fun t ht => h (.inr ⟨t, ht⟩)⟩
  · rintro ⟨h₁, h₂⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact h₁ t ht
    · exact h₂ t ht

/-- **A solution slot by slot solves a diagram of a site chain** (support; ledger S0.exec): every
edge joins two facing ports (`exists_joins`). -/
theorem solves_of_joins {δ : LinkDiagram X DualD}
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (h : ∀ e u w, C.Joins δ e u w → ∀ p t q t', C.RPort (δ.map.vertex u) p t →
      C.LPort (δ.map.vertex w) q t' → Term.subst (ξ u) t = Term.subst (ξ w) t') :
    δ.Solves ξ := by
  intro e
  obtain ⟨u, w, hJ⟩ := C.exists_joins δ e
  have hJ' := hJ
  obtain ⟨-, -, p, q, -, -, ⟨t, hR⟩, ⟨t', hL⟩⟩ := hJ'
  exact (hJ.edgeHolds_iff hR hL ξ).mpr (h e u w hJ p t q t' hR hL)

/-- **A solution of a diagram of a site chain equates facing ports** (support; ledger S0.exec). -/
theorem eq_of_solves {δ : LinkDiagram X DualD} {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (hξ : δ.Solves ξ) {e : Fin δ.graph.edgeCount} {u w : Fin δ.graph.vertexCount}
    (hJ : C.Joins δ e u w) {p q : Nat} {t t' : Term signature}
    (hR : C.RPort (δ.map.vertex u) p t) (hL : C.LPort (δ.map.vertex w) q t') :
    Term.subst (ξ u) t = Term.subst (ξ w) t' :=
  (hJ.edgeHolds_iff hR hL ξ).mp (hξ e)

end SiteChain

/-! ## Scoped principal solutions, read without scopes -/

section Unscoped

variable {n : Nat}

/-- **A term with its variables decoded into scoped ones** (support; ledger S0.exec): the variable
`k` becomes the local variable `k / n` of the vertex `k % n`, the inverse of
`ScopeCode.forFin n`. -/
def liftTerm (hn : 0 < n) : Term signature → ScopedTerm signature (Fin n)
  | .var k => .var (ScopeCode.forFinDecode n hn k).1 (ScopeCode.forFinDecode n hn k).2
  | .app h args => .app h fun i => liftTerm hn (args i)

theorem encode_forFinDecode (hn : 0 < n) (k : Nat) :
    (ScopeCode.forFin n).encode (ScopeCode.forFinDecode n hn k).1
      (ScopeCode.forFinDecode n hn k).2 = k :=
  Nat.div_add_mod k n

theorem toSource_liftTerm (hn : 0 < n) :
    ∀ t : Term signature, (liftTerm hn t).toSource (ScopeCode.forFin n) = t
  | .var k => congrArg Term.var (encode_forFinDecode hn k)
  | .app h args => congrArg (Term.app h) (funext fun i => toSource_liftTerm hn (args i))

/-- **The unscoped reading of a scoped substitution** (support; ledger S0.exec): the variable `k`
goes to the reified image of the scoped variable it codes. -/
def unscopedSubst (hn : 0 < n) (θ : Fin n → Nat → ScopedTerm signature (Fin n)) :
    Nat → Term signature :=
  fun k => (θ (ScopeCode.forFinDecode n hn k).1 (ScopeCode.forFinDecode n hn k).2).toSource
    (ScopeCode.forFin n)

theorem unscopedSubst_encode (hn : 0 < n) (θ : Fin n → Nat → ScopedTerm signature (Fin n))
    (v : Fin n) (y : Nat) :
    unscopedSubst hn θ ((ScopeCode.forFin n).encode v y) =
      (θ v y).toSource (ScopeCode.forFin n) := by
  unfold unscopedSubst
  rw [ScopeCode.forFinDecode_encode]

theorem toSource_scopedSubst (hn : 0 < n) (θ : Fin n → Nat → ScopedTerm signature (Fin n)) :
    ∀ t : ScopedTerm signature (Fin n), (ScopedTerm.subst θ t).toSource (ScopeCode.forFin n) =
      Term.subst (unscopedSubst hn θ) (t.toSource (ScopeCode.forFin n))
  | .var v y => (unscopedSubst_encode hn θ v y).symm
  | .app h args => congrArg (Term.app h) (funext fun i => toSource_scopedSubst hn θ (args i))

theorem scopedSubst_lift (hn : 0 < n) (ρ : Nat → Term signature) :
    ∀ t : ScopedTerm signature (Fin n),
      ScopedTerm.subst (fun v y => liftTerm hn (ρ ((ScopeCode.forFin n).encode v y))) t =
        liftTerm hn (Term.subst ρ (t.toSource (ScopeCode.forFin n)))
  | .var _ _ => rfl
  | .app h args => congrArg (ScopedTerm.app h) (funext fun i => scopedSubst_lift hn ρ (args i))

/-- **A principal solution of scoped equations is principal unscoped** (support; ledger S0.exec):
read through the coding `ScopeCode.forFin n`, it solves the reified equations, and every solution
of them is an instance of it. -/
theorem principal_unscoped (hn : 0 < n) {κ : Type} {P : κ → ScopedEquation signature (Fin n)}
    (u : ScopedEquation.PrincipalFamilySolution P) :
    (∀ e, Term.subst (unscopedSubst hn u.substitution) ((P e).lhs.toSource (ScopeCode.forFin n)) =
      Term.subst (unscopedSubst hn u.substitution) ((P e).rhs.toSource (ScopeCode.forFin n))) ∧
    ∀ ρ : Nat → Term signature,
      (∀ e, Term.subst ρ ((P e).lhs.toSource (ScopeCode.forFin n)) =
        Term.subst ρ ((P e).rhs.toSource (ScopeCode.forFin n))) →
      ∃ μ : Nat → Term signature, ∀ k, ρ k = Term.subst μ (unscopedSubst hn u.substitution k) := by
  refine ⟨fun e => ?_, fun ρ hρ => ?_⟩
  · rw [← toSource_scopedSubst, ← toSource_scopedSubst]
    exact congrArg _ (u.solves e)
  · obtain ⟨μs, hμs⟩ := u.principal (fun v y => liftTerm hn (ρ ((ScopeCode.forFin n).encode v y)))
      fun e => by
        show ScopedTerm.subst _ (P e).lhs = ScopedTerm.subst _ (P e).rhs
        rw [scopedSubst_lift, scopedSubst_lift, hρ e]
    refine ⟨unscopedSubst hn μs, fun k => ?_⟩
    have h := congrArg (ScopedTerm.toSource (ScopeCode.forFin n))
      (hμs (ScopeCode.forFinDecode n hn k).1 (ScopeCode.forFinDecode n hn k).2)
    rw [toSource_liftTerm, encode_forFinDecode, toSource_scopedSubst] at h
    exact h

end Unscoped

/-! ## A diagram's principal solution, read unscoped vertex by vertex

It solves the diagram's equations (`LinkDiagram.solves_solutionAt`), and every solution is an
instance of it (`LinkDiagram.exists_eq_subst_solutionAt`, by `principal_unscoped`), with
`LinkDiagram.solutionAt` from `CaseTyped.Execution`. Proved in `CaseTyped.CopyLaw` and moved here,
beside `principal_unscoped`, in the layering follow-up after D4 (the review of #490). -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **The principal solution, read unscoped, solves the diagram's equations** (support; ledger
S0.exec). -/
theorem solves_solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    δ.Solves (δ.solutionAt u) := by
  intro e
  have h := congrArg (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)) (u.solves e)
  change ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) =
    ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) at h
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm] at h
  exact h

/-- **Every solution of the diagram's equations is an instance of the principal one** (support;
ledger S0.exec): `principal_unscoped`, vertex by vertex. -/
theorem exists_eq_subst_solutionAt (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.Solves ξ) :
    ∃ μ : Nat → Term signature, ∀ v y, ξ v y = Term.subst μ (δ.solutionAt u v y) := by
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  let code := ScopeCode.forFin δ.graph.vertexCount
  let ρ : Nat → Term signature := fun k =>
    ξ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2
  have hρ : ∀ v y, ρ (code.encode v y) = ξ v y := fun v y => by
    show ξ (ScopeCode.forFinDecode _ hn (code.encode v y)).1
      (ScopeCode.forFinDecode _ hn (code.encode v y)).2 = ξ v y
    rw [ScopeCode.forFinDecode_encode]
  obtain ⟨-, hprin⟩ := principal_unscoped hn u
  obtain ⟨μ, hμ⟩ := hprin ρ fun e => by
    show Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource code) =
      Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource code)
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, Term.subst_rename,
      Term.subst_rename]
    simp only [hρ]
    exact hξ e
  refine ⟨μ, fun v y => ?_⟩
  rw [← hρ v y, hμ, unscopedSubst_encode]
  rfl

end LinkDiagram

/-! ## The typing of the output stars of a site chain -/

/-- **The payload of a ray** (support; ledger S0.exec): the argument of its head, `t` for `±ℓ(t)`.
-/
def rayPayload : Term signature → Term signature
  | .app h args => if h0 : 0 < h.arity then args ⟨0, h0⟩ else .var 0
  | .var x => .var x

theorem rayPayload_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    rayPayload (LocalisedStellar.siteRay b ℓ t) = t := by
  show (if h0 : 0 < signature.arity ℓ.colour then t else .var 0) = t
  rw [dite_eq_left (LocalisedStellar.arity_site ℓ)]

/-- **A ray of a diagram's vertex is a ray of its star** (support; ledger S0.exec). -/
theorem LinkDiagram.rayRef_starAt {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (v : Fin δ.graph.vertexCount) (p : Fin (δ.starAt v).1) :
    X.rayRef (δ.map.vertex v) p.val = some ((δ.starAt v).2 p) := by
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v)).symm]
  exact starRayAt_val (δ.starAt v) p

/-- **No colour of `Lcut` in a typed ray off `Lcut`** (support; ledger S0.exec): so freezing at
`Lcut` keeps it. -/
theorem not_selected_of_rayTyped {L : Location S} {Γ : SortCtx S} {Lcut : StableSite → Prop}
    {x : Term signature} (h : RayTyped S L Γ x)
    (hcut : ∀ b ℓ t, x = LocalisedStellar.siteRay b ℓ t → ¬ Lcut ℓ) :
    ¬ HasSelectedColour (LocalisedStellar.siteColours Lcut) x := by
  rcases h with ⟨b, ℓ, t, rfl, -, ht⟩ | hpad
  · have hpt : PlainTerm t := by
      rcases ht with ⟨_, _, ht⟩ | ⟨_, ht⟩
      · exact InTWith.plainTerm ht
      · exact ht.1
    rintro (⟨ℓ', hℓ', he⟩ | ⟨i, hi⟩)
    · exact hcut b ℓ t rfl (StableSite.colour_injective he ▸ hℓ')
    · exact PlainTerm.not_hasSelectedColour hpt hi
  · exact PlainTerm.not_hasSelectedColour hpad.1

/-- **A sorted term renamed into a vertex's scope stays sorted** (support; ledger S0.universe). -/
theorem inT_rename {Γ Γ' : SortCtx S} {τ : CaseSort S.Base} {t : Term signature} (h : InT S Γ τ t)
    {g : Nat → Nat} (hg : ∀ y, Γ' (g y) = Γ y) : InT S Γ' τ (Term.rename g t) := by
  rw [Term.rename_eq_subst]
  exact InTWith.subst h fun y s ⟨hy, hs⟩ => .var ⟨(hg y).trans hy, hs⟩

/-- **The equation of two site rays at one site is that of their payloads** (support; ledger
S0.exec), each renamed into its scope. -/
theorem subst_rename_underlying_iff {b b' : Bool} {ℓ : StableSite} {t t' : Term signature}
    (ht : PlainTerm t) (ht' : PlainTerm t') (g g' : Nat → Nat) (ρ : Nat → Term signature) :
    Term.subst ρ (Term.rename g (Term.underlying (LocalisedStellar.siteRay b ℓ t))) =
        Term.subst ρ (Term.rename g' (Term.underlying (LocalisedStellar.siteRay b' ℓ t'))) ↔
      Term.subst ρ (Term.rename g t) = Term.subst ρ (Term.rename g' t') := by
  rw [Term.subst_rename, Term.subst_rename, Term.subst_rename, Term.subst_rename]
  constructor
  · exact subst_eq_of_underlying_siteRay ht ht'
  · intro h
    rw [LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
      LocalisedStellar.subst_underlying_siteRay _ _ _ ht', h]

namespace SiteChain

variable {X : RawConstellation signature}

/-- **A sorted site chain** (support; ledger S0.universe): a sort for each boundary, and for each
star one sort context under which its ports' payloads are terms of their boundary's sort, and its
other rays are typed at `L`, none of them at a site of `Lcut`. With it, every output star is typed
at `L` (`outputStar_starTyped`). -/
structure Sorted (C : SiteChain X) (L : Location S) (Lcut : StableSite → Prop) where
  /-- The sort of each boundary. -/
  sort : Nat → CaseSort S.Base
  /-- The typing of each star. -/
  ctx : ∀ k, (X k).isSome → ∃ Γ : SortCtx S,
    (∀ p t, C.RPort k p t → InT S Γ (sort (C.slot k)) t) ∧
    (∀ p t, C.LPort k p t → InT S Γ (sort (C.slot k - 1)) t) ∧
    ∀ p x, X.rayRef k p = some x → (∀ t, ¬ C.RPort k p t) → (∀ t, ¬ C.LPort k p t) →
      RayTyped S L Γ x ∧ ∀ b ℓ t, x = LocalisedStellar.siteRay b ℓ t → ¬ Lcut ℓ

/-- **Every output star of a sorted site chain is typed** (support; ledger S0.universe), for every
correct saturated diagram and every principal solution of its equations: the free rays are the
stars' rays off the ports, typed at `L` and off `Lcut`, and the principal solution, read
unscoped, has one sort per variable of its image (`SortOracle.principal_typing`). The hypotheses:
a sort oracle and a code of the sorts, constructive data, and every sort inhabited. -/
theorem outputStar_starTyped (C : SiteChain X) {L : Location S} {Lcut : StableSite → Prop}
    (SC : C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    {δ : LinkDiagram X DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarTyped S L (δ.outputStar u Lcut) := by
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  let code := ScopeCode.forFin δ.graph.vertexCount
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  let Γun : SortCtx S := fun k =>
    Γv (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2
  have hΓun : ∀ v y, Γun (code.encode v y) = Γv v y := fun v y => by
    show Γv (ScopeCode.forFinDecode _ hn (code.encode v y)).1
      (ScopeCode.forFinDecode _ hn (code.encode v y)).2 = Γv v y
    rw [ScopeCode.forFinDecode_encode]
  let σ := unscopedSubst hn u.substitution
  let E : Fin δ.graph.edgeCount → Term signature × Term signature := fun e =>
    (Term.rename (code.encode (δ.graph.source e)) (rayPayload (δ.endRay e false)),
      Term.rename (code.encode (δ.graph.target e)) (rayPayload (δ.endRay e true)))
  -- each edge's equation: two site rays at one boundary site, payloads of the boundary's sort
  have hedge : ∀ e, ∃ (b₁ b₂ : Bool) (ℓ : StableSite) (t₁ t₂ : Term signature)
      (τ : CaseSort S.Base),
      δ.endRay e false = LocalisedStellar.siteRay b₁ ℓ t₁ ∧
        δ.endRay e true = LocalisedStellar.siteRay b₂ ℓ t₂ ∧
        InT S (Γv (δ.graph.source e)) τ t₁ ∧ InT S (Γv (δ.graph.target e)) τ t₂ := by
    intro e
    obtain ⟨u₀, w₀, hsl, b, p, q, h₁, h₂, ⟨t, hR⟩, ⟨t', hL⟩⟩ := C.exists_joins δ e
    have hsw : C.slot (δ.map.vertex w₀) - 1 = C.slot (δ.map.vertex u₀) := by omega
    have e₁ : δ.endRay e b = LocalisedStellar.siteRay (C.sgn (C.slot (δ.map.vertex u₀)))
        (C.site (C.slot (δ.map.vertex u₀))) t := by
      have h := δ.rayRef_endPort e b
      rw [h₁] at h
      exact Option.some.inj (h.symm.trans hR.2)
    have e₂ : δ.endRay e (!b) = LocalisedStellar.siteRay (!C.sgn (C.slot (δ.map.vertex u₀)))
        (C.site (C.slot (δ.map.vertex u₀))) t' := by
      have h := δ.rayRef_endPort e (!b)
      rw [h₂] at h
      have h' := hL.2
      rw [hsw] at h'
      exact Option.some.inj (h.symm.trans h')
    have i₁ : InT S (Γv u₀) (SC.sort (C.slot (δ.map.vertex u₀))) t := (hΓv u₀).1 p t hR
    have i₂ : InT S (Γv w₀) (SC.sort (C.slot (δ.map.vertex u₀))) t' := by
      rw [← hsw]
      exact (hΓv w₀).2.1 q t' hL
    have hv₁ := congrArg RayPort.vertex h₁
    have hv₂ := congrArg RayPort.vertex h₂
    cases b
    · change δ.graph.source e = u₀ at hv₁
      change δ.graph.target e = w₀ at hv₂
      rw [hv₁, hv₂]
      exact ⟨_, _, _, _, _, _, e₁, e₂, i₁, i₂⟩
    · change δ.graph.target e = u₀ at hv₁
      change δ.graph.source e = w₀ at hv₂
      rw [hv₁, hv₂]
      exact ⟨_, _, _, _, _, _, e₂, e₁, i₂, i₁⟩
  have hE : ∀ e, ∃ τ, InT S Γun τ (E e).1 ∧ InT S Γun τ (E e).2 := by
    intro e
    obtain ⟨b₁, b₂, ℓ, t₁, t₂, τ, e₁, e₂, i₁, i₂⟩ := hedge e
    refine ⟨τ, ?_, ?_⟩
    · show InT S Γun τ (Term.rename _ (rayPayload (δ.endRay e false)))
      rw [e₁, rayPayload_siteRay]
      exact inT_rename i₁ (hΓun _)
    · show InT S Γun τ (Term.rename _ (rayPayload (δ.endRay e true)))
      rw [e₂, rayPayload_siteRay]
      exact inT_rename i₂ (hΓun _)
  -- the diagram's equations, unscoped, and the payload equations have the same solutions
  have hsame : ∀ ρ : Nat → Term signature, ∀ e,
      Term.subst ρ ((δ.equation e).lhs.toSource code) =
          Term.subst ρ ((δ.equation e).rhs.toSource code) ↔
        Term.subst ρ (E e).1 = Term.subst ρ (E e).2 := by
    intro ρ e
    obtain ⟨b₁, b₂, ℓ, t₁, t₂, τ, e₁, e₂, i₁, i₂⟩ := hedge e
    show Term.subst ρ ((ScopedTerm.fromTerm _ (Term.underlying (δ.endRay e false))).toSource code) =
        Term.subst ρ ((ScopedTerm.fromTerm _ (Term.underlying (δ.endRay e true))).toSource code) ↔
      Term.subst ρ (Term.rename _ (rayPayload (δ.endRay e false))) =
        Term.subst ρ (Term.rename _ (rayPayload (δ.endRay e true)))
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, e₁, e₂, rayPayload_siteRay,
      rayPayload_siteRay]
    exact subst_rename_underlying_iff (InTWith.plainTerm i₁) (InTWith.plainTerm i₂) _ _ ρ
  obtain ⟨hσ, hprin⟩ := principal_unscoped hn u
  obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := O.principal_typing K E hE (σ := σ)
    (fun e => (hsame σ e).mp (hσ e))
    (fun ρ hρ => hprin ρ fun e => (hsame ρ e).mpr (hρ e))
  refine ⟨Γ', fun i => ?_⟩
  -- the `i`-th ray is the output ray of a free port
  have hmem : (δ.outputStar u Lcut).2 i ∈ δ.freePorts.map (δ.outputRay u Lcut) := by
    show (δ.freePorts.map (δ.outputRay u Lcut))[i.val]'i.isLt ∈ _
    exact List.getElem_mem _
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
  rw [← hqe]
  obtain ⟨v, p⟩ := q
  have hfree := δ.not_portUsed_of_mem_freePorts hq
  have hnR : ∀ t, ¬ C.RPort (δ.map.vertex v) p.val t := fun t hR =>
    hfree (hδ.2 _ (C.linkable_rPort δ hR))
  have hnL : ∀ t, ¬ C.LPort (δ.map.vertex v) p.val t := fun t hL =>
    hfree (hδ.2 _ (C.linkable_lPort δ hL))
  obtain ⟨hr, hcut⟩ := (hΓv v).2.2 p.val _ (δ.rayRef_starAt v p) hnR hnL
  have hθ : ∀ y, Term.HasVar y ((δ.starAt v).2 p) → ∀ s, Γv v y = some s →
      InT S Γ' s (σ (code.encode v y)) := fun y _ s hs =>
    hΓ'₁ _ s ((hΓun v y).trans hs) (hinh s)
  have hθ' : ∀ y, Term.HasVar y ((δ.starAt v).2 p) → Γv v y = none →
      ∃ w, σ (code.encode v y) = .var w ∧ Γ' w = none := fun y _ hy =>
    hΓ'₂ _ ((hΓun v y).trans hy)
  have hsub : δ.outputRay u Lcut ⟨v, p⟩ = LocalisedStellar.freezeRay Lcut
      (Term.subst (fun y => σ (code.encode v y)) ((δ.starAt v).2 p)) := by
    show LocalisedStellar.freezeRay Lcut ((ScopedTerm.subst u.substitution
      (ScopedTerm.fromTerm v ((δ.starAt v).2 p))).toSource code) = _
    rw [SourceDualDescent.toSource_subst_fromTerm]
    congr 2
    funext y
    exact (unscopedSubst_encode hn u.substitution v y).symm
  have htyped : RayTyped S L Γ' (Term.subst (fun y => σ (code.encode v y)) ((δ.starAt v).2 p)) :=
    hr.subst (fun y s hy hs => hθ y hy s hs) (fun y hy hs => hθ' y hy hs)
  rw [hsub, LocalisedStellar.freezeRay_of_not_selected]
  · exact htyped
  · refine not_selected_of_rayTyped htyped fun b ℓ t he => ?_
    rcases hr with ⟨b₀, ℓ₀, t₀, hr₀, -, -⟩ | hpad
    · rw [hr₀, LocalisedStellar.subst_siteRay] at he
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact hcut b₀ ℓ₀ t₀ hr₀
    · have hp := plainTerm_subst hpad.1 (ζ := fun y => σ (code.encode v y)) fun y hy => by
        obtain ⟨w, hw, -⟩ := hθ' y hy (hpad.2.1 y hy)
        rw [hw]
        exact .var w
      rw [he] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

end SiteChain

/-! ## Executions of a site chain -/

/-- **A constellation whose occurrences inject into `M` keys is finite** (support; ledger S0.exec).
By cases on whether each key is taken, so with choice. -/
theorem supportBelow_of_keys {Φ : RawConstellation signature} {M : Nat}
    (R : Φ.Occurrence → Nat → Prop) (htot : ∀ o, ∃ k, k < M ∧ R o k)
    (hinj : ∀ o o' k, R o k → R o' k → o = o') : ∃ N, Φ.SupportBelow N := by
  have key : ∀ m, ∃ N, ∀ o : Φ.Occurrence, (∃ k, k < m ∧ R o k) → o.val < N := by
    intro m
    induction m with
    | zero => exact ⟨0, fun o ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases h : ∃ o : Φ.Occurrence, R o m
        · obtain ⟨o₀, h₀⟩ := h
          refine ⟨max N (o₀.val + 1), fun o ⟨k, hk, hR⟩ => ?_⟩
          by_cases hkm : k < m
          · have := hN o ⟨k, hkm, hR⟩
            omega
          · obtain rfl : k = m := by omega
            rw [hinj o o₀ k hR h₀]
            omega
        · refine ⟨N, fun o ⟨k, hk, hR⟩ => ?_⟩
          by_cases hkm : k < m
          · exact hN o ⟨k, hkm, hR⟩
          · obtain rfl : k = m := by omega
            exact absurd ⟨o, hR⟩ h
  obtain ⟨N, hN⟩ := key M
  exact ⟨N, fun i hi => hN ⟨i, hi⟩ (htot ⟨i, hi⟩)⟩

theorem option_map_eq_some_get {α β : Type} (f : α → β) (x : Option α) (h : x.isSome) :
    x.map f = some (f (x.get h)) := by
  cases x with
  | none => cases h
  | some a => rfl

namespace SiteChain

variable {X : RawConstellation signature} (C : SiteChain X)

/-- **Diagram classes keyed by the first slot** (support; ledger S0.exec): every correct saturated
diagram has, at each vertex, the star that `key` gives its first-slot star at that vertex's slot. -/
def KeyedBy (key : Nat → Nat → Nat) : Prop :=
  ∀ δ : LinkDiagram X DualD, δ.CorrectSaturated → ∀ v w, C.slot (δ.map.vertex v) = 0 →
    δ.map.vertex w = key (δ.map.vertex v) (C.slot (δ.map.vertex w))

/-- **Two correct saturated diagrams with one first-slot star are isomorphic** (support; ledger
S0.exec), when the classes are keyed by the first slot. -/
theorem isoRel_of_slot_zero {key : Nat → Nat → Nat} (hkey : C.KeyedBy key)
    {δ δ' : LinkDiagram X DualD} (hδ : δ.CorrectSaturated) (hδ' : δ'.CorrectSaturated)
    {v : Fin δ.graph.vertexCount} {v' : Fin δ'.graph.vertexCount} (hv : C.slot (δ.map.vertex v) = 0)
    (hv' : C.slot (δ'.map.vertex v') = 0) (h : δ.map.vertex v = δ'.map.vertex v') :
    δ.IsoRel δ' :=
  C.isoRel_of_sameSlots hδ.2 hδ'.2 fun w w' hww' => by
    rw [hkey δ hδ v w hv, hkey δ' hδ' v' w' hv', h, hww']

/-- **An execution exists** (support; ledger S0.exec), under `HMGU`, for a site chain of finite
support whose diagram classes are keyed by the first slot, each first-slot star keying a solvable
choice: one star for each first-slot star, the output star of the path it keys under a principal
solution. -/
theorem exists_execution (hMGU : HMGU) (Lcut : StableSite → Prop) {M : Nat}
    (hM : X.SupportBelow M) (hn : 0 < C.n) {key : Nat → Nat → Nat}
    (hchoice : ∀ k, (X k).isSome → C.slot k = 0 →
      C.Choice (key k) ∧ key k 0 = k ∧ ∃ θ, C.ChainSolves θ (key k))
    (hkey : C.KeyedBy key) : ∃ E, IsExecution DualD Lcut X E := by
  have hfam : ∀ i : Fin M, ∃ x : Option (Σ δ : LinkDiagram X DualD,
      ScopedEquation.PrincipalFamilySolution δ.equation),
      (∀ y, x = some y → y.1.CorrectSaturated ∧
        ∀ v, y.1.map.vertex v = key i.val (C.slot (y.1.map.vertex v))) ∧
      (x.isSome = true ↔ ((X i.val).isSome = true ∧ C.slot i.val = 0)) := by
    intro i
    by_cases hi : (X i.val).isSome = true ∧ C.slot i.val = 0
    · obtain ⟨hc, -, θ, hθ⟩ := hchoice i.val hi.1 hi.2
      obtain ⟨δ, hδ, hv⟩ := C.exists_chainDiagram hn hc hθ
      obtain ⟨u⟩ := ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
        (hMGU δ.graph.vertexCount) δ.graph.edgeCount δ.equation hδ.1
      refine ⟨some ⟨δ, u⟩, fun y hy => ?_, ⟨fun _ => hi, fun _ => rfl⟩⟩
      cases hy
      exact ⟨hδ, hv⟩
    · refine ⟨none, fun y hy => ?_, ⟨fun h => ?_, fun h => absurd h hi⟩⟩
      · cases hy
      · cases h
  obtain ⟨F, hF⟩ := exists_fin_family hfam
  let E : RawConstellation signature := fun k =>
    if h : k < M then (F ⟨k, h⟩).map (fun y => y.1.outputStar y.2 Lcut) else none
  have hlt : ∀ o : E.Occurrence, o.val < M := fun o => by
    have h := o.property
    by_cases hk : o.val < M
    · exact hk
    · have h' : E o.val = none := dite_eq_right hk
      rw [h'] at h
      cases h
  have hsome : ∀ o : E.Occurrence, (F ⟨o.val, hlt o⟩).isSome = true := fun o => by
    have h := o.property
    have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
      dite_eq_left (hlt o)
    rw [h', Option.isSome_map] at h
    exact h
  let rep : E.Occurrence → LinkDiagram X DualD := fun o => ((F ⟨o.val, hlt o⟩).get (hsome o)).1
  have hrep : ∀ o, (rep o).CorrectSaturated ∧
      ∀ v, (rep o).map.vertex v = key o.val (C.slot ((rep o).map.vertex v)) := fun o =>
    (hF ⟨o.val, hlt o⟩).1 _ (Option.some_get (hsome o)).symm
  have hkocc : ∀ o : E.Occurrence, (X o.val).isSome = true ∧ C.slot o.val = 0 := fun o =>
    (hF ⟨o.val, hlt o⟩).2.mp (hsome o)
  have hzero : ∀ o : E.Occurrence, ∃ v, C.slot ((rep o).map.vertex v) = 0 ∧
      (rep o).map.vertex v = o.val := fun o => by
    obtain ⟨v, hv⟩ := C.exists_slot_zero (hrep o).1.2
    refine ⟨v, hv, ?_⟩
    rw [(hrep o).2 v, hv]
    exact (hchoice o.val (hkocc o).1 (hkocc o).2).2.1
  refine ⟨E, rep, fun o => (hrep o).1, fun o o' hoo => ?_, fun δ hδ => ?_, fun o => ?_⟩
  · obtain ⟨v, hv, hvk⟩ := hzero o
    obtain ⟨v', hv', hvk'⟩ := hzero o'
    have hs := C.sameSlots_of_isoRel (hrep o').1.2 hoo v v' (by rw [hv, hv'])
    exact Subtype.ext (hvk.symm.trans (hs.trans hvk'))
  · obtain ⟨v, hv⟩ := C.exists_slot_zero hδ.2
    have hkM : δ.map.vertex v < M := hM _ (δ.map.vertexDefined v)
    have hsk : (F ⟨δ.map.vertex v, hkM⟩).isSome = true :=
      (hF ⟨δ.map.vertex v, hkM⟩).2.mpr ⟨δ.map.vertexDefined v, hv⟩
    have hEk : (E (δ.map.vertex v)).isSome = true := by
      have h' : E (δ.map.vertex v) = (F ⟨δ.map.vertex v, hkM⟩).map
          (fun y => y.1.outputStar y.2 Lcut) := dite_eq_left hkM
      rw [h', Option.isSome_map]
      exact hsk
    let o : E.Occurrence := ⟨δ.map.vertex v, hEk⟩
    obtain ⟨w, hw, hwk⟩ := hzero o
    exact ⟨o, C.isoRel_of_slot_zero hkey hδ (hrep o).1 hv hw hwk.symm⟩
  · refine ⟨((F ⟨o.val, hlt o⟩).get (hsome o)).2, ?_⟩
    have hE : E o.val = some ((rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut) := by
      have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
        dite_eq_left (hlt o)
      rw [h', option_map_eq_some_get _ _ (hsome o)]
    have hs : E.starAt o = (rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut :=
      Option.get_of_eq_some o.property hE
    rw [hs]
    exact RawStar.Variant.refl _

/-- **Every execution has finite support** (support; ledger S0.exec), for a site chain of finite
support whose diagram classes are keyed by the first slot: an execution's stars inject, through
their representatives' first-slot stars, into the stars of `X`. With choice
(`supportBelow_of_keys`). -/
theorem supportBelow_of_execution {M : Nat} (hM : X.SupportBelow M) {key : Nat → Nat → Nat}
    (hkey : C.KeyedBy key) {Lcut : StableSite → Prop} {E : RawConstellation signature}
    (hE : IsExecution DualD Lcut X E) : ∃ N, E.SupportBelow N := by
  obtain ⟨rep, hcs, hiso, -, -⟩ := hE
  refine supportBelow_of_keys (M := M)
    (fun o k => ∃ v, C.slot ((rep o).map.vertex v) = 0 ∧ (rep o).map.vertex v = k)
    (fun o => ?_) (fun o o' k ⟨v, hv, hvk⟩ ⟨v', hv', hvk'⟩ => ?_)
  · obtain ⟨v, hv⟩ := C.exists_slot_zero (hcs o).2
    exact ⟨_, hM _ ((rep o).map.vertexDefined v), v, hv, rfl⟩
  · exact hiso o o' (C.isoRel_of_slot_zero hkey (hcs o) (hcs o') hv hv' (hvk.trans hvk'.symm))

/-- **An execution exists, for classes indexed by choices** (support; ledger S0.exec; moved here
from `CaseTyped.Composition` after the review of #496, beside `SiteChain.exists_execution`): under
`HMGU`, when every valid index is below `M` and names a solvable choice, distinct valid indices
name distinct choices, and every correct saturated diagram follows the choice of a valid index; one
star for each valid index, the output star of the path it names under a principal solution. The
classes need not be keyed by the first slot (`SiteChain.KeyedBy`): a composite's are not, since one
star of `f` may face several stars of `g` (VDT report l. 215: id_2's output meets both guards of
η_2). With choice, by cases on validity. -/
theorem exists_execution_of_choices (hMGU : HMGU) (Lcut : StableSite → Prop) (hn : 0 < C.n)
    {M : Nat} (ch : Nat → Nat → Nat) (valid : Nat → Prop)
    (hvalid : ∀ m, valid m → m < M ∧ C.Choice (ch m) ∧ ∃ θ, C.ChainSolves θ (ch m))
    (hsep : ∀ m m', valid m → valid m' → (∀ i, i < C.n → ch m i = ch m' i) → m = m')
    (hcover : ∀ δ : LinkDiagram X DualD, δ.CorrectSaturated →
      ∃ m, valid m ∧ ∀ v, δ.map.vertex v = ch m (C.slot (δ.map.vertex v))) :
    ∃ E, IsExecution DualD Lcut X E := by
  have hfam : ∀ i : Fin M, ∃ x : Option (Σ δ : LinkDiagram X DualD,
      ScopedEquation.PrincipalFamilySolution δ.equation),
      (∀ y, x = some y → y.1.CorrectSaturated ∧
        ∀ v, y.1.map.vertex v = ch i.val (C.slot (y.1.map.vertex v))) ∧
      (x.isSome = true ↔ valid i.val) := by
    intro i
    by_cases hi : valid i.val
    · obtain ⟨-, hc, θ, hθ⟩ := hvalid i.val hi
      obtain ⟨δ, hδ, hv⟩ := C.exists_chainDiagram hn hc hθ
      obtain ⟨u⟩ := ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
        (hMGU δ.graph.vertexCount) δ.graph.edgeCount δ.equation hδ.1
      refine ⟨some ⟨δ, u⟩, fun y hy => ?_, ⟨fun _ => hi, fun _ => rfl⟩⟩
      cases hy
      exact ⟨hδ, hv⟩
    · refine ⟨none, fun y hy => ?_, ⟨fun h => ?_, fun h => absurd h hi⟩⟩
      · cases hy
      · cases h
  obtain ⟨F, hF⟩ := exists_fin_family hfam
  let E : RawConstellation signature := fun k =>
    if h : k < M then (F ⟨k, h⟩).map (fun y => y.1.outputStar y.2 Lcut) else none
  have hlt : ∀ o : E.Occurrence, o.val < M := fun o => by
    have h := o.property
    by_cases hk : o.val < M
    · exact hk
    · have h' : E o.val = none := dite_eq_right hk
      rw [h'] at h
      cases h
  have hsome : ∀ o : E.Occurrence, (F ⟨o.val, hlt o⟩).isSome = true := fun o => by
    have h := o.property
    have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
      dite_eq_left (hlt o)
    rw [h', Option.isSome_map] at h
    exact h
  let rep : E.Occurrence → LinkDiagram X DualD := fun o => ((F ⟨o.val, hlt o⟩).get (hsome o)).1
  have hrep : ∀ o, (rep o).CorrectSaturated ∧
      ∀ v, (rep o).map.vertex v = ch o.val (C.slot ((rep o).map.vertex v)) := fun o =>
    (hF ⟨o.val, hlt o⟩).1 _ (Option.some_get (hsome o)).symm
  have hval : ∀ o : E.Occurrence, valid o.val := fun o => (hF ⟨o.val, hlt o⟩).2.mp (hsome o)
  refine ⟨E, rep, fun o => (hrep o).1, fun o o' hoo => ?_, fun δ hδ => ?_, fun o => ?_⟩
  · refine Subtype.ext (hsep _ _ (hval o) (hval o') fun i hi => ?_)
    obtain ⟨line, h₁, -⟩ := C.exists_line (hrep o).1.2
    obtain ⟨line', h₁', -⟩ := C.exists_line (hrep o').1.2
    have hss := C.sameSlots_of_isoRel (hrep o').1.2 hoo (line i) (line' i)
      (by rw [h₁ i hi, h₁' i hi])
    have e₁ := (hrep o).2 (line i)
    have e₂ := (hrep o').2 (line' i)
    rw [h₁ i hi] at e₁
    rw [h₁' i hi] at e₂
    rw [← e₁, ← e₂]
    exact hss
  · obtain ⟨m, hm, hvm⟩ := hcover δ hδ
    have hmM := (hvalid m hm).1
    have hsk : (F ⟨m, hmM⟩).isSome = true := (hF ⟨m, hmM⟩).2.mpr hm
    have hEk : (E m).isSome = true := by
      have h' : E m = (F ⟨m, hmM⟩).map (fun y => y.1.outputStar y.2 Lcut) := dite_eq_left hmM
      rw [h', Option.isSome_map]
      exact hsk
    let o : E.Occurrence := ⟨m, hEk⟩
    refine ⟨o, C.isoRel_of_sameSlots hδ.2 (hrep o).1.2 fun w w' hww' => ?_⟩
    rw [hvm w, (hrep o).2 w', hww']
  · refine ⟨((F ⟨o.val, hlt o⟩).get (hsome o)).2, ?_⟩
    have hE : E o.val = some ((rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut) := by
      have h' : E o.val = (F ⟨o.val, hlt o⟩).map (fun y => y.1.outputStar y.2 Lcut) :=
        dite_eq_left (hlt o)
      rw [h', option_map_eq_some_get _ _ (hsome o)]
    have hs : E.starAt o = (rep o).outputStar ((F ⟨o.val, hlt o⟩).get (hsome o)).2 Lcut :=
      Option.get_of_eq_some o.property hE
    rw [hs]
    exact RawStar.Variant.refl _

/-- **Every execution has finite support, for classes indexed by choices** (support; ledger
S0.exec; moved here from `CaseTyped.Composition` after the review of #496, beside
`SiteChain.supportBelow_of_execution`): an execution's stars inject, through their representatives'
choices, into the valid indices, which are below `M`. With choice (`supportBelow_of_keys`). -/
theorem supportBelow_of_choices {M : Nat} (ch : Nat → Nat → Nat) (valid : Nat → Prop)
    (hvalid : ∀ m, valid m → m < M)
    (hcover : ∀ δ : LinkDiagram X DualD, δ.CorrectSaturated →
      ∃ m, valid m ∧ ∀ v, δ.map.vertex v = ch m (C.slot (δ.map.vertex v)))
    {Lcut : StableSite → Prop} {E : RawConstellation signature}
    (hE : IsExecution DualD Lcut X E) : ∃ N, E.SupportBelow N := by
  obtain ⟨rep, hcs, hiso, -, -⟩ := hE
  refine supportBelow_of_keys (M := M)
    (fun o m => valid m ∧ ∀ v, (rep o).map.vertex v = ch m (C.slot ((rep o).map.vertex v)))
    (fun o => ?_) (fun o o' m ⟨_, hv⟩ ⟨_, hv'⟩ => ?_)
  · obtain ⟨m, hm, hv⟩ := hcover (rep o) (hcs o)
    exact ⟨m, hvalid m hm, hm, hv⟩
  · exact hiso o o' (C.isoRel_of_sameSlots (hcs o).2 (hcs o').2 fun w w' hww' => by
      rw [hv w, hv' w', hww'])

/-- **Every execution is typed** (support; ledger S0.universe), for a sorted site chain: each star
is a variant of an output star (`outputStar_starTyped`, `StarTyped.variant`). -/
theorem typed_of_execution {L : Location S} {Lcut : StableSite → Prop} (SC : C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    {E : RawConstellation signature} (hE : IsExecution DualD Lcut X E) : Typed S L E := by
  obtain ⟨rep, hcs, -, -, hvar⟩ := hE
  intro k s hk
  have hk' : (E k).isSome = true := by rw [hk]; rfl
  obtain ⟨u, hu⟩ := hvar ⟨k, hk'⟩
  have hs : E.starAt ⟨k, hk'⟩ = s := Option.get_of_eq_some hk' hk
  rw [hs] at hu
  exact (C.outputStar_starTyped SC O K hinh (hcs _) u).variant hu.symm

/-- **Every execution is in the members' universe** (support; ledger S0.universe): typed, with
finite support. -/
theorem memberUniverse_of_execution {L : Location S} {Lcut : StableSite → Prop}
    (SC : C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    {M : Nat} (hM : X.SupportBelow M) {key : Nat → Nat → Nat} (hkey : C.KeyedBy key)
    {E : RawConstellation signature} (hE : IsExecution DualD Lcut X E) : MemberUniverse L E :=
  ⟨C.typed_of_execution SC O K hinh hE, C.supportBelow_of_execution hM hkey hE⟩

end SiteChain

end TranscendentalSyntax.MLL.CaseTyped
