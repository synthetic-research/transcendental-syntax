import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: pairing by execution, and the laws of the product (TFb's R7)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is TFb's R7 as the review of #511, item 6, sets
it: "construct pairing of independently supplied case-defined f,g by actual execution, establish
compatible branch-pair occurrence correspondence, closure, witness independence, β/η and the
product universal property in #498's bundled quotient"; the universal property is
`CaseTyped.ProductUniversal`'s. The pairing `⟨f, g⟩ : A → B × C` of two case-defined arrows
`f : A → B` and `g : A → C`, supplied independently, is an actual execution of supplied syntax:
the copy `Diag_A`, then `f × g`, the joint refinement of the executed `f ∘ π₁` and `g ∘ π₂`. Every
result about executions holds for every execution, whatever its representatives, principal
unifiers and solutions; existence is under explicit `HMGU`, in statements of its own.

**What it proves.**
- *`f × g`, supplied* (`ProdOf`): an execution `G₁` of `f ∘ π₁`, one `G₂` of `g ∘ π₂`, and a joint
  refinement of the two, as `ProdTwice` is for `f × f` (`prodOf_self_iff`). For R_c-shaped
  `f : A → B` and `g : A → C` with a star each, an `f × g` exists under `HMGU` (`exists_prodOf`),
  and every one has the shape of an arrow from `(5, [])` to `(1, [])`, is typed at
  `{(5, []) : A × A, (1, []) : B × C}` (`prodOfLoc`) with finite support, has disjoint guards, and
  relates `pair(c, d)` to `pair(e₁, e₂)` exactly when `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`
  (`prodOf_execution`). Its occurrences are in bijection with all the ordered pairs of a star of
  `f` and a star of `g`, each occurrence's relation the pair's independent product
  (`prodOf_bijection`, `ProdStarRel`): #511's `prodTwice_bijection`, for two arrows. Under it, the
  joint refinement of two operands of their own locations and sorts, with the output sort
  `τ₁ × τ₂` (`jointStar_typed_of_ctx_two`, `starJointRel_jointStar_iff_two`,
  `jointRefinement_star_two`, `jointRefinement_jointRel_iff_two`, `jointRefinement_universe_two`):
  `CaseTyped.ProductExecutions`' lemmas for one location, with two.
- *The pairing, by execution* (`PairingExecution`): `E` is an execution of the cut of the supplied
  `Diag_A`, `[+(0)(x), −(4)(pair(x, x))]`, against an `f × g`, wired from `(4, [])` to `(5, [])`;
  the cut's atom is immaterial (`pairingExecution_cutAtom`). The cut is
  `CaseTyped.ProductExecutions`' `diagInCut`, with the output at `(1, [])` of any sort: a sorted
  hub chain (`pairingCutChain`, `pairingCutSorted`, `jointShape_typed_pairingCut`) whose classes
  have the shape of an arrow (`pairingCut_starShape`) and relate `x` to `w` exactly when `x` is a
  value of `A` and `(pair(x, x), w)` is a tuple of their star of `F`
  (`pairingCut_starJointRel_iff`). It has an execution under `HMGU`
  (`pairingCut_exists_execution`); every execution is keyed, star by star, by the stars of `F`
  whose guard meets the diagonal (`pairingCut_execution_keys`), and is a typed,
  finite arrow with disjoint guards whose relation is `F`'s on the diagonal
  (`pairingCut_execution`).
- *Existence*, under `HMGU`: an `f × g`, and, for every `f × g`, an execution of its cut against
  `Diag_A`, so a pairing execution (`pairing_exists_execution`; at the fixed typing,
  `exists_pairingExecution`). `HMGU` enters in these statements only.
- *Every pairing execution* is an arrow from `(0, [])` to `(1, [])`, typed at the arrows' location
  of `⊢ A^⊥, B × C` with finite support, with disjoint guards, relating `x` to `pair(e₁, e₂)`
  exactly when `(x, e₁) ∈ R_f` and `(x, e₂) ∈ R_g` (`pairing_execution`).
- *The compatible branch-pair occurrence correspondence* (`pairing_bijection`): for every `f × g`
  and every execution of its cut against `Diag_A`, a bijection of the execution's occurrences with
  the ordered pairs `(k, l)` of a star of `f` and a star of `g` that are compatible, their joint
  relation `PairStarRel` having a tuple: their guards meet at a closed value of `A`. Each
  occurrence's relation is its pair's joint relation, and its pair is the only one with that
  relation. The pairs of `f × g` that are not compatible have no occurrence: the diagonal keeps the
  compatible ones only.
- *Closure* (at `genSignature`). For R_c-shaped members `f` and `g`, every pairing execution is an
  R_c-shaped member of `⊢ A^⊥, B × C` with the relation above (`pairing_rcShaped_member`). For
  case-defined `f` and `g` it is itself a case-defined arrow, with relation
  `{(x, pair(f x, g x))}` (`pairing_caseArrow`): literally determinate, not only `≃_c` to a
  determinate arrow, so #492's `freshNormal` is not needed. Determinacy is read star by star: the
  output's variables of each star lie in its input (`OutputVarsInInput`, kept by variants,
  `OutputVarsInInput.variant`), from the stars of `f` and `g` through the lines of the projections'
  cuts (`HubChain.Line.outputVarsInInput`, `projCut_outputVarsInInput`), the joint refinement
  (`outputVarsInInput_jointStar`, `prodOf_outputVarsInInput`, with `hasVar_pairTerm`) and the
  diagonal cut (`pairingCut_outputVarsInInput`); then `determinate_iff_outputs`.
- *Witness independence* (`pairing_congr`; at the fixed typing, `pairing_congr_arrowTyping`): for
  case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing execution of `f` and `g`, for every
  `f × g`, is `≃_c` to every pairing execution of `f'` and `g'`. With `f' = f` and `g' = g`, any
  two pairing executions are `≃_c`. Through D1-b (`equivC_iff_arrowRel`): their relations agree.
- *The projections* from `B × C` at the arrows' placement (`projArrow`, the supplied
  `projFirstStar` and `projSecondStar` there, `projArrow_false`, `projArrow_true`, with
  `projArrow_apply`, `projSort`, `projArrowCtx` and `projArrow_typed`) are case-defined arrows
  `B × C → B` and `B × C → C` (`caseArrow_projArrow`, `caseArrow_projArrow_false`,
  `caseArrow_projArrow_true`), relating `pair(b, c)` to `b`, and to `c` (`arrowRel_projArrow`).
- *β, for every execution* (`pairing_beta`): for case-defined `f : A → B` and `g : A → C` at the
  fixed typing (`arrowTyping`), every composite by execution (`CompositeExecution`) of every
  pairing execution with `π₁` is `≃_c` to `f`, and with `π₂` to `g`.
- *η, for every execution* (`pairing_eta`): for a case-defined `h : A → B × C`, every pairing
  execution of any composite of `h` with `π₁` and any composite of `h` with `π₂` is `≃_c` to `h`.
- *The laws are not vacuous* (`pairingLaws_executions`): under `HMGU`, every pairing execution has
  composites with both projections, and `h` has composites with both and a pairing of them. *η's
  existence is universal in the supplied composites* (`exists_pairingExecution_of_composites`,
  `pairingEta_executions`; the review of #519, item 4): under `HMGU`, every composite of `h` with
  `π₁` and every composite of `h` with `π₂` have an `E₁ × E₂`, an execution of its cut against
  `Diag_A` for every one, and so a pairing execution; and `h` has such composites.

**Source contract.** The #58 records by comment id, and the reports of the Gate 0 notes, cited by
the plan's labels (§0).
- TFb's record 7230026267, §2: ll. 57–58, "The universal properties: product, coproduct, terminal
  1. Existence is by membership, and uniqueness by separation."; l. 59, "The constructions
  themselves (projections, pairing, injections, copairing, !) are written down as syntax, so they
  are supplied."; l. 63, "β by execution: π_i∘⟨f₁, f₂⟩ ≃_c f_i. This is ~ps only when f_i's guards
  are already the common refinement."; l. 65, "η by the repaired η-ref". TFb's report, ll.
  165–168, R7, as `CaseTyped.Execution` cites it.
- DT's report: l. 273, "f×f is the joint refinement of the executed f∘π₁ and f∘π₂ (TFb R7), which
  is supplied"; l. 58, "Diag_B∘f and (f×f)∘Diag_A are analogous, with outputs pair(t_k, t_k) and
  pair(t_k, t̃_k)". The DT/GC record 7236434619: §3, ll. 98–101, "Still supplied: δ, ε and Diag,
  written as syntax; f⅋f and the joint refinement f×f; the wiring"; §2, ll. 85–86, on members
  under GC's `Ex_sl`: "× is monoidal, not a product: |Hom(1, 2×2)| = 15 ≠ 3²", and "The comonoid
  morphisms are exactly the functions, and they form M_c^gen".
- VDT's report, l. 220: "the joint refinement needs one output per star", which arrows have.
- The review of #511, item 6, quoted above, with "FinSet is an independent reference, not a
  substitute for operational pairing" and "No Markov-category, unrestricted raw copy/discard, or
  higher-type claim"; the review of #507, §6: "R7 pairing β/η and the product UP for the bundled
  case-defined category (#498), with actual execution existence. … Keep the distinction between
  derived observational structure and supplied copying/product syntax. No HMGU discharge
  claimed."

**What is not claimed.**
- An `HMGU` discharge. Existence is under `HMGU`, an explicit hypothesis, in `exists_prodOf`,
  `pairingCut_exists_execution`, `pairing_exists_execution`, `exists_pairingExecution`,
  `pairingLaws_executions`, `exists_pairingExecution_of_composites` and `pairingEta_executions`
  only; every other statement quantifies over the executions there are. β and η take no `HMGU`.
- β up to `~ps`, or the pairing as one constellation: β is `≃_c` (TFb's l. 63: `~ps` only when the
  guards are already the common refinement), and what the pairing determines is its class.
- That `×` is a product among members. A member's relation need not be a function, and among
  members under `Ex_sl`, `×` is monoidal, not a product (the DT/GC record, l. 85). The pairing of
  two R_c-shaped members is a member (`pairing_rcShaped_member`), but the laws and the universal
  property are for case-defined arrows, the functions (l. 86).
- A monoidal or Markov-category structure: `f × g` serves the pairing here; its functoriality, the
  monoidal coherences and copying beyond D-5's laws (`CaseTyped.ProductCopyLaw`) are not proved
  here. Nor coproducts, the terminal object, the injections, copairing or `!`, which TFb's R7 also
  lists.
- Anything beyond the generated types: closure, witness independence, β and η are at
  `genSignature`; the execution lemmas hold over any signature with a sort oracle, a sort code and
  inhabited sorts.
- The `⅋` form: `(f ⅋ g) ∘ δ_A` through `copyStar` puts `B` and `C` at two leaves, not `B × C` at
  one, and is not built.

**Choices made here.**
- *The `×` form.* The brief's "the copy δ_A, then f and g on the two copies" is read through the
  supplied `Diag_A` (`diagStar`) and the joint refinement, which put `B × C` at the one output leaf
  `(1, [])` of `⊢ A^⊥, B × C`, where `M_c^gen`'s arrows sit; `copyStar`'s `⅋` form would put `B`
  and `C` at two leaves.
- *No relocation.* `f` and `g` keep their sites: the two projections' cuts, executed apart, and
  the joint refinement's scopes keep the copies apart, as `ProdTwice` does for `f × f`. The brief's
  "relocated" is read as that separation.
- *The sites.* `f × g` from `(5, [])` to `(1, [])`, through the projections' hub at `(6, [])`;
  `Diag_A`'s output at `(4, [])`, wired to `(5, [])`; the pairing from `(0, [])` to `(1, [])`, the
  arrows' placement, as are the projections (`projArrow`) and the composites of β and η, cut at
  the atom `1`.
- *Compatibility is relational*: two stars are compatible when their joint relation has a tuple.
  The correspondences are characterised by relations, each occurrence's pair the only one with its
  relation, rather than by syntactic keys.
- *Witness independence and η through D1-b*: both compare relations, by `equivC_iff_arrowRel` and
  its form at the fixed typing, `equivC_iff_arrowRel_arrowTyping`; η reads `R_h`'s outputs as
  pairs of values (`isValue_prod_inv`).

**Choice.** `Classical.choice` enters through executions: `WiredCutExecution` uses it through R00's
`freezeRay` (`CaseTyped.Execution`), and so do `ProdOf` and `PairingExecution`, which mention it;
through the keys of executions, taken by `Classical.choose` (`HubChain.execution_keys`,
`projCut_execution_keys`); through `CompositeExecution` (`SiteRelocation.relocate`), D1-b
(`equivC_iff_arrowRel`) and IC6 (`arrowSequent_iff_exhaustiveAt`). Its users here: `ProdOf`,
`prodOf_self_iff`, `PairingExecution`, `pairingExecution_cutAtom`, `jointRefinement_universe_two`,
`pairingCutChain`, `pairingCutSorted`, `pairingCut_starShape`, `pairingCut_starJointRel_iff`,
`pairingCut_exists_execution`, `pairingCut_execution_keys`, `pairingCut_execution`,
`exists_prodOf`, `prodOf_execution`, `pairing_exists_execution`, `pairing_execution`,
`pairing_bijection`, `prodOf_bijection`, `HubChain.Line.outputVarsInInput`,
`projCut_outputVarsInInput`, `prodOf_outputVarsInInput`, `pairingCut_outputVarsInInput`,
`pairing_rcShaped_member`, `pairing_caseArrow`, `pairing_congr`, `caseArrow_projArrow`,
`caseArrow_projArrow_false`, `caseArrow_projArrow_true`, `pairing_caseArrow_arrowTyping`,
`pairing_congr_arrowTyping`, `exists_pairingExecution`, `pairing_beta`, `pairing_eta`,
`pairingLaws_executions`, `exists_pairingExecution_of_composites` and `pairingEta_executions`.
Choice-free: `jointStar_typed_of_ctx_two`,
`starJointRel_jointStar_iff_two`, `jointRefinement_star_two`, `jointRefinement_jointRel_iff_two`,
`prodOfLoc`, `jointShape_typed_pairingCut`, `PairStarRel`, `ProdStarRel`, `hasVar_pairTerm`,
`OutputVarsInInput`, `OutputVarsInInput.variant`, `outputVarsInInput_jointStar`, `projArrow`,
`projArrow_false`, `projArrow_true`, `projSort`, `projArrowCtx`, `projArrow_apply`,
`projArrow_typed` and `arrowRel_projArrow`.

**Ledger** (plan §4). Scope: base. A support row's item is the first id of its docstring's tag.
- Supplied here: `ProdOf` (S1.syntax): R7's product syntax for two arrows. The copy stays
  `CaseTyped.Execution`'s `diagStar`, and the projections its `projFirstStar` and
  `projSecondStar`.
- Generated here:
  - `pairing_rcShaped_member`, `pairing_caseArrow`, `pairing_congr`,
    `pairing_caseArrow_arrowTyping`, `pairing_congr_arrowTyping`, `pairing_beta` and `pairing_eta`
    (G1.comp, given S0.*, S1.syntax and S1.wire);
  - `exists_pairingExecution`, `pairingLaws_executions`, `exists_pairingExecution_of_composites`
    and `pairingEta_executions` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
  - `caseArrow_projArrow` (G1.comp, given S0.* and S1.syntax).
- Support, proved:
  - `PairingExecution`, `pairingExecution_cutAtom`, `pairingCutChain`,
    `pairingCut_exists_execution`, `pairingCut_execution_keys`, `pairingCut_execution`,
    `pairing_execution`, `pairing_bijection`, `prodOf_bijection`, `projCut_outputVarsInInput` and
    `pairingCut_outputVarsInInput` (S0.exec), and `HubChain.Line.outputVarsInInput`, on
    `HubChain.Line`'s row (S0.exec);
  - `starJointRel_jointStar_iff_two`, `jointRefinement_star_two`,
    `jointRefinement_jointRel_iff_two`, `pairingCut_starShape`, `pairingCut_starJointRel_iff`,
    `prodOf_execution`, `PairStarRel`, `ProdStarRel`, `OutputVarsInInput`,
    `OutputVarsInInput.variant`, `outputVarsInInput_jointStar`, `prodOf_outputVarsInInput` and
    `arrowRel_projArrow` (S0.sequent);
  - `jointStar_typed_of_ctx_two`, `jointRefinement_universe_two`, `jointShape_typed_pairingCut`,
    `pairingCutSorted`, `projArrowCtx` and `projArrow_typed` (S0.universe);
  - `prodOf_self_iff`, `exists_prodOf`, `pairing_exists_execution`, `projArrow`, `projArrow_false`,
    `projArrow_true` and `projArrow_apply` (S1.syntax);
  - `caseArrow_projArrow_false` and `caseArrow_projArrow_true` (G1.comp);
  - `prodOfLoc` (S0.interface), `projSort` (S0.sorts) and `hasVar_pairTerm` (L.encoding).

**Imports.** `CaseTyped.ProductExecutions`, for the projections' cuts (`projCut`, `projChain`,
`projHub`, `projCut_exists_execution`, `projCut_execution_keys`, `projCut_execution`), the joint
refinement (`jointAt`, `exists_jointRefinement`, `jointRefinement_star`,
`jointRefinement_universe`, `starJointRel_jointStar_iff`), the diagonal cut (`diagInCut`) and
`upArrow_of_jointShape`, `ArrowShape.of_jointShape` and `eq_of_starJointRel_of_splits`; through it
`CaseTyped.HubChains` (`HubChain.exists_execution`, `HubChain.execution_keys`,
`memberUniverse_of_execution`, `upCut_supportBelow`, `splitsWellShaped_of_inputs`,
`twoRayStar_isSome`). `CaseTyped.LiteralCopyLaw`, for `determinate_iff_outputs`.
`CaseTyped.ArrowCategory`, for the fixed typing (`arrowTyping`, `composite_arrowTyping`,
`exists_composite_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`, `valueFunction_arrowRel`);
through it D1-b (`equivC_iff_arrowRel`), IC6 (`arrowSequent_iff_exhaustiveAt`,
`exhaustiveAt_iff_arrowRel`), `isValue_of_arrowRel`, `exists_occurs_of_rcShaped`,
`rcShaped_of_arrowShape` and `pairTerm_inj`. `CaseTyped.Exactness`, for `isValue_prod_inv` and
`isValue_pair_inv`. No calibration module is imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The supplied syntax: `f × g`, and the pairing by execution -/

/-- **`F` is `f × g`** (supplied; ledger S1.syntax; DT report l. 273: "f×f is the joint refinement
of the executed f∘π₁ and f∘π₂ (TFb R7), which is supplied"; TFb record 7230026267 §2, l. 59: "The
constructions themselves (projections, pairing, injections, copairing, !) are written down as
syntax, so they are supplied"): a joint refinement, from `p` to `o'`, of an execution of `f ∘ π₁`
and one of `g ∘ π₂` (B21's wired cut), each cutting the projection's output `w`, where the cut
formula `A` sits, against the arrow's input `w'`; `o₁` and `o₂` are `f`'s and `g`'s outputs.
`ProdTwice` with two arrows: `ProdOf A p w w' o o o' f f F` is `ProdTwice A p w w' o o' f F`
(`prodOf_self_iff`). As there, `f` and `g` keep their sites, and the joint refinement keeps their
variables apart by scopes; no relocation enters. -/
def ProdOf (A : Formula) (p : StableSite) (w w' : SequentVertex) (o₁ o₂ o' : StableSite)
    (f g F : RawConstellation signature) : Prop :=
  ∃ G₁ G₂, WiredCutExecution A w w' (projFirstStar p (.address w)) f G₁ ∧
    WiredCutExecution A w w' (projSecondStar p (.address w)) g G₂ ∧
    IsJointRefinement p o₁ o₂ o' G₁ G₂ F

/-- **`f × f` is `ProdTwice`** (support; ledger S1.syntax), by definition. Its proof is `Iff.rfl`;
`Classical.choice` enters through the executions both sides mention. -/
theorem prodOf_self_iff {A : Formula} {p : StableSite} {w w' : SequentVertex}
    {o o' : StableSite} {f F : RawConstellation signature} :
    ProdOf A p w w' o o o' f f F ↔ ProdTwice A p w w' o o' f F :=
  Iff.rfl

/-- **`E` is an execution of the pairing `⟨f, g⟩`** (support; ledger S0.exec; TFb's R7, TFb
report l. 168; the review of #511, item 6: "construct pairing of independently supplied
case-defined f,g by actual execution"): for some `f × g` from `(5, [])` to `(1, [])`
(`ProdOf`, `f` and `g` at the arrows' placement, their projections from `(5, [])` to `(6, [])`,
each cut against the arrow's input `(0, [])`), `E` executes the wired cut of the copy
`Diag_A = [+(0)(x), −(4)(pair(x, x))]`, from `(0, [])` to `(4, [])`, against `f × g`, at
`(4, [])` and `(5, [])` (B21, `WiredCutExecution`): `⟨f, g⟩ = (f × g) ∘ Diag_A`. Every cut is
written with the atom `a`; R00's wiring reads only the cut formula's leaves, so the atom is
immaterial (`pairingExecution_cutAtom`). The pairing lands at the arrows' placement of
`⊢ A^⊥, B × C`: its input `(0, [])` and its output `(1, [])`. -/
def PairingExecution (a : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F ∧
    WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E

/-- **The atom of the pairing's cuts is immaterial** (support; ledger S0.exec): R00's wiring and
the cut sites read the cut formula's leaves only, so the two are equal by definition, as for
composites (`compositeExecution_cutAtom`). -/
theorem pairingExecution_cutAtom (a a' : Nat) (f g E : RawConstellation signature) :
    PairingExecution a f g E ↔ PairingExecution a' f g E :=
  Iff.rfl

/-! ## The joint refinement of two operands, each with its own output sort

`CaseTyped.ProductExecutions` reads the joint refinement of two operands at one location, as
`f × f` needs. Here the operands are typed at two locations, with outputs `o₁ : τ₁` and
`o₂ : τ₂`, and the joint output at `o' : τ₁ × τ₂`, as `f × g` needs. The proofs are those of
`starJointRel_jointStar_iff`, `jointRefinement_star`, `jointRefinement_jointRel_iff` and
`jointRefinement_universe`, each operand read at its own location. -/

section JointTwo

variable {π₁ π₂ : Term signature} {i o₁ o₂ o' : StableSite}

/-- **A joint star of typed guards and outputs is typed, two output sorts** (support; ledger
S0.universe): its guard in `T_σ`, its pair of outputs in `T_{τ₁ × τ₂}`. -/
theorem jointStar_typed_of_ctx_two {L : Location S} {σ τ₁ τ₂ : CaseSort S.Base} (hip : L.sites i)
    (hσi : L.sortAt i = some σ) (ho' : L.sites o') (hτo' : L.sortAt o' = some (.prod τ₁ τ₂))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {t₁ t₂ : Term signature}
    {Γ₁ Γ₂ Γ' : SortCtx S} (hπ₁ : InT S Γ₁ σ π₁) (ht₁ : InT S Γ₁ τ₁ t₁) (ht₂ : InT S Γ₂ τ₂ t₂)
    (h₁ : ∀ y s, Γ₁ y = some s → InT S Γ' s (jointAt u 0 y))
    (h₂ : ∀ y s, Γ₂ y = some s → InT S Γ' s (jointAt u 1 y)) :
    ∀ j, RayTyped S L Γ' ((jointStar i o' u t₁ t₂).2 j) := by
  intro j
  rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he]
  · exact .inl ⟨true, i, _, rfl, hip, .inl ⟨σ, hσi, InTWith.subst hπ₁ fun x s hx => h₁ x s hx.1⟩⟩
  · exact .inl ⟨false, o', _, rfl, ho', .inl ⟨.prod τ₁ τ₂, hτo',
      .pair (InTWith.subst ht₁ fun x s hx => h₁ x s hx.1)
        (InTWith.subst ht₂ fun x s hx => h₂ x s hx.1)⟩⟩

/-- **The joint tuples of a joint star, two output sorts** (support; ledger S0.sequent; TFb's
R7, TFb report l. 168): `(x, pair(e₁, e₂))` exactly when `(x, e₁)` is a tuple of the first arrow
star, at its location, and `(x, e₂)` of the second, at its own, for every principal unifier of
their guards; `starJointRel_jointStar_iff`'s proof, each operand at its location. -/
theorem starJointRel_jointStar_iff_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) {σ τ₁ τ₂ : CaseSort S.Base} {L₁ L₁' L₂ : Location S}
    (hσ₁ : L₁.sortAt i = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁) (hσ₁' : L₁'.sortAt i = some σ)
    (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hi₂ : L₂.sites i) (hσ₂ : L₂.sortAt i = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {s₁ s₂ : RawStar signature}
    {t₁ t₂ : Term signature} (ha₁ : IsArrowStar i o₁ s₁ π₁ t₁) (ha₂ : IsArrowStar i o₂ s₂ π₂ t₂)
    (hT₁ : StarTyped S L₁ s₁) (hT₂ : StarTyped S L₁' s₂) (v : Nat → Term signature) :
    StarJointRel S L₂ i [o'] (jointStar i o' u t₁ t₂) v ↔
      ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧ StarJointRel S L₁ i [o₁] s₁ (pairValues (v 0) e₁) ∧
        StarJointRel S L₁' i [o₂] s₂ (pairValues (v 0) e₂) := by
  obtain ⟨Γ₁, hΓ₁⟩ := hT₁
  obtain ⟨Γ₂, hΓ₂⟩ := hT₂
  have typ₁ : ∀ {s : RawStar signature} {π t : Term signature} {Γ : SortCtx S},
      IsArrowStar i o₁ s π t → (∀ j, RayTyped S L₁ Γ (s.2 j)) → InT S Γ σ π ∧ InT S Γ τ₁ t :=
    fun {s π t Γ} ⟨p, q, hp, hq, _⟩ hΓ =>
      ⟨inT_of_rayTyped hσ₁ (hp ▸ hΓ p), inT_of_rayTyped hτ₁ (hq ▸ hΓ q)⟩
  have typ₂ : ∀ {s : RawStar signature} {π t : Term signature} {Γ : SortCtx S},
      IsArrowStar i o₂ s π t → (∀ j, RayTyped S L₁' Γ (s.2 j)) → InT S Γ σ π ∧ InT S Γ τ₂ t :=
    fun {s π t Γ} ⟨p, q, hp, hq, _⟩ hΓ =>
      ⟨inT_of_rayTyped hσ₁' (hp ▸ hΓ p), inT_of_rayTyped hτ₁' (hq ▸ hΓ q)⟩
  constructor
  · rintro ⟨Γ, hΓ, ξ, hξ, hin, hout⟩
    have e₀ := hin ⟨0, show 0 < 2 by decide⟩ _ (jointStar_ray_zero u t₁ t₂)
    have e₁ := hout 0 (show 0 < 1 by decide) ⟨1, show 1 < 2 by decide⟩ _ (jointStar_ray_one u t₁ t₂)
    rw [subst_pairTerm] at e₁
    have hT0 : InT S Γ σ (Term.subst (jointAt u 0) π₁) := by
      have h := hΓ ⟨0, show 0 < 2 by decide⟩
      rw [jointStar_ray_zero] at h
      exact inT_of_rayTyped hσ₂ h
    have hT1 : InT S Γ (.prod τ₁ τ₂) (pairTerm (Term.subst (jointAt u 0) t₁)
        (Term.subst (jointAt u 1) t₂)) := by
      have h := hΓ ⟨1, show 1 < 2 by decide⟩
      rw [jointStar_ray_one] at h
      exact inT_of_rayTyped hτ₂ h
    obtain ⟨hT1a, hT1b⟩ := InTWith.prod_pairTerm_inv hT1
    refine ⟨Term.subst ξ (Term.subst (jointAt u 0) t₁), Term.subst ξ (Term.subst (jointAt u 1) t₂),
      e₁.symm, (starJointRel_arrowStar_iff ha₁ _).mpr ⟨restrictCtx Γ₁ s₁,
        RayTyped.restrictCtx hΓ₁, O.sortedGrounding (restrictCtx Γ₁ s₁)
          (fun y => Term.subst ξ (jointAt u 0 y)),
        O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ₁ hx) _, ?_,
        ?_⟩, (starJointRel_arrowStar_iff ha₂ _).mpr ⟨restrictCtx Γ₂ s₂,
        RayTyped.restrictCtx hΓ₂, O.sortedGrounding (restrictCtx Γ₂ s₂)
          (fun y => Term.subst ξ (jointAt u 1 y)),
        O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ₂ hx) _, ?_,
        ?_⟩⟩
    · have hπ₁' : InT S (restrictCtx Γ₁ s₁) σ π₁ := by
        obtain ⟨p, -, hp, -, -⟩ := ha₁
        exact inT_of_rayTyped hσ₁ (hp ▸ RayTyped.restrictCtx hΓ₁ p)
      rw [O.subst_sortedGrounding_of_isValue hπ₁' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT0), ← SourceDualDescent.subst_subst]
      exact e₀
    · have ht₁' : InT S (restrictCtx Γ₁ s₁) τ₁ t₁ := by
        obtain ⟨-, q, -, hq, -⟩ := ha₁
        exact inT_of_rayTyped hτ₁ (hq ▸ RayTyped.restrictCtx hΓ₁ q)
      rw [O.subst_sortedGrounding_of_isValue ht₁' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT1a), ← SourceDualDescent.subst_subst]
      rfl
    · have hπ₂' : InT S (restrictCtx Γ₂ s₂) σ π₂ := by
        obtain ⟨p, -, hp, -, -⟩ := ha₂
        exact inT_of_rayTyped hσ₁' (hp ▸ RayTyped.restrictCtx hΓ₂ p)
      have hval : Term.subst (fun y => Term.subst ξ (jointAt u 1 y)) π₂ = v 0 := by
        rw [← SourceDualDescent.subst_subst, ← jointAt_solves u]
        exact e₀
      rw [O.subst_sortedGrounding_of_isValue hπ₂' (by
          rw [hval, ← e₀]
          exact isValue_subst_of_closedSorted hξ hT0), hval]
      rfl
    · have ht₂' : InT S (restrictCtx Γ₂ s₂) τ₂ t₂ := by
        obtain ⟨-, q, -, hq, -⟩ := ha₂
        exact inT_of_rayTyped hτ₁' (hq ▸ RayTyped.restrictCtx hΓ₂ q)
      rw [O.subst_sortedGrounding_of_isValue ht₂' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT1b), ← SourceDualDescent.subst_subst]
      rfl
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    obtain ⟨Γ₁', hΓ₁', α₁, hα₁, hπα₁, htα₁⟩ := (starJointRel_arrowStar_iff ha₁ _).mp h₁
    obtain ⟨Γ₂', hΓ₂', α₂, hα₂, hπα₂, htα₂⟩ := (starJointRel_arrowStar_iff ha₂ _).mp h₂
    have hπα₁ : Term.subst α₁ π₁ = v 0 := hπα₁
    have htα₁ : Term.subst α₁ t₁ = e₁ := htα₁
    have hπα₂ : Term.subst α₂ π₂ = v 0 := hπα₂
    have htα₂ : Term.subst α₂ t₂ = e₂ := htα₂
    obtain ⟨hπ₁', ht₁'⟩ := typ₁ ha₁ hΓ₁'
    obtain ⟨hπ₂', ht₂'⟩ := typ₂ ha₂ hΓ₂'
    obtain ⟨μ, hμ₁, hμ₂⟩ := jointAt_principal u (hπα₁.trans hπα₂.symm)
    obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := jointAt_ctx O K hinh u hπ₁' hπ₂'
    have hty := jointStar_typed_of_ctx_two hi₂ hσ₂ ho₂ hτ₂ u hπ₁' ht₁' ht₂' hΓ'₁ hΓ'₂
    have hm₁ : ∀ t, Term.subst μ (Term.subst (jointAt u 0) t) = Term.subst α₁ t := fun t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ₁ z).symm
    have hm₂ : ∀ t, Term.subst μ (Term.subst (jointAt u 1) t) = Term.subst α₂ t := fun t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ₂ z).symm
    have hv0 : IsValue S σ (v 0) := by
      rw [← hπα₁]
      exact isValue_subst_of_closedSorted hα₁ hπ₁'
    have he₁ : IsValue S τ₁ e₁ := by
      rw [← htα₁]
      exact isValue_subst_of_closedSorted hα₁ ht₁'
    have he₂ : IsValue S τ₂ e₂ := by
      rw [← htα₂]
      exact isValue_subst_of_closedSorted hα₂ ht₂'
    refine ⟨Γ', hty, O.sortedGrounding Γ' μ,
      O.closedSorted_sortedGrounding (fun _ s _ => hinh s) μ, fun j π hj => ?_,
      fun n hn j t hj => ?_⟩
    · rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
        have hT : InT S Γ' σ (Term.subst (jointAt u 0) π₁) := by
          have h := hty ⟨0, show 0 < 2 by decide⟩
          rw [jointStar_ray_zero] at h
          exact inT_of_rayTyped hσ₂ h
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hm₁, hπα₁]; exact hv0), hm₁, hπα₁]
      · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
      · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
        have hT : InT S Γ' (.prod τ₁ τ₂) (pairTerm (Term.subst (jointAt u 0) t₁)
            (Term.subst (jointAt u 1) t₂)) := by
          have h := hty ⟨1, show 1 < 2 by decide⟩
          rw [jointStar_ray_one] at h
          exact inT_of_rayTyped hτ₂ h
        have hval : Term.subst μ (pairTerm (Term.subst (jointAt u 0) t₁)
            (Term.subst (jointAt u 1) t₂)) = pairTerm e₁ e₂ := by
          rw [subst_pairTerm, hm₁, hm₂, htα₁, htα₂]
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact .pair he₁ he₂), hval, hv1]

end JointTwo

section JointRefinementTwo

variable {p o₁ o₂ o' : StableSite} {σ τ₁ τ₂ : CaseSort S.Base} {L₁ L₁' L₂ : Location S}
  {G₁ G₂ F : RawConstellation signature}

/-- **Every star of a joint refinement of two operands of their own sorts** (support; ledger
S0.sequent, S0.universe): for an arbitrary joint refinement, whatever its principal unifiers and
variants, each star has the shape of an arrow from `p` to `o'`, is typed at `L₂`, and its tuples
are `(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of its first operand's star, at `L₁`, and
`(x, e₂)` of its second's, at `L₁'`. `jointRefinement_star`'s proof. -/
theorem jointRefinement_star_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁' G₂)
    {key : F.Occurrence → G₁.Occurrence × G₂.Occurrence}
    (hstar : ∀ c, ∃ π₁ t₁ π₂ t₂, IsArrowStar p o₁ (G₁.starAt (key c).1) π₁ t₁ ∧
      IsArrowStar p o₂ (G₂.starAt (key c).2) π₂ t₂ ∧
      ∃ u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂),
        (F.starAt c).Variant (jointStar p o' u t₁ t₂)) (c : F.Occurrence) :
    StarShape p [o'] (F.starAt c) ∧ StarTyped S L₂ (F.starAt c) ∧
      ∀ v, StarJointRel S L₂ p [o'] (F.starAt c) v ↔
        ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
          StarJointRel S L₁ p [o₁] (G₁.starAt (key c).1) (pairValues (v 0) e₁) ∧
          StarJointRel S L₁' p [o₂] (G₂.starAt (key c).2) (pairValues (v 0) e₂) := by
  obtain ⟨π₁, t₁, π₂, t₂, ha₁, ha₂, u, hvar⟩ := hstar c
  have hT₁c : StarTyped S L₁ (G₁.starAt (key c).1) :=
    hT₁ _ _ (Option.some_get (key c).1.property).symm
  have hT₂c : StarTyped S L₁' (G₂.starAt (key c).2) :=
    hT₂ _ _ (Option.some_get (key c).2.property).symm
  refine ⟨(starShape_jointStar u t₁ t₂).variant hvar.symm, ?_, fun v => ?_⟩
  · obtain ⟨Γ₁, hΓ₁⟩ := hT₁c
    obtain ⟨Γ₂, hΓ₂⟩ := hT₂c
    obtain ⟨q₁, r₁, hq₁, hr₁, -⟩ := ha₁
    obtain ⟨q₂, r₂, hq₂, hr₂, -⟩ := ha₂
    have hπ₁ := inT_of_rayTyped hσ₁ (hq₁ ▸ hΓ₁ q₁)
    have ht₁ := inT_of_rayTyped hτ₁ (hr₁ ▸ hΓ₁ r₁)
    have hπ₂ := inT_of_rayTyped hσ₁' (hq₂ ▸ hΓ₂ q₂)
    have ht₂ := inT_of_rayTyped hτ₁' (hr₂ ▸ hΓ₂ r₂)
    obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := jointAt_ctx O K hinh u hπ₁ hπ₂
    exact StarTyped.variant
      ⟨Γ', jointStar_typed_of_ctx_two hp₂ hσ₂ ho₂ hτ₂ u hπ₁ ht₁ ht₂ hΓ'₁ hΓ'₂⟩ hvar.symm
  · rw [← starJointRel_jointStar_iff_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ u ha₁ ha₂
      hT₁c hT₂c v]
    exact ⟨StarJointRel.variant S hvar, StarJointRel.variant S hvar.symm⟩

/-- **The joint relation of a joint refinement of two operands of their own sorts** (support;
ledger S0.sequent; TFb's R7): `(x, pair(e₁, e₂))` exactly when `(x, e₁)` is in the first
operand's relation and `(x, e₂)` in the second's; every ordered pair of operand stars realising
one input is matched, since their guards then unify. `jointRefinement_jointRel_iff`'s proof. -/
theorem jointRefinement_jointRel_iff_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁' G₂) (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F)
    (v : Nat → Term signature) :
    JointRel S L₂ p [o'] F v ↔ ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
      JointRel S L₁ p [o₁] G₁ (pairValues (v 0) e₁) ∧
      JointRel S L₁' p [o₂] G₂ (pairValues (v 0) e₂) := by
  obtain ⟨h₁, h₂, key, -, hcov, hstar⟩ := hF
  have per := jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hT₁ hT₂ hstar
  constructor
  · rintro ⟨c, s, hs, hsv⟩
    have hc : (F c).isSome = true := by rw [hs]; rfl
    obtain ⟨-, -, hrel⟩ := per ⟨c, hc⟩
    rw [starAt_eq_of_eq_some hs] at hrel
    obtain ⟨e₁, e₂, hv1, he₁, he₂⟩ := (hrel v).mp hsv
    exact ⟨e₁, e₂, hv1, ⟨_, _, (Option.some_get (key ⟨c, hc⟩).1.property).symm, he₁⟩,
      ⟨_, _, (Option.some_get (key ⟨c, hc⟩).2.property).symm, he₂⟩⟩
  · rintro ⟨e₁, e₂, hv1, ⟨k₁, s₁, hs₁, he₁⟩, ⟨k₂, s₂, hs₂, he₂⟩⟩
    have hk₁ : (G₁ k₁).isSome = true := by rw [hs₁]; rfl
    have hk₂ : (G₂ k₂).isSome = true := by rw [hs₂]; rfl
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ ⟨k₁, hk₁⟩
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ ⟨k₂, hk₂⟩
    have ha₁' := ha₁
    have ha₂' := ha₂
    rw [starAt_eq_of_eq_some hs₁] at ha₁'
    rw [starAt_eq_of_eq_some hs₂] at ha₂'
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁' _).mp he₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂' _).mp he₂
    obtain ⟨c, hc⟩ := hcov ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ π₁ t₁ π₂ t₂ ha₁ ha₂
      ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    obtain ⟨-, -, hrel⟩ := per c
    refine ⟨c.val, F.starAt c, (Option.some_get c.property).symm,
      (hrel v).mpr ⟨e₁, e₂, hv1, ?_, ?_⟩⟩
    · rw [hc, starAt_eq_of_eq_some hs₁]
      exact he₁
    · rw [hc, starAt_eq_of_eq_some hs₂]
      exact he₂

/-- **A joint refinement of typed, finite operands of their own sorts with well-shaped splits is
typed, finite, has the joint shape and well-shaped splits** (support; ledger S0.universe,
S0.H3c): two of its stars realising one input have operand stars realising it, which each
operand's splits make one, so their keys, and the stars, are one. `jointRefinement_universe`'s
proof. -/
theorem jointRefinement_universe_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hct₁ : L₁.IsCaseTyped p) (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂)
    (hct₁' : L₁'.IsCaseTyped p) (hp₂ : L₂.sites p) (hσ₂ : L₂.sortAt p = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂)) (hU₁ : UniverseOne L₁ G₁)
    (hU₂ : UniverseOne L₁' G₂) (hJ₁ : JointShape p [o₁] G₁) (hJ₂ : JointShape p [o₂] G₂)
    (hsp₁ : SplitsWellShaped L₁ G₁) (hsp₂ : SplitsWellShaped L₁' G₂)
    (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F) :
    JointShape p [o'] F ∧ UniverseOne L₂ F ∧ SplitsWellShaped L₂ F := by
  obtain ⟨-, -, key, hinj, -, hstar⟩ := hF
  have per := jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hU₁.1 hU₂.1
    hstar
  have hsh : ∀ c s, F c = some s → StarShape p [o'] s := fun c s hs => by
    have := (per ⟨c, by rw [hs]; rfl⟩).1
    rwa [starAt_eq_of_eq_some hs] at this
  have hFT : Typed S L₂ F := fun c s hs => by
    have := (per ⟨c, by rw [hs]; rfl⟩).2.1
    rwa [starAt_eq_of_eq_some hs] at this
  obtain ⟨M₁, hM₁⟩ := hU₁.2
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  have hfin : ∃ N, F.SupportBelow N := by
    refine supportBelow_of_keys (M := M₂ * M₁)
      (fun c m => m = M₂ * (key c).1.val + (key c).2.val) (fun c => ?_) (fun c c' m h h' => ?_)
    · have h1 := hM₁ _ (key c).1.property
      have h2 := hM₂ _ (key c).2.property
      have : M₂ * ((key c).1.val + 1) ≤ M₂ * M₁ := Nat.mul_le_mul_left M₂ h1
      rw [Nat.mul_succ] at this
      exact ⟨_, by omega, rfl⟩
    · have h2 := hM₂ _ (key c).2.property
      have h2' := hM₂ _ (key c').2.property
      obtain ⟨e₁, e₂⟩ := pairCode_inj h2 h2' (h.symm.trans h')
      exact hinj c c' (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂))
  refine ⟨JointShape.of_starShape hsh, ⟨hFT, hfin⟩,
    splitsWellShaped_of_inputs O hσ₂ hsh hFT fun c c' s s' w w' hs hs' hw hw' h0 => ?_⟩
  have hc : (F c).isSome = true := by rw [hs]; rfl
  have hc' : (F c').isSome = true := by rw [hs']; rfl
  obtain ⟨-, -, hrel⟩ := per ⟨c, hc⟩
  obtain ⟨-, -, hrel'⟩ := per ⟨c', hc'⟩
  rw [starAt_eq_of_eq_some hs] at hrel
  rw [starAt_eq_of_eq_some hs'] at hrel'
  obtain ⟨x₁, x₂, -, h₁, h₂⟩ := (hrel w).mp hw
  obtain ⟨x₁', x₂', -, h₁', h₂'⟩ := (hrel' w').mp hw'
  have e₁ := eq_of_starJointRel_of_splits hsp₁ hJ₁ hct₁
    (Option.some_get (key ⟨c, hc⟩).1.property).symm
    (Option.some_get (key ⟨c', hc'⟩).1.property).symm h₁ h₁' h0
  have e₂ := eq_of_starJointRel_of_splits hsp₂ hJ₂ hct₁'
    (Option.some_get (key ⟨c, hc⟩).2.property).symm
    (Option.some_get (key ⟨c', hc'⟩).2.property).symm h₂ h₂' h0
  exact congrArg Subtype.val (hinj ⟨c, hc⟩ ⟨c', hc'⟩ (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)))

end JointRefinementTwo

/-! ## The pairing's cut: `Diag_A` against a joint shape at `A × A → τ`

`CaseTyped.ProductExecutions`' `(f × f) ∘ Diag_A` (its `DiagIn` section) is read at `f × f`'s
output `(3, [])`, of sort `B × B`. The pairing's cut is the same hub chain, with the joint
refinement's output at `(1, [])`, of any sort `τ` (`τ = B × C` for `f × g`), and the composite
typed at the arrows' location of `⊢ A^⊥, τ`; the proofs are the `DiagIn` section's. -/

/-- **The location of `f × g`**, `{(5, []) : A × A, (1, []) : τ}` (support; ledger S0.interface).
-/
abbrev prodOfLoc (A τ : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 1) τ)

section PairingCut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A τ : CaseSort S.Base}
  {F : RawConstellation signature}

/-- **The pairing's cut is a hub chain** (support; ledger S0.exec), for any `F` of the shape of
an arrow from `(5, [])` to `(1, [])`, typed: `F`, the wire, `Diag_A`. -/
abbrev pairingCutChain (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) : HubChain (diagInCut a F) :=
  upChain (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
    (by decide) (by decide) (.var 0) plainTerm_pairXX

/-- **A star of `F`, typed for the pairing's cut** (support; ledger S0.universe; the review of
#493, §1: "the proof must type the actual wire payload at A×A"): its input in `T_{A×A}`, its other
rays typed at the arrows' location of `⊢ A^⊥, τ`. -/
theorem jointShape_typed_pairingCut (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) {c : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, F.rayRef c p = some x → RayTyped S (prodOfLoc A τ) Γ x) :
    (∀ p π, F.rayRef c p = some (LocalisedStellar.siteRay true (.address (5, [])) π) →
      InT S Γ (.prod A A) π) ∧
    ∀ p x, F.rayRef c p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (5, [])) π) →
        RayTyped S (arrowLocation κ a b) Γ x := by
  refine ⟨fun p π hp => inT_of_rayTyped union_single_sortAt_left (hΓ p _ hp),
    fun p x hx hnot => ?_⟩
  rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -, hpay⟩ | hpad
  · rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · rw [List.mem_singleton.mp hℓ] at hpay ⊢
      have h1 : (prodOfLoc A τ).sortAt (rootSite 1) = some τ :=
        union_single_sortAt_right (by decide)
      rcases hpay with ⟨τ', hτ', ht⟩ | ⟨hτ', -⟩
      · rw [h1] at hτ'
        cases hτ'
        exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
          .inl ⟨_, arrowLocation_sortAt_output.trans hτ, ht⟩⟩
      · rw [h1] at hτ'
        cases hτ'
  · exact .inr hpad

/-- **The pairing's cut is sorted** (support; ledger S0.universe): both boundaries of sort
`A × A`, the wire's payload typed at `A × A` from the copy, not at the atom `a`'s sort. -/
abbrev pairingCutSorted (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) :
    (pairingCutChain (a := a) hJ hT hne).C.Sorted (arrowLocation κ a b)
      (cutSites (.negAtom a) (4, []) (5, [])) :=
  upSorted (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
    (by decide) (by decide) (.var 0) plainTerm_pairXX (.prod A A) (hinh _)
    (fun c hc => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨Γ, hΓ⟩ := hT c s hs
      exact ⟨Γ, jointShape_typed_pairingCut hτ hJ fun p x hx => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
        exact hi ▸ hΓ i⟩)
    ⟨diagCtx A, .pair (diagCtx_inT hinh A) (diagCtx_inT hinh A),
      .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
        .inl ⟨A, arrowLocation_sortAt_input.trans hA, diagCtx_inT hinh A⟩⟩⟩

/-- **The output star of a class of the pairing's cut has the shape of an arrow from `(0, [])` to
`(1, [])`** (support; ledger S0.sequent): its free rays are `Diag_A`'s `+(0)(x)` and its star of
`F`'s output. -/
theorem pairingCut_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c)
    {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [rootSite 1]
      (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
  obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  refine l.starShape (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
    (fun p c' ℓ t h => ?_) (fun p c' ℓ t h => ?_) (.inr ⟨0, _, upChain_freeHub.mpr ⟨rfl, rfl⟩⟩)
    (fun o ho => ?_) (fun p p' c' ℓ t t' h h' => ?_) (fun p p' c' ℓ t t' h h' => ?_)
    (fun p p' c' ℓ t t' h h' => ?_)
  · rw [hc] at h
    obtain ⟨hx, hnot⟩ := upChain_free₀.mp h
    rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · exact .inr ⟨rfl, hℓ⟩
  · obtain ⟨-, he⟩ := upChain_freeHub.mp h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨q, t, hq⟩ := hJ.output c hFc o ho
    refine .inl ⟨q, t, ?_⟩
    rw [hc]
    exact upChain_free₀.mpr ⟨hq, fun π he => absurd (LocalisedStellar.siteRay_inj he).1
      (by decide)⟩
  · rw [hc] at h h'
    exact hJ.uniq (upChain_free₀.mp h).1 (upChain_free₀.mp h').1
  · rw [(upChain_freeHub.mp h).1, (upChain_freeHub.mp h').1]
  · rw [hc] at h
    obtain ⟨-, he'⟩ := upChain_freeHub.mp h'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    obtain ⟨hx, -⟩ := upChain_free₀.mp h
    rcases hJ.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
    · exact absurd h5 (by decide)
    · cases h0

/-- **The joint tuples of a class of the pairing's cut, from its star of `F`** (support; ledger
S0.sequent; DT report l. 58, in `×` form): `(x, w)` exactly when `x` is a value of `A` and
`(pair(x, x), w)` a tuple of the star, under every principal solution. -/
theorem pairingCut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {c : Nat}
    (hc : δ.map.vertex l.v₀ = 2 * c + 1) {s : RawStar signature} (hs : F c = some s)
    (v : Nat → Term signature) :
    StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  have hin0 : (arrowLocation κ a b).sortAt (rootSite 0) = some A :=
    arrowLocation_sortAt_input.trans hA
  have hio : ∀ o ∈ [rootSite 1], (arrowLocation κ a b).sortAt o = some τ := fun o ho => by
    rw [List.mem_singleton.mp ho]
    exact arrowLocation_sortAt_output.trans hτ
  obtain ⟨ΓF, hΓF⟩ := hT c s hs
  have hΓF' : ∀ p x, F.rayRef c p = some x → RayTyped S (prodOfLoc A τ) ΓF x := fun p x hx => by
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
    exact hi ▸ hΓF i
  have hctx := jointShape_typed_pairingCut (a := a) hτ hJ hΓF'
  constructor
  · intro h
    have hΓ₀ : (pairingCutChain (a := a) hJ hT hne).C.SortedCtx
        (pairingCutSorted hinh hA hτ hJ hT hne) (δ.map.vertex l.v₀) ΓF := by
      rw [hc]
      exact upSorted_sortedCtx_arrow hctx.1 hctx.2
    have hΓ₂ : (pairingCutChain (a := a) hJ hT hne).C.SortedCtx
        (pairingCutSorted hinh hA hτ hJ hT hne) (pairingCutChain (a := a) hJ hT hne).hub
        (diagCtx A) :=
      upSorted_sortedCtx_hub (.pair (diagCtx_inT hinh A) (diagCtx_inT hinh A))
        (.inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl), .inl ⟨A, hin0,
          diagCtx_inT hinh A⟩⟩)
    obtain ⟨α, β, hα, hβ, hport, -, hinH, hout₀, -⟩ :=
      l.solutions_of_starJointRel (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
        hin0 hio hΓ₀ hΓ₂ h
    have e₁ : β 0 = v 0 := hinH 0 X (upChain_freeHub.mpr ⟨rfl, rfl⟩)
    refine ⟨e₁ ▸ hβ 0 A rfl, ΓF, hΓF, α, hα, fun i π hi => ?_, fun n hn i t hi => ?_⟩
    · have h' : F.rayRef c i.val = some (LocalisedStellar.siteRay true (rootSite 5) π) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
      have := hport i.val π 1 (pairTerm X X) (by rw [hc]; exact upChain_rPort_arrow.mpr h')
        (upChain_lPort_hub.mpr ⟨rfl, rfl⟩)
      rw [this, subst_pairTerm, ← e₁]
      rfl
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : F.rayRef c i.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
        rfl
      exact hout₀ 0 (by decide) i.val t (by
        rw [hc]
        exact upChain_free₀.mpr ⟨h', fun π he => absurd (LocalisedStellar.siteRay_inj he).1
          (by decide)⟩)
  · rintro ⟨hv0A, Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨q₀, t₀, hq₀⟩ := hJ.output c (by show (F c).isSome = true; rw [hs]; rfl) (rootSite 1)
      (List.mem_singleton.mpr rfl)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
    have hv1 : Term.subst σ t₀ = v 1 := hout 0 (by decide) i₁ t₀ hi₁
    have hv1B : IsValue S τ (v 1) := hv1 ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (union_single_sortAt_right (by decide)) (hi₁ ▸ hΓ i₁))
    refine l.starJointRel_of_solutions (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
      (τi := A) (τo := τ) hin0 hio hv0A ?_
      (α := σ) (β := fun _ => v 0)
      (fun p t q t' hR hL => ?_) (fun p π h => ?_) (fun p π h => ?_) (fun n hn p t h => ?_)
      (fun n hn p t h => ?_)
    · intro n hn
      have : n = 0 := by simp at hn; exact hn
      subst this
      exact hv1B
    · rw [hc] at hR
      have hR' := upChain_rPort_arrow.mp hR
      obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hR')
      rw [hin i t hi, subst_pairTerm]
      rfl
    · rw [hc] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases hJ.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
      · exact absurd h5 (by decide)
      · cases h0
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rfl
    · have : n = 0 := by simp at hn; exact hn
      subst this
      rw [hc] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
      exact hout 0 (by decide) i t hi
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The pairing's cut has an execution** (support; ledger S0.exec, L.hMGU), under `HMGU`, for a
finite `F`: the classes of the stars of `F` whose guard meets the diagonal, by
`HubChain.exists_execution`. -/
theorem pairingCut_exists_execution (hMGU : HMGU) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, [])
      (diagStar (rootSite 0) (rootSite 4)) F E := by
  obtain ⟨N, hN⟩ := hU.2
  exact (pairingCutChain (a := a) hJ hU.1 hne).exists_execution hMGU _ (upCut_supportBelow hN)

/-- **Every execution of the pairing's cut, star by star: the per-key normal form** (support;
ledger S0.exec, S0.sequent): for every representative and principal solution that `IsExecution`
admits, its stars correspond one to one, by an injective key, to the stars of `F` whose input
meets the diagonal; each has the shape of an arrow from `(0, [])` to `(1, [])`, and its tuples are
`(x, w)` with `(pair(x, x), w)` a tuple of its star of `F`. The key is taken by
`Classical.choose`. -/
theorem pairingCut_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ c s x w, F c = some s → StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm x x) w) → ∃ o, key o = c) ∧
      ∀ o, ∃ s, F (key o) = some s ∧ StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
        ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
            (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  let H := pairingCutChain (a := a) hJ hT hne
  let P : Nat → RawStar signature → Prop := fun k s => ∃ c s₀, k = 2 * c + 1 ∧ F c = some s₀ ∧
    StarShape (rootSite 0) [rootSite 1] s ∧
    ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s₀
        (pairValues (pairTerm (v 0) (v 0)) (v 1))
  obtain ⟨key, hinj, hP, hon⟩ := H.execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hFc
      exact ⟨c, s₀, hc, hs₀, pairingCut_starShape O K hinh hA hτ hJ hT hne hδ.2 l u,
        pairingCut_starJointRel_iff O K hinh hA hτ hJ hT hne hδ.2 l u hc hs₀⟩)
    (fun k s s' hv ⟨c, s₀, hc, hs₀, hsh, hrel⟩ =>
      ⟨c, s₀, hc, hs₀, hsh.variant hv.symm, fun v =>
        ⟨fun h => (hrel v).mp (StarJointRel.variant S hv h),
          fun h => StarJointRel.variant S hv.symm ((hrel v).mpr h)⟩⟩)
  have hodd : ∀ o, ∃ c s₀, key o = 2 * c + 1 ∧ F c = some s₀ ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
        IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s₀
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
    fun o => (hP o).2.2
  refine ⟨fun o => key o / 2, fun o o' h => hinj o o' ?_, fun c s x w hs hsx => ?_, fun o => ?_⟩
  · obtain ⟨c₁, -, h₁, -⟩ := hodd o
    obtain ⟨c₂, -, h₂, -⟩ := hodd o'
    simp only at h
    omega
  · have hFc : (F c).isSome = true := by rw [hs]; rfl
    obtain ⟨-, -, σ, -, hin, -⟩ := hsx
    obtain ⟨p₀, π₀, hp₀⟩ := hJ.input c hFc
    obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
    have hπ : Term.subst σ π₀ = pairTerm x x := hin i₀ π₀ hi₀
    obtain ⟨o, ho⟩ := hon (2 * c + 1) (upCut_isSome_arrow hFc) (upSlot_arrow (by omega))
      (H.exists_chainSolves_key (upCut_isSome_arrow hFc) (upSlot_arrow (by omega)) (α := σ)
        (β := fun _ => x) fun p t q t' hR hL => by
          have hR' := upChain_rPort_arrow.mp hR
          obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
          obtain rfl := hJ.uniq hR' hp₀
          rw [(LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hp₀))).2.2, hπ,
            subst_pairTerm]
          rfl)
    exact ⟨o, by simp only [ho]; omega⟩
  · obtain ⟨c, s₀, hc, hs₀, hsh, hrel⟩ := hodd o
    refine ⟨s₀, ?_, hsh, hrel⟩
    simp only [hc, show (2 * c + 1) / 2 = c by omega]
    exact hs₀

/-- **Every execution of the pairing's cut is a typed, finite arrow from `A` to `τ` with disjoint
guards, whose relation is `F`'s on the diagonal** (support; ledger S0.exec, S0.sequent,
S0.universe, S0.H3c): for `F` of the shape of an arrow from `(5, [])` to `(1, [])`, typed and
finite, with well-shaped splits, every execution has the joint shape with the input `(0, [])` and
the output `(1, [])`, is typed at the arrows' location of `⊢ A^⊥, τ` with finite support, has
well-shaped splits (two of its stars realising one input meet `F` at one star, by `F`'s splits),
and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is in
`F`'s. -/
theorem pairingCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hsp : SplitsWellShaped (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 1] E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
        IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  obtain ⟨key, hinj, hon, hper⟩ := pairingCut_execution_keys O K hinh hA hτ hJ hU.1 hne hE
  obtain ⟨N, hN⟩ := hU.2
  have hsh : ∀ k s, E k = some s → StarShape (rootSite 0) [rootSite 1] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hEU : MemberUniverse (arrowLocation κ a b) E :=
    (pairingCutChain (a := a) hJ hU.1 hne).C.memberUniverse_of_execution
      (pairingCutSorted hinh hA hτ hJ hU.1 hne) O K hinh (upCut_supportBelow hN) HubChain.keyedBy
      hE
  have hct : (prodOfLoc A τ).IsCaseTyped (rootSite 5) :=
    ⟨.prod A A, .inl rfl, union_single_sortAt_left⟩
  have hrel : ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
      IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
    intro v
    constructor
    · rintro ⟨k, s, hs, hsv⟩
      obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
      rw [starAt_eq_of_eq_some hs] at hrel
      obtain ⟨hv0, h⟩ := (hrel v).mp hsv
      exact ⟨hv0, _, s₀, hs₀, h⟩
    · rintro ⟨hv0, c, s₀, hs₀, h⟩
      obtain ⟨o, ho⟩ := hon c s₀ (v 0) (v 1) hs₀ h
      obtain ⟨s₁, hs₁, -, hrel⟩ := hper o
      rw [ho, hs₀] at hs₁
      cases hs₁
      exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel v).mpr ⟨hv0, h⟩⟩
  refine ⟨JointShape.of_starShape hsh, hEU, splitsWellShaped_of_inputs O
    (arrowLocation_sortAt_input.trans hA) hsh hEU.1 (fun k k' s s' w w' hs hs' hw hw' h0 => ?_),
    hrel⟩
  obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
  obtain ⟨s₀', hs₀', -, hrel'⟩ := hper ⟨k', by rw [hs']; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hrel
  rw [starAt_eq_of_eq_some hs'] at hrel'
  obtain ⟨-, h⟩ := (hrel w).mp hw
  obtain ⟨-, h'⟩ := (hrel' w').mp hw'
  have hkk := eq_of_starJointRel_of_splits hsp hJ hct hs₀ hs₀' h h' (by
    show pairTerm (w 0) (w 0) = pairTerm (w' 0) (w' 0)
    rw [h0])
  exact congrArg Subtype.val (hinj ⟨k, _⟩ ⟨k', _⟩ hkk)

end PairingCut

/-! ## `f × g`: it exists, and every one is a joint shape with the independent product relation -/

section ProdOfExecutions

variable {κ₁ κ₂ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **`f × g` exists** (support; ledger S1.syntax, L.hMGU; DT report l. 273, with two arrows):
under `HMGU`, an execution of `f ∘ π₁` and one of `g ∘ π₂`, whose stars are arrow stars, and a
joint refinement of the two (`exists_jointRefinement`), for R_c-shaped `f : A → B` and
`g : A → C` with a star each, at one input atom `a` and one output atom `b`. -/
theorem exists_prodOf (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F := by
  obtain ⟨G₁, hG₁⟩ := projCut_exists_execution hMGU false hA₁ hf hfne
  obtain ⟨G₂, hG₂⟩ := projCut_exists_execution hMGU true hA₂ hg hgne
  obtain ⟨-, hU₂, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  obtain ⟨F, hF⟩ := exists_jointRefinement hMGU (o := rootSite 1) hM₂
    (projCut_isArrowStar O K hinh false hA₁ hB hf hfne hG₁)
    (projCut_isArrowStar O K hinh true hA₂ hC hg hgne hG₂)
  exact ⟨F, G₁, G₂, hG₁, hG₂, hF⟩

/-- **Every `f × g` is a non-empty, typed, finite single-leaf arrow from `A × A` to `B × C` with
disjoint guards, whose relation is `R_f × R_g`** (support; ledger S0.sequent, S0.universe,
S0.H3c; `prodTwice_execution` with two arrows): for every execution of `f ∘ π₁` and of `g ∘ π₂`
and every joint refinement of the two, whatever its principal unifiers and variants, `f × g` has
the shape of an arrow from `(5, [])` to `(1, [])`, is typed at `{(5, []) : A × A, (1, []) : B × C}`
with finite support, has well-shaped splits and a star, and `(x, w)` is in its relation exactly
when `x = pair(c, d)` and `w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`, the two
factors independent: every ordered pair of stars of `f` and of `g` is matched, the diagonal ones
and the others alike. -/
theorem prodOf_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    JointShape (rootSite 5) [rootSite 1] F ∧ UniverseOne (prodOfLoc A (.prod B C)) F ∧
      SplitsWellShaped (prodOfLoc A (.prod B C)) F ∧ (∃ c, Occurs F c) ∧
      ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hJR⟩ := hF
  obtain ⟨hAS₁, hU₁, hsp₁, -, hrel₁⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨hAS₂, hU₂, hsp₂, -, hrel₂⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  obtain ⟨hJS, hU, hsp⟩ := jointRefinement_universe_two O K hinh hσ₁ hτ₁
    ⟨.prod A A, .inl rfl, hσ₁⟩ hσ₁' hτ₁' ⟨.prod A A, .inl rfl, hσ₁'⟩ (Or.inl rfl) hσ₂
    (Or.inr rfl) hτ₂ hU₁ hU₂ hAS₁.jointShape hAS₂.jointShape hsp₁ hsp₂ hJR
  have hrel : ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
      ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
        ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
        ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
    intro v
    rw [jointRefinement_jointRel_iff_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
      hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hJR v]
    constructor
    · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
      obtain ⟨c, d, -, hx, hc⟩ := (hrel₁ (v 0) e₁).mp ((jointRel_singleton_iff hAS₁ _).mp h₁)
      obtain ⟨c', d', -, hx', hc'⟩ := (hrel₂ (v 0) e₂).mp ((jointRel_singleton_iff hAS₂ _).mp h₂)
      have e := hx.symm.trans hx'
      obtain ⟨rfl, rfl⟩ := pairTerm_inj e
      exact ⟨c, d, e₁, e₂, hx, hv1, hc, hc'⟩
    · rintro ⟨c, d, e₁, e₂, hv0, hv1, hc, hd⟩
      have hcA := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
        (arrowLocation_sortAt_output.trans hB) hc).1
      have hdA := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₂)
        (arrowLocation_sortAt_output.trans hC) hd).1
      refine ⟨e₁, e₂, hv1, (jointRel_singleton_iff hAS₁ _).mpr ((hrel₁ _ _).mpr
        ⟨c, d, hdA, hv0, hc⟩), (jointRel_singleton_iff hAS₂ _).mpr ((hrel₂ _ _).mpr
        ⟨d, c, hcA, hv0, hd⟩)⟩
  refine ⟨hJS, hU, hsp, ?_, hrel⟩
  obtain ⟨k₀, hk₀⟩ := hfne
  obtain ⟨l₀, hl₀⟩ := hgne
  obtain ⟨c₀, e₀, h₀⟩ := exists_arrowRel_of_occurs O hA₁ hf hk₀
  obtain ⟨d₀, e₀', h₀'⟩ := exists_arrowRel_of_occurs O hA₂ hg hl₀
  obtain ⟨c, s, hs, -⟩ := (hrel (pairValues (pairTerm c₀ d₀) (pairTerm e₀ e₀'))).mpr
    ⟨c₀, d₀, e₀, e₀', rfl, rfl, h₀, h₀'⟩
  exact ⟨c, by show (F c).isSome = true; rw [hs]; rfl⟩

end ProdOfExecutions

/-! ## The pairing's executions: existence, shape and relation -/

section PairingExecutions

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **The pairing's constructions exist** (support; ledger S1.syntax, S1.wire, L.hMGU), under
`HMGU`: an `f × g` (`exists_prodOf`), and, for every `f × g`, an execution of its cut against
`Diag_A` (`pairingCut_exists_execution`); so a pairing execution (`PairingExecution`). `HMGU`
enters here only. -/
theorem pairing_exists_execution (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    (∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ E, PairingExecution a f g E := by
  have hex : ∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
      (rootSite 1) f g F →
      ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
        F E := fun F hF => by
    obtain ⟨hJ, hU, -, hFne, -⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
    exact pairingCut_exists_execution hMGU hJ hU hFne
  obtain ⟨F, hF⟩ := exists_prodOf hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
  obtain ⟨E, hE⟩ := hex F hF
  exact ⟨⟨F, hF⟩, hex, E, F, hF, hE⟩

/-- **Every pairing execution is a typed, finite single-leaf arrow from `A` to `B × C` with
disjoint guards, whose relation pairs `R_f` and `R_g` on one input** (support; ledger S0.exec,
S0.sequent, S0.universe, S0.H3c): for every `f × g` and every execution of its cut against
`Diag_A`, whatever the representatives and principal solutions, the arrows' shape from `(0, [])`
to `(1, [])`, typed at the arrows' location of `⊢ A^⊥, B × C` with finite support, well-shaped
splits, and `(x, y)` in its relation exactly when `y = pair(e₁, e₂)` with `(x, e₁) ∈ R_f` and
`(x, e₂) ∈ R_g`. -/
theorem pairing_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {E : RawConstellation signature}
    (hE : PairingExecution a f g E) :
    ArrowShape (rootSite 0) (rootSite 1) E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨F, hF, hE⟩ := hE
  obtain ⟨hJ, hU, hsp, hFne, hrelF⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨hJE, hUE, hspE, hrelE⟩ := pairingCut_execution O K hinh hA hBC hJ hU hsp hFne hE
  have hAS := ArrowShape.of_jointShape hJE
  refine ⟨hAS, hUE, hspE, fun x y => ?_⟩
  show ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E (pairValues x y 0)
    (pairValues x y 1) ↔ _
  rw [← jointRel_singleton_iff hAS (pairValues x y), hrelE, hrelF]
  constructor
  · rintro ⟨-, c, d, e₁, e₂, hv0, hv1, hc, hd⟩
    have hv0' : pairTerm x x = pairTerm c d := hv0
    obtain ⟨rfl, rfl⟩ := pairTerm_inj hv0'
    exact ⟨e₁, e₂, hv1, hc, hd⟩
  · rintro ⟨e₁, e₂, hy, h₁, h₂⟩
    exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB) h₁).1, x, x, e₁, e₂, rfl, hy, h₁, h₂⟩

end PairingExecutions

/-! ## Item 2: the compatible branch-pair occurrence correspondence -/

variable (S) in
/-- **The joint relation of a pair of arrow stars** (support; ledger S0.sequent): the tuples
`(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of the first star, at `L₁`, and `(x, e₂)` of the
second, at `L₂`, both at the arrows' sites. Two stars are *compatible* when it has a tuple: their
guards meet at a closed value, which both realise. -/
def PairStarRel (L₁ L₂ : Location S) (s₁ s₂ : RawStar signature) (v : Nat → Term signature) :
    Prop :=
  ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
    StarJointRel S L₁ (rootSite 0) [rootSite 1] s₁ (pairValues (v 0) e₁) ∧
    StarJointRel S L₂ (rootSite 0) [rootSite 1] s₂ (pairValues (v 0) e₂)

section Correspondence

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **Every pairing execution's occurrences correspond one to one to the compatible pairs of
branches of `f` and `g`, each occurrence's relation the pair's joint relation** (support; ledger
S0.exec; the review of #511, item 6: "establish compatible branch-pair occurrence
correspondence"): for every `f × g` and every execution of its cut against `Diag_A`, whatever
the representatives, principal unifiers and solutions and variants, a bijection of the
occurrences with the pairs `(k, l)` of a star of `f` and a star of `g` whose guards meet at a
closed value (`PairStarRel` has a tuple), such that the relation of each occurrence's star is its
pair's joint relation; and the bijection is characterised by that, so it is unique. It is the
composite of the three keys: the pairing cut's onto the stars of `f × g` whose guard meets the
diagonal (`pairingCut_execution_keys`), the joint refinement's onto the pairs of the
projections' stars whose guards unify (`IsJointRefinement`), and the projections' onto the stars
of `f` and of `g` (`projCut_execution_keys`). Only the diagonal cut restricts the pairs: `f × g`
has all of them (`prodOf_execution`). #511's interfaces are for `f × f`, whose diagonal pairs are
`(k, k)`; here every compatible pair survives, the guards of `f` and of `g` being unrelated. -/
theorem pairing_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    ∃ e : IndexBijection E.Occurrence {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v},
      ∀ o, (∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (e.forward o).1.1) (g.starAt (e.forward o).1.2) v) ∧
        ∀ kl, e.forward o = kl ↔
          ∀ v, (StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
            PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1.1)
              (g.starAt kl.1.2) v) := by
  obtain ⟨hJ, hU, hsp, hFne, -⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨key₃, hinj₃, hon₃, hper₃⟩ := pairingCut_execution_keys O K hinh hA hBC hJ hU.1 hFne hE
  obtain ⟨-, hEU, -, -⟩ := pairingCut_execution O K hinh hA hBC hJ hU hsp hFne hE
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key₂, hinj₂, hcov₂, hstar₂⟩ := hF
  obtain ⟨-, hU₁, -⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨-, hU₂, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  have per₂ := jointRefinement_star_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
    hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hstar₂
  obtain ⟨key₁, hinj₁, hon₁, hper₁⟩ := projCut_execution_keys O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨key₁', hinj₁', hon₁', hper₁'⟩ :=
    projCut_execution_keys O K hinh true hA₂ hC hg hgne hG₂
  have hF3 : ∀ o, (F (key₃ o)).isSome = true := fun o => by
    obtain ⟨s, hs, -⟩ := hper₃ o
    rw [hs]
    rfl
  have hf1 : ∀ o₁, (f (key₁ o₁)).isSome = true := fun o₁ => by
    obtain ⟨s, hs, -⟩ := hper₁ o₁
    rw [hs]
    rfl
  have hg1 : ∀ o₂, (g (key₁' o₂)).isSome = true := fun o₂ => by
    obtain ⟨s, hs, -⟩ := hper₁' o₂
    rw [hs]
    rfl
  let c₃ : E.Occurrence → F.Occurrence := fun o => ⟨key₃ o, hF3 o⟩
  let fw : E.Occurrence → f.Occurrence × g.Occurrence := fun o =>
    (⟨key₁ (key₂ (c₃ o)).1, hf1 _⟩, ⟨key₁' (key₂ (c₃ o)).2, hg1 _⟩)
  have hvalf : ∀ {s : RawStar signature} {k : Nat} {x e₁ : Term signature}, f k = some s →
      StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] s (pairValues x e₁) →
      IsValue S A x := fun {s k x e₁} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB)
      ((jointRel_singleton_iff (arrowShape_of_rcShaped hA₁ hB hf) (pairValues x e₁)).mp
        ⟨k, s, hs, h⟩)).1
  -- the relation of each occurrence, through the three keys
  have hrelE : ∀ o v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      (E.starAt o) v ↔ PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
        (f.starAt (fw o).1) (g.starAt (fw o).2) v := by
    intro o v
    obtain ⟨s₃, hs₃, -, hrel₃⟩ := hper₃ o
    have hFs : F.starAt (c₃ o) = s₃ := starAt_eq_of_eq_some hs₃
    obtain ⟨-, -, hrel₂⟩ := per₂ (c₃ o)
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ (key₂ (c₃ o)).1
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' (key₂ (c₃ o)).2
    have hfs : f.starAt (fw o).1 = sf := starAt_eq_of_eq_some hsf
    have hgs : g.starAt (fw o).2 = sg := starAt_eq_of_eq_some hsg
    rw [hrel₃, ← hFs, hrel₂]
    unfold PairStarRel
    rw [hfs, hgs]
    constructor
    · rintro ⟨-, e₁, e₂, hv1, hG₁, hG₂⟩
      obtain ⟨c, d, -, hcd, hc⟩ := (hrel₁ _).mp hG₁
      obtain ⟨c', d', -, hcd', hc'⟩ := (hrel₁' _).mp hG₂
      have hcd₁ : pairTerm (v 0) (v 0) = pairTerm c d := hcd
      have hcd₂ : pairTerm (v 0) (v 0) = pairTerm d' c' := hcd'
      obtain ⟨rfl, -⟩ := pairTerm_inj hcd₁
      obtain ⟨-, rfl⟩ := pairTerm_inj hcd₂
      exact ⟨e₁, e₂, hv1, hc, hc'⟩
    · rintro ⟨e₁, e₂, hv1, hf', hg'⟩
      have hv0 : IsValue S A (v 0) := hvalf hsf hf'
      exact ⟨hv0, e₁, e₂, hv1, (hrel₁ _).mpr ⟨v 0, v 0, hv0, rfl, hf'⟩,
        (hrel₁' _).mpr ⟨v 0, v 0, hv0, rfl, hg'⟩⟩
  -- every occurrence names a compatible pair
  have hcompat : ∀ o, ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
      (f.starAt (fw o).1) (g.starAt (fw o).2) v := fun o => by
    obtain ⟨-, -, hsh, -⟩ := hper₃ o
    obtain ⟨Γ, hΓ⟩ := hEU.1 o.val (E.starAt o) (Option.some_get o.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    exact ⟨w, (hrelE o w).mp hw⟩
  have hinj : Function.Injective fun o => (⟨fw o, hcompat o⟩ : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}) := by
    intro o o' h
    have h' : fw o = fw o' := congrArg Subtype.val h
    have e₁ : (key₂ (c₃ o)).1 = (key₂ (c₃ o')).1 :=
      hinj₁ _ _ (congrArg Subtype.val (congrArg Prod.fst h'))
    have e₂ : (key₂ (c₃ o)).2 = (key₂ (c₃ o')).2 :=
      hinj₁' _ _ (congrArg Subtype.val (congrArg Prod.snd h'))
    have e₃ : c₃ o = c₃ o' := hinj₂ _ _ (Prod.ext e₁ e₂)
    exact hinj₃ o o' (congrArg Subtype.val e₃)
  have hsurj : ∀ kl : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}, ∃ o, (⟨fw o, hcompat o⟩ : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}) = kl := by
    rintro ⟨⟨k, l⟩, v, e₁, e₂, -, hfk, hgl⟩
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ o₁
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' o₂
    rw [ho₁] at hsf
    rw [ho₂] at hsg
    have hfk' : StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] sf
        (pairValues (v 0) e₁) := by
      rw [← starAt_eq_of_eq_some hsf]
      exact hfk
    have hgl' : StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] sg
        (pairValues (v 0) e₂) := by
      rw [← starAt_eq_of_eq_some hsg]
      exact hgl
    have hx : IsValue S A (v 0) := hvalf hsf hfk'
    have hG₁ : StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G₁.starAt o₁)
        (pairValues (pairTerm (v 0) (v 0)) e₁) := (hrel₁ _).mpr ⟨v 0, v 0, hx, rfl, hfk'⟩
    have hG₂ : StarJointRel S (projLoc A C) (rootSite 5) [rootSite 1] (G₂.starAt o₂)
        (pairValues (pairTerm (v 0) (v 0)) e₂) := (hrel₁' _).mpr ⟨v 0, v 0, hx, rfl, hgl'⟩
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁ _).mp hG₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂ _).mp hG₂
    obtain ⟨c, hc⟩ := hcov₂ o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    obtain ⟨-, -, hrel₂⟩ := per₂ c
    have hFc : StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
        (pairValues (pairTerm (v 0) (v 0)) (pairTerm e₁ e₂)) :=
      (hrel₂ _).mpr ⟨e₁, e₂, rfl, by rw [hc]; exact hG₁, by rw [hc]; exact hG₂⟩
    obtain ⟨o, ho⟩ := hon₃ c.val (F.starAt c) (v 0) (pairTerm e₁ e₂)
      (Option.some_get c.property).symm hFc
    have hco : c₃ o = c := Subtype.ext ho
    refine ⟨o, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · show key₁ (key₂ (c₃ o)).1 = k.val
      rw [hco, hc]
      exact ho₁
    · show key₁' (key₂ (c₃ o)).2 = l.val
      rw [hco, hc]
      exact ho₂
  refine ⟨IndexBijection.ofBijective (fun o => ⟨fw o, hcompat o⟩) hinj hsurj,
    fun o => ⟨hrelE o, fun kl => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · subst h
    exact hrelE o
  · obtain ⟨v, e₁, e₂, hv1, hfk, hgl⟩ := kl.2
    obtain ⟨e₁', e₂', -, hfk', hgl'⟩ := (hrelE o v).mp ((h v).mpr ⟨e₁, e₂, hv1, hfk, hgl⟩)
    have hk : (fw o).1 = kl.1.1 := Subtype.ext (eq_of_starJointRel_input hA₁ hf
      (Option.some_get (fw o).1.property).symm (Option.some_get kl.1.1.property).symm hfk' hfk
      rfl)
    have hl : (fw o).2 = kl.1.2 := Subtype.ext (eq_of_starJointRel_input hA₂ hg
      (Option.some_get (fw o).2.property).symm (Option.some_get kl.1.2.property).symm hgl' hgl
      rfl)
    exact Subtype.ext (Prod.ext hk hl)

variable (S) in
/-- **The joint relation of a star of `f × g`** (support; ledger S0.sequent): the tuples
`(pair(c, d), pair(e₁, e₂))` with `(c, e₁)` a tuple of the first star, at `L₁`, and `(d, e₂)` of
the second, at `L₂`, the two factors independent. -/
def ProdStarRel (L₁ L₂ : Location S) (s₁ s₂ : RawStar signature) (v : Nat → Term signature) :
    Prop :=
  ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
    StarJointRel S L₁ (rootSite 0) [rootSite 1] s₁ (pairValues c e₁) ∧
    StarJointRel S L₂ (rootSite 0) [rootSite 1] s₂ (pairValues d e₂)

/-- **Every `f × g`'s occurrences correspond one to one to all the ordered pairs of branches of
`f` and `g`, each occurrence's relation the pair's independent product** (support; ledger
S0.exec; `prodTwice_bijection` with two arrows, by relations): for every execution of `f ∘ π₁` and
of `g ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and variants, a
bijection of `F`'s occurrences with the pairs `(k, l)` of a star of `f` and a star of `g`, such
that the relation of each occurrence's star is `ProdStarRel` of its pair; the bijection is
characterised by that, so it is unique. Every pair is matched, compatible or not: the projections'
guards `pair(π_k, y)` and `pair(x, γ_l)` always meet. Only the pairing's diagonal cut restricts the
pairs to the compatible ones (`pairing_bijection`). -/
theorem prodOf_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    ∃ e : IndexBijection F.Occurrence (f.Occurrence × g.Occurrence),
      ∀ c, (∀ v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
          v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (e.forward c).1) (g.starAt (e.forward c).2) v) ∧
        ∀ kl, e.forward c = kl ↔
          ∀ v, (StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
            v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
              (g.starAt kl.2) v) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key₂, hinj₂, hcov₂, hstar₂⟩ := hF
  obtain ⟨-, hU₁, -⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨-, hU₂, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  have per₂ := jointRefinement_star_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
    hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hstar₂
  obtain ⟨key₁, hinj₁, hon₁, hper₁⟩ := projCut_execution_keys O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨key₁', hinj₁', hon₁', hper₁'⟩ :=
    projCut_execution_keys O K hinh true hA₂ hC hg hgne hG₂
  have hf1 : ∀ o₁, (f (key₁ o₁)).isSome = true := fun o₁ => by
    obtain ⟨s, hs, -⟩ := hper₁ o₁
    rw [hs]
    rfl
  have hg1 : ∀ o₂, (g (key₁' o₂)).isSome = true := fun o₂ => by
    obtain ⟨s, hs, -⟩ := hper₁' o₂
    rw [hs]
    rfl
  let fw : F.Occurrence → f.Occurrence × g.Occurrence := fun c =>
    (⟨key₁ (key₂ c).1, hf1 _⟩, ⟨key₁' (key₂ c).2, hg1 _⟩)
  have hvalf : ∀ {s : RawStar signature} {k : Nat} {x e₁ : Term signature}, f k = some s →
      StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] s (pairValues x e₁) →
      IsValue S A x := fun {s k x e₁} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB)
      ((jointRel_singleton_iff (arrowShape_of_rcShaped hA₁ hB hf) (pairValues x e₁)).mp
        ⟨k, s, hs, h⟩)).1
  have hvalg : ∀ {s : RawStar signature} {k : Nat} {x e₂ : Term signature}, g k = some s →
      StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] s (pairValues x e₂) →
      IsValue S A x := fun {s k x e₂} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₂)
      (arrowLocation_sortAt_output.trans hC)
      ((jointRel_singleton_iff (arrowShape_of_rcShaped hA₂ hC hg) (pairValues x e₂)).mp
        ⟨k, s, hs, h⟩)).1
  -- every star of `f` and of `g` has a tuple, read off a star of the projections' executions
  have hftuple : ∀ k : f.Occurrence, ∃ x e, StarJointRel S (arrowLocation κ₁ a b) (rootSite 0)
      [rootSite 1] (f.starAt k) (pairValues x e) := fun k => by
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨sf, hsf, hsh, hrel₁⟩ := hper₁ o₁
    obtain ⟨Γ, hΓ⟩ := hU₁.1 o₁.val (G₁.starAt o₁) (Option.some_get o₁.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    obtain ⟨c, -, -, -, hc⟩ := (hrel₁ w).mp hw
    rw [ho₁] at hsf
    exact ⟨c, w 1, by rw [starAt_eq_of_eq_some hsf]; exact hc⟩
  have hgtuple : ∀ l : g.Occurrence, ∃ x e, StarJointRel S (arrowLocation κ₂ a b) (rootSite 0)
      [rootSite 1] (g.starAt l) (pairValues x e) := fun l => by
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sg, hsg, hsh, hrel₁'⟩ := hper₁' o₂
    obtain ⟨Γ, hΓ⟩ := hU₂.1 o₂.val (G₂.starAt o₂) (Option.some_get o₂.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    obtain ⟨c, -, -, -, hc⟩ := (hrel₁' w).mp hw
    rw [ho₂] at hsg
    exact ⟨c, w 1, by rw [starAt_eq_of_eq_some hsg]; exact hc⟩
  -- the relation of each occurrence, through the two keys
  have hrelF : ∀ c v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1]
      (F.starAt c) v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
        (f.starAt (fw c).1) (g.starAt (fw c).2) v := by
    intro c v
    obtain ⟨-, -, hrel₂⟩ := per₂ c
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ (key₂ c).1
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' (key₂ c).2
    have hfs : f.starAt (fw c).1 = sf := starAt_eq_of_eq_some hsf
    have hgs : g.starAt (fw c).2 = sg := starAt_eq_of_eq_some hsg
    rw [hrel₂]
    unfold ProdStarRel
    rw [hfs, hgs]
    constructor
    · rintro ⟨e₁, e₂, hv1, hG₁, hG₂⟩
      obtain ⟨c₁, d₁, -, hcd, hc⟩ := (hrel₁ _).mp hG₁
      obtain ⟨c₂, d₂, -, hcd', hc'⟩ := (hrel₁' _).mp hG₂
      have e₀ : pairTerm c₁ d₁ = pairTerm d₂ c₂ := hcd.symm.trans hcd'
      obtain ⟨-, e₀₂⟩ := pairTerm_inj e₀
      refine ⟨c₁, d₁, e₁, e₂, hcd, hv1, hc, ?_⟩
      rw [e₀₂]
      exact hc'
    · rintro ⟨c₁, d₁, e₁, e₂, hv0, hv1, hc, hd⟩
      exact ⟨e₁, e₂, hv1, (hrel₁ _).mpr ⟨c₁, d₁, hvalg hsg hd, hv0, hc⟩,
        (hrel₁' _).mpr ⟨d₁, c₁, hvalf hsf hc, hv0, hd⟩⟩
  have hinj : Function.Injective fw := by
    intro c c' h
    have e₁ : (key₂ c).1 = (key₂ c').1 :=
      hinj₁ _ _ (congrArg Subtype.val (congrArg Prod.fst h))
    have e₂ : (key₂ c).2 = (key₂ c').2 :=
      hinj₁' _ _ (congrArg Subtype.val (congrArg Prod.snd h))
    exact hinj₂ _ _ (Prod.ext e₁ e₂)
  have hsurj : ∀ kl : f.Occurrence × g.Occurrence, ∃ c, fw c = kl := by
    rintro ⟨k, l⟩
    obtain ⟨x₁, e₁, hk⟩ := hftuple k
    obtain ⟨x₂, e₂, hl⟩ := hgtuple l
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ o₁
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' o₂
    rw [ho₁] at hsf
    rw [ho₂] at hsg
    have hk' : StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] sf
        (pairValues x₁ e₁) := by
      rw [← starAt_eq_of_eq_some hsf]
      exact hk
    have hl' : StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] sg
        (pairValues x₂ e₂) := by
      rw [← starAt_eq_of_eq_some hsg]
      exact hl
    have hG₁ : StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G₁.starAt o₁)
        (pairValues (pairTerm x₁ x₂) e₁) := (hrel₁ _).mpr ⟨x₁, x₂, hvalg hsg hl', rfl, hk'⟩
    have hG₂ : StarJointRel S (projLoc A C) (rootSite 5) [rootSite 1] (G₂.starAt o₂)
        (pairValues (pairTerm x₁ x₂) e₂) := (hrel₁' _).mpr ⟨x₂, x₁, hvalf hsf hk', rfl, hl'⟩
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁ _).mp hG₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂ _).mp hG₂
    obtain ⟨c, hc⟩ := hcov₂ o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    refine ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show key₁ (key₂ c).1 = k.val
      rw [hc]
      exact ho₁
    · show key₁' (key₂ c).2 = l.val
      rw [hc]
      exact ho₂
  refine ⟨IndexBijection.ofBijective fw hinj hsurj, fun c => ⟨hrelF c, fun kl => ⟨fun h => ?_,
    fun h => ?_⟩⟩⟩
  · subst h
    exact hrelF c
  · obtain ⟨x₁, e₁, hk⟩ := hftuple kl.1
    obtain ⟨x₂, e₂, hl⟩ := hgtuple kl.2
    obtain ⟨c₁, d₁, e₁', e₂', h0, -, hk', hl'⟩ := (hrelF c (pairValues (pairTerm x₁ x₂)
      (pairTerm e₁ e₂))).mp ((h _).mpr ⟨x₁, x₂, e₁, e₂, rfl, rfl, hk, hl⟩)
    have h0' : pairTerm x₁ x₂ = pairTerm c₁ d₁ := h0
    obtain ⟨hc₁, hd₁⟩ := pairTerm_inj h0'
    have hk₁ : (fw c).1 = kl.1 := Subtype.ext (eq_of_starJointRel_input hA₁ hf
      (Option.some_get (fw c).1.property).symm (Option.some_get kl.1.property).symm hk' hk
      hc₁.symm)
    have hl₁ : (fw c).2 = kl.2 := Subtype.ext (eq_of_starJointRel_input hA₂ hg
      (Option.some_get (fw c).2.property).symm (Option.some_get kl.2.property).symm hl' hl
      hd₁.symm)
    exact Prod.ext hk₁ hl₁

end Correspondence

/-! ## Item 3, literal determinacy: output variables, through the three cuts -/

/-- **The variables of `pair(u, v)` are those of `u` and of `v`** (support; ledger L.encoding).
-/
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

/-- **The variables of a star's `−o` payloads occur in its `+i` payloads** (support; ledger
S0.sequent; B19's determinacy, read star by star at two sites, every variable counted): what an
execution's output star inherits from its first star and its hub. At the arrows' sites, on a typed
star, it is determinacy (`determinate_iff_outputs`). -/
def OutputVarsInInput (i o : StableSite) (s : RawStar signature) : Prop :=
  ∀ j j' π t, s.2 j = LocalisedStellar.siteRay true i π →
    s.2 j' = LocalisedStellar.siteRay false o t → ∀ x, t.HasVar x → π.HasVar x

/-- **Variants keep it** (support; ledger S0.sequent): a permutation of the variables carries the
inclusion of variables over. No choice. -/
theorem OutputVarsInInput.variant {i o : StableSite} {s s' : RawStar signature}
    (h : OutputVarsInInput i o s') (hv : s.Variant s') : OutputVarsInInput i o s := by
  obtain ⟨e, ρ, hρ⟩ := hv
  intro j j' π t hj hj' x hx
  have h₁ : s'.2 (e.forward j) = LocalisedStellar.siteRay true i (Term.rename ρ.forward π) := by
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  have h₂ : s'.2 (e.forward j') = LocalisedStellar.siteRay false o (Term.rename ρ.forward t) := by
    rw [← hρ, hj', LocalisedStellar.rename_siteRay]
  obtain ⟨y, hy, hyx⟩ := exists_of_hasVar_rename (h _ _ _ _ h₁ h₂ _ (hx.rename ρ.forward))
  have hyx' : y = x := by
    have := congrArg ρ.backward hyx
    rwa [ρ.leftInv, ρ.leftInv] at this
  rwa [hyx'] at hy

/-- **A joint star of two determinate arrow stars has its output's variables in its guard**
(support; ledger S0.sequent): the first output's variables are the first guard's, under the
first scope's image, and the second's the second guard's, whose image is the first's, the
unifier solving their equation. No choice. -/
theorem outputVarsInInput_jointStar {p o' : StableSite} {π₁ π₂ t₁ t₂ : Term signature}
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (h₁ : ∀ x, t₁.HasVar x → π₁.HasVar x) (h₂ : ∀ x, t₂.HasVar x → π₂.HasVar x) :
    OutputVarsInInput p o' (jointStar p o' u t₁ t₂) := by
  intro j j' π t hj hj' x hx
  rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
    rcases jointStar_ray_cases u t₁ t₂ j' with ⟨-, he'⟩ | ⟨-, he'⟩ <;> rw [he'] at hj'
    · exact absurd (LocalisedStellar.siteRay_inj hj').1 (by decide)
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj'
      rcases hasVar_pairTerm.mp hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
        exact FreeTermLifts.hasVar_subst.mpr ⟨y, h₁ y hy, hxy⟩
      · obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
        rw [jointAt_solves u]
        exact FreeTermLifts.hasVar_subst.mpr ⟨y, h₂ y hy, hxy⟩
  · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)

namespace HubChain.Line

variable {U : RawConstellation signature} {H : HubChain U} {δ : LinkDiagram U DualD}
  (l : H.Line δ)

/-- **The output star of a line has its output's variables in its input** (support; ledger
S0.exec), when the input comes from the hub and the output from the first star, the first star's
output variables lie in its right port's payload, and the hub's left port's variables lie in its
free payload: the principal solution equates the two ports' images across the wire. -/
theorem outputVarsInInput {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {i o : StableSite}
    (hin₀ : ∀ p π, ¬ H.Free₀ (δ.map.vertex l.v₀) p (LocalisedStellar.siteRay true i π))
    (houtH : ∀ p t, ¬ H.FreeHub p (LocalisedStellar.siteRay false o t))
    (hfirst : ∀ p tR q t, H.C.RPort (δ.map.vertex l.v₀) p tR →
      H.Free₀ (δ.map.vertex l.v₀) q (LocalisedStellar.siteRay false o t) →
      ∀ x, t.HasVar x → tR.HasVar x)
    (hhub : ∀ q tL p g, H.C.LPort H.hub q tL →
      H.FreeHub p (LocalisedStellar.siteRay true i g) → ∀ x, tL.HasVar x → g.HasVar x) :
    OutputVarsInInput i o (δ.outputStar u Lcut) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  have ray := l.outputStar_ray SC hsat u hΓv hσs hσn
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hlt : H.C.slot (δ.map.vertex l.v₀) + 1 < H.C.n := by rw [l.slot₀, H.three]; decide
  obtain ⟨pR, tR, hpR⟩ := H.C.right _ (δ.map.vertexDefined l.v₀) hlt
  have hR : H.C.RPort (δ.map.vertex l.v₀) pR tR := ⟨hlt, hpR⟩
  have hgt : 0 < H.C.slot H.hub := by rw [H.slot_hub]; decide
  obtain ⟨qL, tL, hqL⟩ := H.C.left H.hub H.hub_occurs hgt
  have hL : H.C.LPort H.hub qL tL := ⟨hgt, hqL⟩
  have hlink : Term.subst (δ.solutionAt u l.v₀) tR = Term.subst (δ.solutionAt u l.v₂) tL :=
    (hsol.1 pR tR hR).trans (hsol.2 qL tL hL)
  intro j j' π t hj hj' x hx
  rcases (ray j).2 with ⟨p, y, hy, -, -, he, hs⟩ | ⟨p, y, hy, -, -, he, hs⟩
  · rw [he] at hj
    obtain ⟨π₀, rfl, -⟩ := hs true i π hj
    exact absurd hy (hin₀ p π₀)
  · rw [he] at hj
    obtain ⟨g, rfl, rfl⟩ := hs true i π hj
    rcases (ray j').2 with ⟨p', y', hy', -, -, he', hs'⟩ | ⟨p', y', hy', -, -, he', hs'⟩
    · rw [he'] at hj'
      obtain ⟨t₀, rfl, rfl⟩ := hs' false o t hj'
      obtain ⟨z, hz, hxz⟩ := exists_hasVar_of_hasVar_subst hx
      have hxR : (Term.subst (δ.solutionAt u l.v₀) tR).HasVar x :=
        FreeTermLifts.hasVar_subst.mpr ⟨z, hfirst pR tR p' t₀ hR hy' z hz, hxz⟩
      rw [hlink] at hxR
      obtain ⟨w, hw, hxw⟩ := exists_hasVar_of_hasVar_subst hxR
      exact FreeTermLifts.hasVar_subst.mpr ⟨w, hhub qL tL p g hL hy w hw, hxw⟩
    · rw [he'] at hj'
      obtain ⟨t₀, rfl, -⟩ := hs' false o t hj'
      exact absurd hy' (houtH p' t₀)

end HubChain.Line

section Determinacy

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C τ : CaseSort S.Base}
  {f g F : RawConstellation signature}

/-- **Every execution of `f ∘ π_j` of a determinate `f` has its output's variables in its guard**
(support; ledger S0.exec): the line's first star is a star of `f`, whose output's variables lie in
its input, the right port, and the projection's left port `x` or `y` lies in `pair(x, y)`. For
every representative and principal solution, through `HubChain.execution_keys`. -/
theorem projCut_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    (hfd : ∀ k p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) (o : G.Occurrence) :
    OutputVarsInInput (rootSite 5) (rootSite 1) (G.starAt o) := by
  have hP : ∀ (δ : LinkDiagram (projCut a j f) DualD) (l : (projChain j hA hf hne).Line δ)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation), δ.CorrectSaturated →
      OutputVarsInInput (rootSite 5) (rootSite 1)
        (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) := by
    intro δ l u hδ
    obtain ⟨k, hk, -⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
    refine l.outputVarsInInput (projSorted hinh j hA hB hf hne) O K hinh hδ.2 u
      (fun p π h => ?_) (fun p t h => ?_) (fun p tR q t hR h x hx => ?_)
      (fun q tL p g' hL h x hx => ?_)
    · rw [hk] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases arrow_rays hA hf hx with ⟨π', he, -⟩ | ⟨t', he, -⟩ | hp
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by decide)
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact LocalisedStellar.siteRay_not_plain hp
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rw [hk] at hR h
      exact hfd k p q tR t (upChain_rPort_arrow.mp hR) (upChain_free₀.mp h).1 x hx
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      have hx' : j.toNat = x := hx
      subst hx'
      rw [hasVar_pairTerm]
      cases j
      · exact .inl rfl
      · exact .inr rfl
  obtain ⟨key, -, hkey, -⟩ := (projChain j hA hf hne).execution_keys hG
    (fun _ s => OutputVarsInInput (rootSite 5) (rootSite 1) s) hP
    (fun _ s s' hv h => h.variant hv)
  exact (hkey o).2.2

/-- **Every star of every `f × g` of determinate `f` and `g` has its output's variables in its
guard** (support; ledger S0.sequent): it is a variant of the joint star of two stars of the
projections' executions (`projCut_outputVarsInInput`, `outputVarsInInput_jointStar`). -/
theorem prodOf_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    (hfd : ∀ k p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hgd : ∀ k p q π t, g.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      g.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) (c : F.Occurrence) :
    OutputVarsInInput (rootSite 5) (rootSite 1) (F.starAt c) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, -, -, key, -, -, hstar⟩ := hF
  obtain ⟨π₁, t₁, π₂, t₂, ⟨p₁, q₁, hp₁, hq₁, -⟩, ⟨p₂, q₂, hp₂, hq₂, -⟩, u, hv⟩ := hstar c
  have v₁ := projCut_outputVarsInInput O K hinh false hA₁ hB hf hfne hfd hG₁ (key c).1
  have v₂ := projCut_outputVarsInInput O K hinh true hA₂ hC hg hgne hgd hG₂ (key c).2
  exact (outputVarsInInput_jointStar u (fun x hx => v₁ p₁ q₁ π₁ t₁ hp₁ hq₁ x hx)
    (fun x hx => v₂ p₂ q₂ π₂ t₂ hp₂ hq₂ x hx)).variant hv

/-- **Every execution of the pairing's cut against an `F` whose stars have their output's
variables in their guards has the same** (support; ledger S0.exec): the line's first star is a
star of `F`, its right port its guard, and `Diag_A`'s left port `pair(x, x)` has the variables of
its free payload `x`. -/
theorem pairingCut_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c)
    (hFv : ∀ c : F.Occurrence, OutputVarsInInput (rootSite 5) (rootSite 1) (F.starAt c))
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E)
    (o : E.Occurrence) : OutputVarsInInput (rootSite 0) (rootSite 1) (E.starAt o) := by
  have hP : ∀ (δ : LinkDiagram (diagInCut a F) DualD)
      (l : (pairingCutChain (a := a) hJ hT hne).Line δ)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation), δ.CorrectSaturated →
      OutputVarsInInput (rootSite 0) (rootSite 1)
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
    intro δ l u hδ
    obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hFc
    refine l.outputVarsInInput (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hδ.2 u
      (fun p π h => ?_) (fun p t h => ?_) (fun p tR q t hR h x hx => ?_)
      (fun q tL p g' hL h x hx => ?_)
    · rw [hc] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases hJ.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
      · exact absurd h5 (by decide)
      · cases h0
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rw [hc] at hR h
      have hR' := upChain_rPort_arrow.mp hR
      have hq' := (upChain_free₀.mp h).1
      obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hR')
      obtain ⟨j', hj', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq')
      have hv := hFv ⟨c, hFc⟩
      rw [starAt_eq_of_eq_some hs] at hv
      exact hv j j' tR t hj hj' x hx
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rcases hasVar_pairTerm.mp hx with hx | hx <;> exact hx
  obtain ⟨key, -, hkey, -⟩ := (pairingCutChain (a := a) hJ hT hne).execution_keys hE
    (fun _ s => OutputVarsInInput (rootSite 0) (rootSite 1) s) hP
    (fun _ s s' hv h => h.variant hv)
  exact (hkey o).2.2

end Determinacy

/-! ## Item 3: every pairing execution is a case-defined arrow, with relation `(f x, g x)` -/

section Closure

variable {κ₁ κ₂ κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {f g E : RawConstellation signature}

/-- **Every pairing execution of R_c-shaped members is an R_c-shaped member of `⊢ A^⊥, B × C`,
with relation `{(x, pair(e₁, e₂)) : (x, e₁) ∈ R_f, (x, e₂) ∈ R_g}`** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire; the review of #511, item 6, "closure"): for R_c-shaped members
`f : A → B` and `g : A → C`, every pairing execution, whatever its `f × g`, representatives and
principal solutions, is R_c-shaped (`rcShaped_of_arrowShape`: the shape, the typing, finite
support, a star at a value of `A`, which both relations reach, and pairwise disjoint guards from
its well-shaped splits) and exhaustive, so a member (IC6 on R_c-shaped arrows,
`arrowSequent_iff_exhaustiveAt`), every value of `A` being reached by both total relations. No
determinacy is used. -/
theorem pairing_rcShaped_member (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfm : arrowSequent κ₁ a b f) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgm : arrowSequent κ₂ a b g)
    (hA : κ a = some A) (hBC : κ b = some (.prod B C)) (hE : PairingExecution a f g E) :
    RcShaped κ (arrowPlacement a b) E ∧ arrowSequent κ a b E ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel genSignature (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨hAS, hU, hsp, hrel⟩ := pairing_execution SortOracle.gen SortCode.gen sortInhabited_gen
    hA₁ hB hf (exists_occurs_of_rcShaped hf) hA₂ hC hg (exists_occurs_of_rcShaped hg) hA hBC hE
  have hftot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hA₁ hB hf)).mp
    ((arrowSequent_iff_exhaustiveAt hA₁ hB hf).mp hfm)
  have hgtot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hA₂ hC hg)).mp
    ((arrowSequent_iff_exhaustiveAt hA₂ hC hg).mp hgm)
  obtain ⟨x₀, hx₀⟩ := sortInhabited_gen A
  obtain ⟨e₁, he₁⟩ := hftot x₀ hx₀
  obtain ⟨e₂, he₂⟩ := hgtot x₀ hx₀
  obtain ⟨k, s, -, hs, -⟩ := (hrel x₀ (pairTerm e₁ e₂)).mpr ⟨e₁, e₂, rfl, he₁, he₂⟩
  have hEne : ∃ k, Occurs E k := ⟨k, by show (E k).isSome = true; rw [hs]; rfl⟩
  have hcti := (arrowLocation_isCaseTyped hA hBC).1
  have hshaped : RcShaped κ (arrowPlacement a b) E :=
    rcShaped_of_arrowShape hA hBC hAS hU.1 hU.2 hEne fun {k k' p p' π π'} hne h h' =>
      hsp.disjoint k k' (rootSite 0) ⟨hcti, ⟨p, π, h⟩, k', fun e => hne e.symm, ⟨p', π', h'⟩⟩
        ⟨hcti, ⟨p', π', h'⟩, k, hne, ⟨p, π, h⟩⟩ hne p p' π π' h h'
  refine ⟨hshaped, (arrowSequent_iff_exhaustiveAt hA hBC hshaped).mpr
    ((exhaustiveAt_iff_arrowRel hAS).mpr fun x hx => ?_), hrel⟩
  obtain ⟨y₁, hy₁⟩ := hftot x hx
  obtain ⟨y₂, hy₂⟩ := hgtot x hx
  exact ⟨_, (hrel x _).mpr ⟨y₁, y₂, rfl, hy₁, hy₂⟩⟩

/-- **Every pairing execution of case-defined arrows is itself a case-defined arrow `A → B × C`,
with relation `{(x, pair(f x, g x))}`** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire; the review of #511, item 6, "closure"; TFb record 7230026267 §2, l. 58: "Existence is by
membership"): an R_c-shaped member (`pairing_rcShaped_member`), and literally determinate, not
only `≃_c` to a determinate arrow (#492's `freshNormal` is not needed): a variable of an output
payload goes back, through `Diag_A`'s `pair(x, x)`, to the guard of its star of `f × g`, and
through the joint star to the guard of one of its stars of `f ∘ π₁` or `g ∘ π₂`, and through the
projection to a star of `f` or `g`, which is determinate
(`pairingCut_outputVarsInInput`, `prodOf_outputVarsInInput`, `projCut_outputVarsInInput`, with
`determinate_iff_outputs`). For every `f × g`, every representative and every principal
solution. -/
theorem pairing_caseArrow (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : CaseArrow κ₁ a b f)
    (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C) (hg : CaseArrow κ₂ a b g) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) (hE : PairingExecution a f g E) :
    CaseArrow κ a b E ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel genSignature (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  obtain ⟨hshaped, hmem, hrel⟩ :=
    pairing_rcShaped_member hA₁ hB hfs hf.2 hA₂ hC hgs hg.2 hA hBC hE
  refine ⟨⟨⟨hshaped, ?_⟩, hmem⟩, hrel⟩
  refine (determinate_iff_outputs hA hBC hshaped).mpr ?_
  intro k p q π t hp hq x hx
  obtain ⟨F, hF, hE'⟩ := hE
  have hfne := exists_occurs_of_rcShaped hfs
  have hgne := exists_occurs_of_rcShaped hgs
  have hFv := prodOf_outputVarsInInput SortOracle.gen SortCode.gen sortInhabited_gen hA₁ hB hfs
    hfne hA₂ hC hgs hgne ((determinate_iff_outputs hA₁ hB hfs).mp hf.1.determinate)
    ((determinate_iff_outputs hA₂ hC hgs).mp hg.1.determinate) hF
  obtain ⟨hJ, hU, -, hFne, -⟩ := prodOf_execution SortOracle.gen SortCode.gen sortInhabited_gen
    hA₁ hB hfs hfne hA₂ hC hgs hgne hF
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
  have hEv := pairingCut_outputVarsInInput SortOracle.gen SortCode.gen sortInhabited_gen hA hBC hJ
    hU.1 hFne hFv hE' ⟨k, by rw [hs]; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hEv
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨j', hj', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact hEv j j' π t hj hj' x hx

/-- **Item 4, witness independence: any two pairing executions are `≃_c`, and their class does not
depend on the factors' representatives** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire; the review of #511, item 6): for case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing
execution of `f` and `g`, for every `f × g`, is `≃_c` to every pairing execution of `f'` and `g'`,
at `⊢ A^⊥, B × C`. With `f = f'` and `g = g'`, any two executions are `≃_c`. All four relations
read through D1-b (`equivC_iff_arrowRel`): the pairings' relations pair those of their factors,
which `≃_c` keeps. -/
theorem pairing_congr {f' g' E' : RawConstellation signature} (hA₁ : κ₁ a = some A)
    (hB : κ₁ b = some B) (hf : CaseArrow κ₁ a b f) (hf' : CaseArrow κ₁ a b f')
    (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C) (hg : CaseArrow κ₂ a b g)
    (hg' : CaseArrow κ₂ a b g') (hA : κ a = some A) (hBC : κ b = some (.prod B C))
    (hff : EquivC (arrowLocation κ₁ a b) f f') (hgg : EquivC (arrowLocation κ₂ a b) g g')
    (hE : PairingExecution a f g E) (hE' : PairingExecution a f' g' E') :
    EquivC (arrowLocation κ a b) E E' := by
  obtain ⟨hEc, hrel⟩ := pairing_caseArrow hA₁ hB hf hA₂ hC hg hA hBC hE
  obtain ⟨hE'c, hrel'⟩ := pairing_caseArrow hA₁ hB hf' hA₂ hC hg' hA hBC hE'
  have hfr := (equivC_iff_arrowRel SortOracle.gen hA₁ hB hf.1.toRcShaped hf'.1.toRcShaped
    (exists_occurs_of_rcShaped hf.1.toRcShaped) (exists_occurs_of_rcShaped hf'.1.toRcShaped)).mp
    hff
  have hgr := (equivC_iff_arrowRel SortOracle.gen hA₂ hC hg.1.toRcShaped hg'.1.toRcShaped
    (exists_occurs_of_rcShaped hg.1.toRcShaped) (exists_occurs_of_rcShaped hg'.1.toRcShaped)).mp
    hgg
  refine (equivC_iff_arrowRel SortOracle.gen hA hBC hEc.1.toRcShaped hE'c.1.toRcShaped
    (exists_occurs_of_rcShaped hEc.1.toRcShaped)
    (exists_occurs_of_rcShaped hE'c.1.toRcShaped)).mpr fun x y => ?_
  rw [hrel, hrel']
  exact ⟨fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mp h₁, (hgr x e₂).mp h₂⟩,
    fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mpr h₁, (hgr x e₂).mpr h₂⟩⟩

end Closure

/-! ## The projections as case-defined arrows -/

/-- **The projection `π_j` from `B × C`, as an arrow at the arrows' placement** (support; ledger
S1.syntax; TFb record 7230026267 §2, l. 59): `[+(0)(pair(x, y)), −(1)(x)]` for `j = false`, `π₁`,
and `[+(0)(pair(x, y)), −(1)(y)]` for `j = true`, `π₂` (`projArrow_false`, `projArrow_true`): the
supplied `projFirstStar` and `projSecondStar` from `(0, [])` to `(1, [])`, where `M_c^gen`'s
arrows sit, indexed by `j` as `projHub` indexes them at the hub's sites. No new syntax. -/
def projArrow (j : Bool) : RawConstellation signature :=
  twoRayStar (rootSite 0) (pairTerm X (.var 1)) (rootSite 1) (.var j.toNat)

/-- **`π₁` is the supplied `projFirstStar`** (support; ledger S1.syntax), by definition. -/
theorem projArrow_false : projArrow false = projFirstStar (rootSite 0) (rootSite 1) := rfl

/-- **`π₂` is the supplied `projSecondStar`** (support; ledger S1.syntax), by definition. -/
theorem projArrow_true : projArrow true = projSecondStar (rootSite 0) (rootSite 1) := rfl

/-- **The factor that `π_j` reads** (support; ledger S0.sorts): `B` for `j = false`, `C` for
`j = true`. -/
def projSort (j : Bool) (B C : CaseSort genSignature.Base) : CaseSort genSignature.Base :=
  if j then C else B

section Projections

variable {B C : CaseSort genSignature.Base}

/-- **The context of a projection** (support; ledger S0.universe): `x : B`, `y : C`. -/
def projArrowCtx (B C : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun y => if y = 0 then some B else if y = 1 then some C else none

/-- **A projection has one star** (support; ledger S1.syntax): `[+(0)(pair(x, y)), −(1)(x_j)]`. -/
theorem projArrow_apply {j : Bool} {k : Nat} {s : RawStar signature} (h : projArrow j k = some s) :
    k = 0 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (.var 1)),
      LocalisedStellar.siteRay false (rootSite 1) (.var j.toNat)] := by
  match k, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | k + 1, h => simp [projArrow, twoRayStar, RawConstellation.ofList] at h

/-- **A projection's star is typed at `⊢ (B × C)^⊥, B` or `C`** (support; ledger S0.universe). -/
theorem projArrow_typed (j : Bool) :
    ∀ i, RayTyped genSignature (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1)
      (projArrowCtx B C)
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (.var 1)),
        LocalisedStellar.siteRay false (rootSite 1) (.var j.toNat)]).2 i)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, _, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨.prod B C, rfl, .pair (.var ⟨rfl, sortInhabited_gen B⟩)
        (.var ⟨rfl, sortInhabited_gen C⟩)⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, _, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨projSort j B C, rfl, .var ⟨by cases j <;> rfl, sortInhabited_gen _⟩⟩⟩
  | ⟨n + 2, h⟩ => absurd h (by simp [listStar])

/-- **The relation of `π_j`** (support; ledger S0.sequent): `(pair(b, c), b)` for `π₁` and
`(pair(b, c), c)` for `π₂`, `b` and `c` values. -/
theorem arrowRel_projArrow (j : Bool) (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1)
        (rootSite 0) (rootSite 1) (projArrow j) x y ↔
      ∃ c d, x = pairTerm c d ∧ IsValue genSignature B c ∧ IsValue genSignature C d ∧
        y = (if j then d else c) := by
  constructor
  · intro h
    have hv := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) h).1
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, hπ, ht⟩ := h
    obtain ⟨rfl, rfl⟩ := projArrow_apply hs
    have hπX : π = pairTerm X (.var 1) := by
      match p, hp with
      | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
      | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
    have htX : t = .var j.toNat := by
      match q, hq with
      | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
      | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
    subst hπX htX
    rw [subst_pairTerm] at hπ
    rw [← hπ] at hv
    obtain ⟨hc, hd⟩ := isValue_pair_inv hv
    refine ⟨_, _, hπ.symm, hc, hd, ?_⟩
    rw [← ht]
    cases j <;> rfl
  · rintro ⟨c, d, rfl, hc, hd, rfl⟩
    refine ⟨0, _, projArrowCtx B C, rfl, projArrow_typed j, ⟨0, by simp [listStar]⟩,
      ⟨1, by simp [listStar]⟩, _, _, rfl, rfl, fun y => if y = 0 then c else d, fun y s hy => ?_,
      ?_, ?_⟩
    · by_cases hy0 : y = 0
      · subst hy0
        cases hy
        exact hc
      · by_cases hy1 : y = 1
        · subst hy1
          cases hy
          exact hd
        · simp [projArrowCtx, hy0, hy1] at hy
    · rw [subst_pairTerm]
      rfl
    · cases j <;> rfl

/-- **The projection `π_j` is a case-defined arrow `B × C → B` or `→ C`** (generated; ledger
G1.comp, given S0.* and S1.syntax): one star, R_c-shaped (`rcShaped_of_arrowShape`),
determinate, its output variable occurring in `pair(x, y)`, and exhaustive, every value of `B × C`
being a pair of values (`isValue_prod_inv`), so a member (IC6 on R_c-shaped arrows). -/
theorem caseArrow_projArrow (j : Bool) :
    CaseArrow (arrowTyping (.prod B C) (projSort j B C)) 0 1 (projArrow j) := by
  have hoccurs : ∀ {k}, Occurs (projArrow j) k → k = 0 := fun hk => twoRayStar_isSome hk
  have h00 : (projArrow j).rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (.var 1))) :=
    twoRayStar_rayRef_zero
  have h01 : (projArrow j).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (.var j.toNat)) :=
    twoRayStar_rayRef_one
  have hshape : ArrowShape (rootSite 0) (rootSite 1) (projArrow j) :=
    ⟨fun {k p c ℓ u} h => by
        rcases (twoRayStar_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨0, _, h00⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨1, _, h01⟩,
      fun {k p p' c ℓ u u'} h h' => by
        rcases (twoRayStar_rayRef h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (twoRayStar_rayRef h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl⟩
  have htyped : Typed genSignature (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1)
      (projArrow j) := fun k s hs => by
    obtain ⟨rfl, rfl⟩ := projArrow_apply hs
    exact ⟨_, projArrow_typed j⟩
  have hshaped : RcShaped (arrowTyping (.prod B C) (projSort j B C)) (arrowPlacement 0 1)
      (projArrow j) :=
    rcShaped_of_arrowShape rfl rfl hshape htyped ⟨1, fun k hk => by rw [hoccurs hk]; decide⟩
      ⟨0, rfl⟩ fun hne h h' =>
        absurd ((twoRayStar_rayRef h).1.trans (twoRayStar_rayRef h').1.symm) hne
  refine ⟨⟨hshaped, ?_⟩, (arrowSequent_iff_exhaustiveAt rfl rfl hshaped).mpr
    ((exhaustiveAt_iff_arrowRel hshape).mpr fun v hv => ?_)⟩
  · refine (determinate_iff_outputs rfl rfl hshaped).mpr ?_
    intro k p q π t hp hq x hx
    rcases (twoRayStar_rayRef hp).2 with ⟨-, he⟩ | ⟨-, he⟩
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rcases (twoRayStar_rayRef hq).2 with ⟨-, he'⟩ | ⟨-, he'⟩
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        have hx' : j.toNat = x := hx
        subst hx'
        rw [hasVar_pairTerm]
        cases j
        · exact .inl rfl
        · exact .inr rfl
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv hv
    exact ⟨_, (arrowRel_projArrow j _ _).mpr ⟨c, d, rfl, hc, hd, rfl⟩⟩

end Projections

/-! ## Item 5: β and η, for every execution -/

section Laws

variable {A B C : CaseSort genSignature.Base} {f g h P E E₁ E₂ : RawConstellation signature}

/-- **The pairing at the fixed typing is a case-defined arrow, with relation `(f x, g x)`**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire): `pairing_caseArrow` at
`arrowTyping A B`, `arrowTyping A C` and `arrowTyping A (B × C)`, the input atom `0` and the
output atom `1`. -/
theorem pairing_caseArrow_arrowTyping (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hP : PairingExecution 0 f g P) :
    CaseArrow (arrowTyping A (.prod B C)) 0 1 P ∧
      ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1) (rootSite 0)
          (rootSite 1) P x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
            f x e₁ ∧
          ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0) (rootSite 1)
            g x e₂ :=
  pairing_caseArrow rfl rfl hf rfl rfl hg rfl rfl hP

/-- **Witness independence at the fixed typing** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire): `pairing_congr` at `arrowTyping A B`, `arrowTyping A C` and
`arrowTyping A (B × C)`: for case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing execution of
`f` and `g` is `≃_c` to every pairing execution of `f'` and `g'`. -/
theorem pairing_congr_arrowTyping {f' g' P' : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hf' : CaseArrow (arrowTyping A B) 0 1 f')
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hg' : CaseArrow (arrowTyping A C) 0 1 g')
    (hff : EquivC (arrowLocation (arrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowTyping A C) 0 1) g g') (hP : PairingExecution 0 f g P)
    (hP' : PairingExecution 0 f' g' P') :
    EquivC (arrowLocation (arrowTyping A (.prod B C)) 0 1) P P' :=
  pairing_congr rfl rfl hf hf' rfl rfl hg hg' rfl rfl hff hgg hP hP'

/-- **Pairings exist, with principal unifiers** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU): for case-defined `f : A → B` and `g : A → C` at the fixed typing, an `f × g`,
an execution of its cut against `Diag_A` for every `f × g`, and so a pairing execution
(`pairing_exists_execution`). `HMGU` enters here, and in the existence of the composites of the
laws (`pairingLaws_executions`), only. -/
theorem exists_pairingExecution (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) :
    (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ P, PairingExecution 0 f g P :=
  pairing_exists_execution hMGU SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
    hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg.1.toRcShaped
    (exists_occurs_of_rcShaped hg.1.toRcShaped)

/-- **`π₁` is a case-defined arrow `B × C → B`** (support; ledger G1.comp):
`caseArrow_projArrow` with `projSort` read off. -/
theorem caseArrow_projArrow_false :
    CaseArrow (arrowTyping (.prod B C) B) 0 1 (projArrow false) :=
  caseArrow_projArrow (C := C) false

/-- **`π₂` is a case-defined arrow `B × C → C`** (support; ledger G1.comp):
`caseArrow_projArrow` with `projSort` read off. -/
theorem caseArrow_projArrow_true :
    CaseArrow (arrowTyping (.prod B C) C) 0 1 (projArrow true) :=
  caseArrow_projArrow (B := B) true

/-- **β: `π₁ ∘ ⟨f, g⟩ ≃_c f` and `π₂ ∘ ⟨f, g⟩ ≃_c g`, for every execution** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire; TFb record 7230026267 §2, l. 63, "β by execution:
π_i∘⟨f₁, f₂⟩ ≃_c f_i"; the review of #511, item 6): for case-defined `f : A → B` and
`g : A → C`, every pairing execution `P` and every composite of `P` with `π₁` (resp. `π₂`), by
execution (`CompositeExecution`), is `≃_c` to `f` (resp. `g`). Lemma A gives the composite's
relation, `R_{π₁} ∘ R_P = {(x, e₁) : (x, pair(e₁, e₂)) ∈ R_P}`, which is `R_f`, `R_g` being total
(`g` a member); D1-b gives `≃_c`. Only `≃_c` is claimed: on the nose it holds only when `f`'s
guards are already the common refinement (TFb record, l. 63). Existence is
`pairingLaws_executions`. -/
theorem pairing_beta (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hP : PairingExecution 0 f g P) :
    (∀ E, CompositeExecution 1 P (projArrow false) E →
        EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 P (projArrow true) E →
        EquivC (arrowLocation (arrowTyping A C) 0 1) E g := by
  obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hf hg hP
  have hftot := (valueFunction_arrowRel hf).2.1
  have hgtot := (valueFunction_arrowRel hg).2.1
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping hPc (caseArrow_projArrow_false (C := C)) hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hf).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨e₁, e₂, rfl, h₁, -⟩ := (hPrel x y).mp hy
      obtain ⟨c, d, hcd, -, -, rfl⟩ := (arrowRel_projArrow (C := C) false _ z).mp hyz
      obtain ⟨rfl, -⟩ := pairTerm_inj hcd
      exact h₁
    · intro hz
      obtain ⟨hx, hzB⟩ := (valueFunction_arrowRel hf).1 x z hz
      obtain ⟨e₂, he₂⟩ := hgtot x hx
      have he₂C := ((valueFunction_arrowRel hg).1 x e₂ he₂).2
      exact ⟨pairTerm z e₂, (hPrel x _).mpr ⟨z, e₂, rfl, hz, he₂⟩,
        (arrowRel_projArrow (C := C) false _ z).mpr ⟨z, e₂, rfl, hzB, he₂C, rfl⟩⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping hPc (caseArrow_projArrow_true (B := B)) hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hg).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨e₁, e₂, rfl, -, h₂⟩ := (hPrel x y).mp hy
      obtain ⟨c, d, hcd, -, -, rfl⟩ := (arrowRel_projArrow (B := B) true _ z).mp hyz
      obtain ⟨-, rfl⟩ := pairTerm_inj hcd
      exact h₂
    · intro hz
      obtain ⟨hx, hzC⟩ := (valueFunction_arrowRel hg).1 x z hz
      obtain ⟨e₁, he₁⟩ := hftot x hx
      have he₁B := ((valueFunction_arrowRel hf).1 x e₁ he₁).2
      exact ⟨pairTerm e₁ z, (hPrel x _).mpr ⟨e₁, z, rfl, he₁, hz⟩,
        (arrowRel_projArrow (B := B) true _ z).mpr ⟨e₁, z, rfl, he₁B, hzC, rfl⟩⟩

/-- **η: `⟨π₁ ∘ h, π₂ ∘ h⟩ ≃_c h`, for every execution** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire; TFb record 7230026267 §2, l. 65, "η by the repaired η-ref"; the review of
#511, item 6): for a case-defined `h : A → B × C`, every composite `E₁` of `h` with `π₁` and `E₂`
of `h` with `π₂`, by execution, and every pairing execution of `E₁` and `E₂`, is `≃_c` to `h`.
`E₁` and `E₂` are case-defined (Lemma A), so their pairing is (`pairing_caseArrow`); its relation
is `{(x, pair(b, c)) : (x, pair(b, c')) ∈ R_h, (x, pair(b', c)) ∈ R_h}`, which is `R_h`, `R_h`
being functional and its outputs pairs of values; D1-b gives `≃_c`. Here η comes from D1-b, the
relations' equality, rather than from TFb's η-ref; D1-b's sufficiency rests on F2's correspondence
theorem, whose corollary VH's repaired η-ref is. Existence is `pairingLaws_executions`. -/
theorem pairing_eta (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h)
    (h₁ : CompositeExecution 1 h (projArrow false) E₁)
    (h₂ : CompositeExecution 1 h (projArrow true) E₂) (hP : PairingExecution 0 E₁ E₂ P) :
    EquivC (arrowLocation (arrowTyping A (.prod B C)) 0 1) P h := by
  obtain ⟨hE₁c, hE₁rel⟩ := composite_arrowTyping hh (caseArrow_projArrow_false (C := C)) h₁
  obtain ⟨hE₂c, hE₂rel⟩ := composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂
  obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hE₁c hE₂c hP
  have hfun := (valueFunction_arrowRel hh).2.2
  refine (equivC_iff_arrowRel_arrowTyping hPc hh).mpr fun x y => ?_
  rw [hPrel]
  constructor
  · rintro ⟨e₁, e₂, rfl, hx₁, hx₂⟩
    obtain ⟨y₁, hy₁, hp₁⟩ := (hE₁rel x e₁).mp hx₁
    obtain ⟨y₂, hy₂, hp₂⟩ := (hE₂rel x e₂).mp hx₂
    obtain ⟨c, d, rfl, -, -, rfl⟩ := (arrowRel_projArrow (C := C) false _ _).mp hp₁
    obtain ⟨c', d', rfl, -, -, rfl⟩ := (arrowRel_projArrow (B := B) true _ _).mp hp₂
    obtain ⟨rfl, rfl⟩ := pairTerm_inj (hfun x _ _ hy₁ hy₂)
    exact hy₁
  · intro hy
    obtain ⟨-, hyv⟩ := (valueFunction_arrowRel hh).1 x y hy
    obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv hyv
    exact ⟨c, d, rfl, (hE₁rel x c).mpr ⟨_, hy, (arrowRel_projArrow (C := C) false _ _).mpr
      ⟨c, d, rfl, hc, hd, rfl⟩⟩, (hE₂rel x d).mpr ⟨_, hy,
      (arrowRel_projArrow (B := B) true _ _).mpr ⟨c, d, rfl, hc, hd, rfl⟩⟩⟩

/-- **The laws' constructions exist, with principal unifiers** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): for case-defined `f`, `g` and `h`, every pairing execution
of `f` and `g` has a composite with each projection, and `h` has composites with both projections
and a pairing of them; so neither β nor η, quantified over every execution, holds by vacuity. -/
theorem pairingLaws_executions (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h) :
    (∀ P, PairingExecution 0 f g P →
        (∃ E, CompositeExecution 1 P (projArrow false) E) ∧
          ∃ E, CompositeExecution 1 P (projArrow true) E) ∧
      ∃ E₁ E₂ P, CompositeExecution 1 h (projArrow false) E₁ ∧
        CompositeExecution 1 h (projArrow true) E₂ ∧ PairingExecution 0 E₁ E₂ P := by
  refine ⟨fun P hP => ?_, ?_⟩
  · have hPc := (pairing_caseArrow_arrowTyping hf hg hP).1
    exact ⟨exists_composite_arrowTyping hMGU hPc (caseArrow_projArrow_false (C := C)),
      exists_composite_arrowTyping hMGU hPc (caseArrow_projArrow_true (B := B))⟩
  · obtain ⟨E₁, h₁⟩ := exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_false (C := C))
    obtain ⟨E₂, h₂⟩ := exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_true (B := B))
    obtain ⟨-, -, P, hP⟩ := exists_pairingExecution hMGU (composite_arrowTyping hh
      (caseArrow_projArrow_false (C := C)) h₁).1
      (composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂).1
    exact ⟨E₁, E₂, P, h₁, h₂, hP⟩

/-- **η's pairings exist, for every pair of supplied projection composites** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 4: "expose ∀ E₁ E₂
supplied projection composites, ∃ P pairing them, by existing closure/existence, so η nonvacuity is
visibly universal in those witnesses too"): for a case-defined `h : A → B × C` and *every*
composite `E₁` of `h` with `π₁` and `E₂` of `h` with `π₂`, by execution, supplied with whatever
relocations, representatives and principal solutions, an `E₁ × E₂` exists, every `E₁ × E₂` has an
execution of its cut against `Diag_A`, and so a pairing execution of `E₁` and `E₂` exists. `E₁` and
`E₂` are case-defined (Lemma A, `composite_arrowTyping`), so this is `exists_pairingExecution` at
them. *Where `HMGU` is used*: in the executions of `E₁ ∘ π₁` and `E₂ ∘ π₂`
(`projCut_exists_execution`), the principal unifiers of the joint refinement
(`exists_jointRefinement`) and the execution of the diagonal cut (`pairingCut_exists_execution`).
The composites are supplied, so their existence is not asked here. η itself, `pairing_eta`, holds
of every such pairing and takes no `HMGU`. -/
theorem exists_pairingExecution_of_composites (hMGU : HMGU)
    (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h)
    (h₁ : CompositeExecution 1 h (projArrow false) E₁)
    (h₂ : CompositeExecution 1 h (projArrow true) E₂) :
    (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        E₁ E₂ F) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) E₁ E₂ F →
        ∃ P, WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F P) ∧
      ∃ P, PairingExecution 0 E₁ E₂ P :=
  exists_pairingExecution hMGU
    (composite_arrowTyping hh (caseArrow_projArrow_false (C := C)) h₁).1
    (composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂).1

/-- **η is not vacuous, at every pair of supplied composites** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 4): with principal unifiers, a
case-defined `h : A → B × C` has a composite with each projection
(`exists_composite_arrowTyping`), and *every* composite `E₁` of `h` with `π₁` and *every*
composite `E₂` of `h` with `π₂` have a pairing execution (`exists_pairingExecution_of_composites`);
`pairingLaws_executions` gives one such triple, this gives a pairing at each pair of composites.
So η, `pairing_eta`, which is quantified over every pair of composites and every pairing of them
and takes no `HMGU`, is vacuous at none of them. `HMGU` enters in existence only: of the
composites, and of each pairing, as `exists_pairingExecution_of_composites` records. -/
theorem pairingEta_executions (hMGU : HMGU) (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h) :
    (∃ E₁, CompositeExecution 1 h (projArrow false) E₁) ∧
      (∃ E₂, CompositeExecution 1 h (projArrow true) E₂) ∧
      ∀ E₁ E₂, CompositeExecution 1 h (projArrow false) E₁ →
        CompositeExecution 1 h (projArrow true) E₂ → ∃ P, PairingExecution 0 E₁ E₂ P :=
  ⟨exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_false (C := C)),
    exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_true (B := B)),
    fun _ _ h₁ h₂ => (exists_pairingExecution_of_composites hMGU hh h₁ h₂).2.2⟩

end Laws

end TranscendentalSyntax.MLL.CaseTyped
